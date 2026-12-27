#!/usr/bin/env bash
set -euo pipefail
umask 077
cd "$(dirname "$0")"
: "${CACHE:?Set CACHE to the directory of the nine locked dependency checkouts with their built oleans}"
export LEAN_NUM_THREADS=1 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
export GIT_OPTIONAL_LOCKS=0 PYTHONDONTWRITEBYTECODE=1
unset LEAN_SRC_PATH LEAN_PATH
test ! -e out
test ! -e .lake
test -z "$(find . -name '*.olean*' -print -quit)"
sha256sum --quiet -c SHA256SUMS
mkdir out
date -u +%FT%TZ
lean --version |tee out/toolchain
grep -F '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' out/toolchain >/dev/null
test "$(cat lean-toolchain)" = 'leanprover/lean4:v4.33.1'
readlink -f "$(command -v lean)"
readlink -f "$(command -v leanchecker)"
cmd_time=/usr/bin/time
python3 -IB inventory.py
python3 -IB - <<'PY'
import json,os,re,hashlib,subprocess,runpy
from pathlib import Path as P
i=runpy.run_path('inventory.py')
mods=i['modules']
assert {p.stem for p in P('.').glob('*.lean')}==set(mods)
assert hashlib.sha256(P('Targets.lean').read_bytes()).hexdigest()=='a055e16189a0035ce1331c86b0ca957a8c7f7450d3ef4518f8b659361085159c'
packages=json.load(open('lake-manifest.json'))['packages']
assert len(packages)==9
paths=[]
for d in packages:
    root=P(os.environ['CACHE']).absolute()/d['name']
    actual=subprocess.check_output(['git','-C',root,'rev-parse','HEAD'],text=True).strip()
    assert d['type']=='git' and d['rev']==actual,d
    b=root/'.lake/build/lib/lean'
    assert b.is_dir()
    print(d['name'],actual)
    paths.append(str(b))
    assert all(not (b/(m+'.olean')).exists() for m in mods)
P('out/paths').write_text(':'.join(paths)+'\n')
deps={}
for m in mods:
    s=P(m+'.lean').read_text()
    if m!='KernelDump':
        assert not re.search(r'\b(?:sorry|admit|axiom|sorryAx|native_decide|unsafe|implemented_by|extern|opaque|elab|run_cmd|macro|set_option)\b',s),m
    imp=re.findall(r'^import (\S+)$',s,re.M)
    assert all(t in deps or t in ('Std','Lean') or t.startswith('Mathlib.') for t in imp),(m,imp)
    deps[m]=any(t.startswith('Mathlib.') or deps.get(t,False) for t in imp)
P('out/plan').write_text(''.join(m+' '+str(int(deps[m]))+'\n' for m in mods))
PY
paths=$(cat out/paths)
while read -r m extra; do
  export LEAN_PATH="$PWD"
  if [ "$extra" = 1 ]; then export LEAN_PATH="$LEAN_PATH:$paths"; fi
  for phase in build replay; do
    if [ "$phase" = build ]; then
      cmd=(lean -j1 -DwarningAsError=true -o "$m.olean" "$m.lean")
      dest="out/$m.log"
    else
      cmd=(leanchecker -v "$m")
      dest="out/$m.replay"
    fi
    printf '%s %s ' "$(date -u +%FT%TZ)" "$phase"
    printf '%s ' "${cmd[@]}"
    printf '\n'
    rc=0
    "$cmd_time" -a -o out/times.tsv -f "$m $phase %x %e %U %S %M" nice -n 5 "${cmd[@]}" >"$dest" 2>&1 || rc=$?
    if [ "$rc" -ne 0 ]; then head -c 3200 "$dest"; echo "failed $phase $m rc=$rc"; exit "$rc"; fi
    if [ "$phase" = replay ]; then grep -Fxq "replaying $m" "$dest"; fi
    echo "$m $phase rc=0"
  done
done <out/plan
python3 -IB verify.py
sha256sum --quiet -c SHA256SUMS
date -u +%FT%TZ
echo 'PASS project cold build, kernel replay, ordered types, dependencies and controls'
export LEAN_PATH="$PWD:$paths"
lean -j1 -DwarningAsError=true --stdin <<'LEAN' >out/dumper.log
import KernelDump
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let some idx := env.getModuleIdx? `KernelDump | throwError "missing module"
  unless env.header.moduleData[idx.toNat]!.constants.isEmpty do
    throwError "unexpected declarations in audit command module"
  IO.println "KernelDump owns zero declarations"
LEAN
grep -Fx 'KernelDump owns zero declarations' out/dumper.log
