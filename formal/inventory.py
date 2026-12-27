"""Generate once, then verify the source module and named declaration inventory."""
import sys, re
from pathlib import Path as P
roots = """
Targets Complement Transport Classification Inversion Marginals
MAlgebra MSums MTransfer MPattern MSeal MSites MRight MCount MGenerate Marked
ZZCore ZZPattern ZZStat ZZValid ZZMove ZZUnique ZZLift ZZTwin Zhang
ZYBase ZYRule ZYSort ZYCut ZYStep ZYPatterns ZYAdj ZYEmbed ZYReflect Zhou
SepEnumerate SepBridge SepTests SepCount4 SepCount6 SepCount7 SepCount8 SepPairs SepTable Separation
Complete Scope Slice Results""".split()
support = ["Audit", "Contract", "AllTypes", "KernelDump"]
modules = roots+support
fields={"P8.M.Act":"free down last",
        "P8.ZZ.Action":"cut edge", "P8.ZZ.Move":"cut first last", "P8.ZZ.Twin":"base next",
        "P8.ZY.Next":"mk left right step", "P8.ZY.Match":"mk perm low fixed fwd bwd block inner",
        "P8.Sep.Test":"mk two three four"}
def declarations():
    names=[]
    for mod in roots:
        source=P(mod+".lean").read_text()
        ns=[]
        for line in source.splitlines():
            if line.startswith("namespace "):
                ns.append(line.split()[1])
            elif line.startswith("end "):
                assert ns.pop()==line.split()[1], line
            else:
                match=re.match(r"^(?:@\[simp\] )?(?:noncomputable )?(theorem|def|abbrev|inductive|structure) ([\w.]+)(?:\s|$)",line)
                if not match: continue
                kind,decl = match.groups()
                name = '.'.join([*ns,decl])
                assert name.startswith('P8.'),name
                names.append((mod,kind,name))
                if kind in ("structure","inductive"):
                    names.extend((mod,"member",name+"."+x) for x in fields[name].split())
        assert not ns,mod
    assert len({n for _,_,n in names})==len(names)
    return names

def verify_files(generate):
    decls=declarations()
    body="import Results\n\n"
    for m,k,n in decls:
        body+="#check "+n+"\n#print axioms "+n+"\n"
    products={
       'DECLS.tsv': ''.join('\t'.join(row)+'\n' for row in decls),
       'MODULES': ''.join(m+'\n' for m in modules),
       'AllTypes.lean': body,
       'lakefile.toml': 'name = "DescentTops"\nversion = "1.0.0"\ndefaultTargets = ["Results"]\n\n[[require]]\nname = "mathlib"\ngit = "https://github.com/leanprover-community/mathlib4"\nrev = "0df444a360eaa60ab8c11dca51a86af692955474"\n\n[[lean_lib]]\nname = "Results"\nroots = ['+', '.join('"'+m+'"' for m in modules)+']\n'
    }
    for path,data in products.items():
        if generate: P(path).write_text(data)
        else: assert P(path).read_text()==data,path
    print('project modules',len(modules),'mathematical modules',len(roots),'named declarations',len(decls))
    return decls
if __name__=='__main__':
    verify_files(sys.argv[1:]==['--write'])
