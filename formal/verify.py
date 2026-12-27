"""Validate ordered human-readable and raw kernel transcripts plus control mutations."""
from pathlib import Path as P
import collections, hashlib, re, runpy, sys, gzip

assert __debug__
inv=runpy.run_path('inventory.py')
rows=inv['verify_files'](False)
mods=inv['modules']
trust={'propext','Classical.choice','Quot.sound'}
goals=dict(marked='MarkedTarget',joint='JointTarget',both_marginals='MarginalsTarget',
           complement='ComplementTarget',marked_complement='ComplementPairTarget',
           zhangZhao='ZhangZhaoTarget',zhouZangYan='ZhouZangYanTarget',
           separation='SeparationTarget',classification='ClassificationTarget',wilf='Scope.BursteinTarget',simultaneous='Scope.PreserveTarget',transpose_slice='Slice.PerTarget')
origin=dict(marked='Marked',joint='Marked',both_marginals='Marked',complement='Transport',
            marked_complement='Marked',zhangZhao='Zhang',zhouZangYan='Zhou',
            separation='Separation',classification='Complete',wilf='Results',simultaneous='Results',transpose_slice='Results')
assert origin.keys()==goals.keys()
def read_exact(path):
    b=path.read_bytes()
    assert b'\r' not in b and b.endswith(b'\n'),path
    return b.decode('utf-8','strict')
pattern=lambda name:re.compile("^'"+re.escape(name)+r"' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]+)\])\n",re.M)
names=[(m,k,n,pattern(n)) for m,k,n in rows]
tagmap=dict(abbrev={'def'},theorem={'theorem'},structure={'inductive'},inductive={'inductive'},
            member={'constructor','def','theorem'},**{'def':{'def'}})

def check_named(s):
    pos=0
    named={}
    for m,k,n,pat in names:
        assert s.startswith(n+' ',pos),n
        res=pat.search(s,pos)
        assert res,n
        ty=s[pos:res.start()]
        assert ' : ' in ty.replace('\n',' ') and '\nP8.' not in ty and "\n'" not in ty,n
        deps=set(t.strip() for t in res[1].split(',')) if res[1] else set()
        assert deps<=trust,(n,deps)
        assert (m,n) not in named
        named[m,n]=(ty,deps)
        pos=res.end()
    assert pos==len(s),pos
    for nam,tgt in goals.items():
        assert s.count('\nP8.'+nam+' : P8.'+tgt+'\n')==1,nam
    return named

def check_kernel(s,named):
    lines=s.splitlines()
    assert lines[-1]=='CHECKED'
    pos=0
    seen={}
    used=set()
    unique={}
    owners=collections.defaultdict(list)
    shared={
        'P8.big.eq_1':['Classification','SepTable'],
        'P8.SameOrder.eq_1':['Marginals','SepTests'],
        **{'P8.'+x+'Pattern.eq_1':['Marginals','MPattern'] for x in ('left','right')},
        **{'P8.M.K.eq_'+x:['MSums','Slice'] for x in ('1','2','3','def')},
        **{'P8.ZZ.'+x+'.eq_1':['ZZPattern','ZZTwin'] for x in ('Mono','Valid')},
        **{'P8.'+x+'.eq_1':['SepCount4','SepCount6','SepCount7','SepCount8'] for x in ('InBox','Sep.labels')}
    }
    for mod in mods[:-1]:
        tok=lines[pos].split('\t')
        assert len(tok)==3 and tok[:2]==['MODULE',mod],tok
        pos+=1
        for _ in range(int(tok[2])):
            row=lines[pos].split('\t')
            assert len(row)==6 and row[:2]==['DECL',mod],row[:4]
            _,_,k,n,axs,ty=row
            assert k in {'inductive','constructor','def','theorem','recursor'},(mod,k,n)
            assert ty.startswith('Lean.Expr.') and 'sorryAx' not in ty,(mod,n)
            deps=set(axs.split(',')) if axs else set()
            assert deps<=trust,(mod,n,deps)
            used|=deps
            assert (mod,n) not in seen,(mod,n)
            owners[n].append(mod)
            if n in unique: assert unique[n]==(k,ty,deps) and n in shared,n
            unique[n]=(k,ty,deps)
            seen[mod,n]=(k,ty,deps)
            pos+=1
    assert pos+1==len(lines) and used==trust
    for m,k,n in rows:
        tag,ty,deps=seen[m,n]
        assert tag in tagmap[k] and named[m,n][1]==deps,(m,n,tag,deps,named[m,n][1])
    for n,target in goals.items():
        key=(origin[n],'P8.'+n)
        assert [k for k in seen if k[1]==key[1]]==[key],key
        tag,ty,_=seen[key]
        assert tag=='theorem' and ty=='Lean.Expr.const `P8.'+target+' []',(key,tag,ty)
    assert {n:v for n,v in owners.items() if len(v)>1}==shared
    assert len(seen)==2123 and len(unique)==2107
    return len(seen),len(unique),sorted(used)

def frozen(f):
    return gzip.decompress((P('reference')/(f+'.gz')).read_bytes()).decode()

def run(named,kernel):
    a=check_named(named)
    res=check_kernel(kernel,a)
    assert named==frozen('AllTypes') and kernel==frozen('KernelDump')
    return len(a),res

def audit(read):
    for m in ('Audit','Targets'):
        assert read(m)==frozen(m),m
    named=read('AllTypes')
    ker=read('KernelDump')
    print('named, (kernel records, distinct names, transitive dependencies)',run(named,ker))
    for name in ('Audit','Targets','AllTypes','KernelDump'):
        print(name,hashlib.sha256(read(name).encode()).hexdigest())
    def mutation(x,y):
        assert x in named,x
        return named.replace(x,y,1)
    def badraw(x,y):
        assert x in ker,x
        return ker.replace(x,y,1)
    first=named.index('P8.Labels : Type')
    second=named.index('P8.IsPerm ')
    bad=[
       ('truncated',named[:-1]),('repeated',named+named),('missing',named[first:]),
       ('order',named[first:second]+named[:first]+named[second:]),
       ('axiom',mutation('Quot.sound','\nsorryAx')),
       ('definition type',mutation('P8.Word : Type','P8.Word : Prop')),
       ('helper type',mutation('P8.M.locate {α : Type}','P8.M.locate {α : Prop}')),
       ('main type',mutation('P8.classification : P8.ClassificationTarget','P8.classification : P8.MarkedTarget')),
       ('unexplained',named+'ERR\n')]
    for why,v in bad:
        assert v!=named
        try: run(v,ker)
        except AssertionError: continue
        raise RuntimeError('missed '+why)
    for why,v in [('raw type',badraw('Lean.Expr.sort','Lean.Expr.bvar')),
                  ('raw axiom',badraw('propext','sorryAx')),
                  ('missing marker',ker[:-9])]:
        assert v!=ker
        try: run(named,v)
        except AssertionError: continue
        raise RuntimeError('missed '+why)
    # Exercise the structural reader without using the frozen comparison.
    parsed=check_named(named)
    for n,target in goals.items():
        needle='Lean.Expr.const `P8.'+target+' []'
        prefix='DECL\t'+origin[n]+'\ttheorem\tP8.'+n+'\t'
        line,=[r for r in ker.splitlines() if r.startswith(prefix)]
        assert line.endswith('\t'+needle)
        bad=badraw(line,line.removesuffix(needle)+'Lean.Expr.const `P8.Word []')
        try: check_kernel(bad,parsed)
        except AssertionError: continue
        raise RuntimeError('missed raw target substitution '+n)
    class Changed:
        def read_bytes(self):return named.replace('\n','\r\n').encode()
    try: read_exact(Changed())
    except AssertionError: pass
    else: raise RuntimeError('accepted altered line endings')
    print('PASS 12 exact target signatures, all named and kernel types, 25 negative controls')

if __name__=='__main__':
    if sys.argv[1:]==['--test-reference']:
        audit(frozen)
    else:
        assert not sys.argv[1:]
        audit(lambda m:read_exact(P('out')/(m+'.log')))
        for m in mods:
            if m not in ('Targets','Audit','AllTypes','KernelDump'):
                assert (P('out')/(m+'.log')).read_bytes()==b'',m
            assert read_exact(P('out')/(m+'.replay'))=='replaying '+m+'\n',m
        print('PASS replay transcripts',len(mods))
