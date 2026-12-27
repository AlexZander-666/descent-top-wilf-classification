"""Direct certificate for different classes. Stdout is a TSV; stderr is the audit."""
import sys
from itertools import combinations, permutations
from collections import Counter
from math import factorial, comb
if not __debug__:sys.exit('Use assertions')
def tag(w):return ''.join(map(str,w))
S4=tuple(map(tag,permutations(range(1,5))))
large=[['1243','3412'],['1423','2413'],['2143','3421'],['2314','3124'],['2431','3142','3241','4132']]
listed=sum(large,[])
blocks=sorted(large+[[p] for p in S4 if p not in listed])
assert sorted(sum(blocks,[]))==list(S4) and len(blocks)==17
owner={p:g[0] for g in blocks for p in g}
def standard(x):
    z=sorted(x)
    return tag(z.index(u)+1 for u in x)
def table(n):
    d={p:Counter() for p in S4}
    nrows=0
    for w in permutations(range(1,n+1)):
        nrows+=1
        s=tuple(sorted(x for x,y in zip(w,w[1:]) if x>y))
        present={standard(u) for u in combinations(w,4)}
        for p in S4:
            if p not in present:d[p][s]+=1
    assert nrows==factorial(n)
    for p in S4: assert d[p]==d[owner[p]],(p,n,d[p],d[owner[p]])
    return d
print('blocks',blocks,file=sys.stderr)
pairs=[(p,q) for p,q in combinations(S4,2) if owner[p]!=owner[q]]
assert len(pairs)==comb(24,2)-sum(comb(len(g),2) for g in blocks)==266
cert={}
for n in range(4,11):
    d=table(n)
    for p,q in pairs:
        if (p,q) in cert:continue
        for s in sorted(d[p].keys() | d[q].keys(),key=lambda u:(len(u),u)):
            if d[p][s]!=d[q][s]:
                cert[p,q]=(n,','.join(map(str,s)) or '-',d[p][s],d[q][s])
                break
    print(n,'words',factorial(n),'distinct vectors',len({tuple(sorted(row.items())) for row in d.values()}),
          'cumulative differences',len(cert),file=sys.stderr)
    if len(cert)==len(pairs):break
assert len(cert)==len(pairs)
print('p','q','n','T','avoid_p','avoid_q','both_representatives',sep='\t')
for p,q in pairs:
    print(p,q,*cert[p,q],int(p==owner[p] and q==owner[q]),sep='\t')
rep=[cert[p,q] for p,q in pairs if p==owner[p] and q==owner[q]]
assert len(rep)==136
print('All different-class pairs by first n',dict(sorted(Counter(r[0] for r in cert.values()).items())),file=sys.stderr)
print('Representatives by first n',dict(sorted(Counter(r[0] for r in rep).items())),file=sys.stderr)
