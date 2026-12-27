"""Read the witness rows and count each input directly, using increasing value subsets."""
from functools import lru_cache
from itertools import combinations
from collections import Counter
import csv,sys
if not __debug__:sys.exit('Use assertions')
# Independent transcription of the 17 claimed blocks
groups='1234 1243/3412 1324 1342 1423/2413 1432 2134 2143/3421 2314/3124 2341 2431/3142/3241/4132 3214 4123 4213 4231 4312 4321'.split()
rep={q:g[:4] for g in groups for q in g.split('/')}
assert len(rep)==24 and all(sorted(q)==list('1234') for q in rep)
def words(n,T):
    def extend(prefix,unused):
        if not unused:
            if not prefix or prefix[-1] not in T:yield prefix
            return
        for x in unused:
            if prefix and (prefix[-1] in T)!=(prefix[-1]>x):continue
            yield from extend(prefix+(x,),unused-{x})
    yield from extend((),set(range(1,n+1)))
@lru_cache(None)
def value_tuples(n,p):
    a,b,c,d=(int(x)-1 for x in p)
    return [(s[a],s[b],s[c],s[d]) for s in combinations(range(1,n+1),4)]
@lru_cache(None)
def count(p,n,S):
    total=0
    for w in words(n,S):
        pos={x:i for i,x in enumerate(w)}
        if not any(pos[a]<pos[b]<pos[c]<pos[d] for a,b,c,d in value_tuples(n,p)):total+=1
    return total
def parse(rows):
    seen=set()
    reps=set()
    witness=Counter()
    for p,q,N,T,u,v,r in rows:
        n=int(N)
        s=frozenset() if T=='-' else frozenset(map(int,T.split(',')))
        assert s<=set(range(1,n+1)) and 4<=n<=8 and p<q and rep[p]!=rep[q] and (p,q) not in seen
        assert int(r)==int(rep[p]==p and rep[q]==q)
        lv,rv=count(p,n,s),count(q,n,s)
        assert (lv,rv)==(int(u),int(v)) and lv!=rv,(p,q,N,T,u,v,lv,rv)
        seen.add((p,q))
        witness[n]+=1
        if int(r):reps.add((p,q))
    assert seen=={(p,q) for p in rep for q in rep if p<q and rep[p]!=rep[q]}
    assert reps==set(combinations(sorted(set(rep.values())),2))
    return len(seen),len(reps),dict(sorted(witness.items()))
with open(sys.argv[1] if len(sys.argv)>1 else 'separation.tsv',encoding='ascii') as inp:
    h,*rows=csv.reader(inp,delimiter='\t')
assert h==['p','q','n','T','avoid_p','avoid_q','both_representatives']
print('Certified',parse(rows))
for name,modified in [('changed count',[rows[0][:4]+['2']+rows[0][5:]]+rows[1:]),('missing row',rows[1:]),('duplicate row',rows+[rows[0]])]:
    try:parse(modified)
    except AssertionError:print('Rejected',name)
    else:raise RuntimeError('invalid certificate accepted')
print('PASS')
