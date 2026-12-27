"""Replay both insertion rules on small permutations.
State is (m, internal breakpoints, true end flag).
A, B are 2314, 3124. Selecting a gap follows its free rank, never its old rank.
"""
from collections import defaultdict, Counter
from itertools import permutations, combinations, product
from functools import lru_cache
import sys

def subsets(s):
    s=tuple(s)
    for k in range(len(s)+1): yield from combinations(s,k)
def ends(w,side):
    return [c+1 for a,b,c in combinations(range(len(w)),3)
            if (w[c]<w[a]<w[b] if side=='A' else w[b]<w[c]<w[a])]
def ok(w,side):
    return not any(w[k]<w[i]<w[j]<w[l] if side=='A' else w[j]<w[k]<w[i]<w[l]
                   for i,j,k,l in combinations(range(len(w)),4))
def free(w,side,marked):
    g=min(ends(w,side),default=len(w)+1)
    return [i for i in range(g) if i==0 or w[i-1] not in marked]
def state(w,side,marked):
    l=min(ends(w,side),default=len(w)+1)-1
    F=free(w,side,marked)
    def bridge(i):
        if side=='A':
            return all(x<y for x in w[:i] for y in w[i:l])
        return w[i-1]<w[i]
    I=tuple(t for t,k in enumerate(F) if 0<t<len(F)-1 and bridge(k))
    return len(F)-1,I,int(F[-1]==len(w))
def move(s,side,t,b):
    m,I,f=s
    assert 0<=t<=m and b in (0,1)
    if t==m: h=m
    elif side=='A': h=m if t==0 or t in I else t
    else: h=min((i for i in I if i>t),default=m)
    return h+b,tuple(i for i in (*I,t) if 0<i<t or (i==t and 0<t<h+b)) if t not in I else tuple(i for i in I if i<t or i==t and 0<t<h+b),int(f and h==m and (t<m or b==1))

def step(s,side,act):
    m,I,f=s
    return Counter(move(s,side,t,int(act=='*')) for t in range(m+1)
                   if act=='*' or (act=='L')==bool(f and t==m))
def add(v,w,c=1):
    for a,k in w.items():
        v[a]+=k*c
        if not v[a]: del v[a]
    return v
def linear(v,F):
    out=Counter()
    for a,k in v.items():add(out,F(a),k)
    return out
def grow(v,split):
    return Counter({(m+1,I+((m,) if split and m else ()),f):c for (m,I,f),c in v.items()})
def R(s):
    m,I,f=s
    return Counter([s]+[(m,I+(k,),f) for k in range((I[-1] if I else 0)+1,m)])
def P(s):
    m,I,f=s
    return Counter((m,I[:j],f) for j in range(len(I)+1))
@lru_cache(None)
def Rinv(s):
    m,I,f=s
    k=I[-1] if I else 0
    return Counter({(m,I+z,f):(-1)**len(z) for z in subsets(range(k+1,m))})
@lru_cache(None)
def J(s):
    m,I,f=s
    if m<=1:return Counter([s])
    split=m-1 in I
    v=J((m-1,I[:-1] if split else I,f))
    y=grow(v,False)
    if not split:
        w=linear(v,Rinv)
        add(y,grow(w,True))
        add(y,grow(w,False),-1)
    return y
def exact_test():
    hits=Counter()
    for n in range(5):
        for a in 'AB':
            for w in permutations(range(1,n+1)):
                if not ok(w,a):continue
                not_up=[x for j,x in enumerate(w) if j+1==n or x>w[j+1]]
                for marked in subsets(not_up):
                    s=state(w,a,marked)
                    for t,k in enumerate(free(w,a,marked)):
                        for b in (0,1):
                            v=w[:k]+(n+1,)+w[k:]
                            assert ok(v,a)
                            M=marked+(() if b else (n+1,))
                            actual=state(v,a,M)
                            expect=move(s,a,t,b)
                            assert actual==expect,(w,a,marked,s,t,k,b,v,actual,expect)
                            hits['real']+=1
                            if marked and marked[-1]==w[-1] and k<len(w): hits['protected_last']+=1
                            if s[0]==0:hits['m_zero']+=1
                            if t==s[0] and k<len(w):hits['last_free_not_end']+=1
                            if actual[0]<s[0]+b:hits['truncated_free']+=1
                            if w in [(1,3,2),(3,1,2),(2,1,3),(2,1,4,3),(3,4,2,1)]:hits['old_witness']+=1
    print('Exact free-rank moves on all original parents n=0..4 and permitted marks',dict(sorted(hits.items())))
    assert set(hits)==set(['real', 'protected_last', 'm_zero', 'last_free_not_end', 'truncated_free', 'old_witness']) and min(hits.values())>0, hits
def algebra_test():
    hits=0
    for m in range(6):
        for I in subsets(range(1,m)):
            for f in (0,1):
                s=m,I,f
                assert sum(J(s).values())==1
                assert linear(Rinv(s),R)==Counter([s])
                assert linear(P(s),J)==linear(J(s),R)
                for act in '*DL':
                    l=linear(step(s,'A',act),J)
                    r=linear(J(s),lambda v:step(v,'B',act))
                    assert l==r,(s,act,l,r)
                    hits+=1
    print('Formal intertwining on arbitrary compositions m=0..5, flags 0/1 and actions *,D,L',hits)
    s=(3,(1,),1)
    print('signed example J(12)',dict(sorted(J(s).items())))
    assert J(s)==Counter({(3,(1,),1):1,(3,(2,),1):1,(3,(1,2),1):-1})
    def bare_complement(s):
        m,I,f=s
        return Counter([(m,tuple(k for k in range(1,m) if k not in I),f)])
    s=(2,(1,),1)
    assert linear(step(s,'A','*'),bare_complement)!=linear(bare_complement(s),lambda v:step(v,'B','*'))
    print('Negative control: blunt complementation fails at (11,1), *')
def marked_test():
    checked=0
    for n in range(6):
        direct={}
        for a in 'AB':
            raw=Counter()
            for w in permutations(range(1,n+1)):
                if not ok(w,a):continue
                for marked in subsets([x for x,y in zip(w,w[1:]) if x>y]):
                    for last in ([None,w[-1]] if w else [None]):
                        acts=''.join('D' if k in marked else 'L' if k==last else '*' for k in range(1,n+1))
                        raw[acts]+=1
            direct[a]=raw
        assert direct['A']==direct['B']
        for acts in map(''.join,product('*DL',repeat=n)):
            if acts.count('L')>1:continue
            v={a:Counter([(0,(),1)]) for a in 'AB'}
            for act in acts:
                for a in 'AB':
                    v[a]=linear(v[a],lambda s:step(s,a,act))
                assert linear(v['A'],J)==v['B']
            for a in 'AB':
                assert sum(v[a].values())==direct[a][acts],(n,a,acts,v[a],direct[a][acts])
            checked+=1
    print('Full marked actions D=forced descent, L=forced last, *=unconstrained, n=0..5',checked)
if __name__=='__main__':
    if not __debug__:sys.exit('Use assertions')
    exact_test()
    algebra_test()
    marked_test()
    print('PASS')
