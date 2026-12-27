from itertools import combinations
def ends(w,p):
 return [k+1 for i,j,k in combinations(range(len(w)),3) if
 (w[k]<w[i]<w[j] if p=='231' else w[j]<w[k]<w[i])]
def live(w,p):
 return min(ends(w,p),default=len(w)+1)-1
for w,p,k in [('231','231',1),('21','231',1),('12','312',0)]:
 new=w[:k]+str(len(w)+1)+w[k:]
 a=live(w,p); b=live(new,p)
 print(w,p,'physical gap',k,'old live',a,'new word',new,'new live',b,'completions',ends(new,p))
 if w=='231': assert (a,b)==(2,3) and new=='2431' and ends(new,p)==[4,4] and not ends(new[:a+1],p)
 else: assert (a,b)==(2,2)
print('PASS')
