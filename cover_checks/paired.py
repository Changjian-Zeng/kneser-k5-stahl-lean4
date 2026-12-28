"""Independent finite checks for the weighted and odd-order templates."""
from itertools import combinations, permutations, product

def obstruction():
    def indep(S):
        return not any(b==a+1 for a,b in zip(S,S[1:]))
    Z=[set(x) for x in combinations(range(1,12),5) if indep(x)]
    R=[set(x) for x in combinations(range(2,11),4) if indep(x)]
    R += [{2,4,9,11},{2,7,9,11},{5,7,9,11}]
    assert (len(Z),len(R))==(21,18)
    # Every disjoint pair forbids equality and each triple avoiding a
    # four-set forbids three distinct colors.
    edges=[(i,j)for i,j in combinations(range(21),2)if Z[i].isdisjoint(Z[j])]
    triples=set(t for r in R for t in combinations([i for i,x in enumerate(Z)if r.isdisjoint(x)],3))
    coloring=[-1]*21
    calls=0
    def go(k):
        nonlocal calls
        calls+=1
        if not k:raise AssertionError(coloring)
        avail=[15]*21
        for i,j in edges:
            if coloring[i]>=0:avail[j]&=~(1<<coloring[i])
            if coloring[j]>=0:avail[i]&=~(1<<coloring[j])
        for t in triples:
            a,b,c=sorted(t,key=coloring.__getitem__)
            if coloring[a]==-1 and coloring[b]>=0 and coloring[c]>coloring[b]:
                avail[a]&=(1<<coloring[b])|(1<<coloring[c])
        i=min((i for i,x in enumerate(coloring) if x<0),key=lambda i:(avail[i].bit_count(),-i))
        for j in range(min(4,2+max(coloring))):
            if (avail[i]>>j)&1:
                coloring[i]=j
                go(k-1)
                coloring[i]=-1
    go(21)
    print('Distinct forbidden pairs, rainbow triples, search nodes',len(edges),len(triples),calls,flush=True)

def cover(n,s):
    # Orient point 0 before its partner for n=12. At n=13 put the singleton
    # last and retain the larger-first order of each reversal pair.
    X=range(n)
    marks=[x for x in combinations(X,5) if len({i//2 for i in x})==5]
    assert len(marks) == (192 if n==12 else 432)
    if n == 13:
        assert [sum(len(set(x)&{0,1})==j for x in marks)for j in range(3)] == [112,320,0]
    ids={x:i for i,x in enumerate(marks)}
    adj=[x for x in combinations(X,5) if min((b-a)%n for a,b in zip(x,x[1:]+x[:1]))>1]
    if n==12:adj.extend([(0,2,4,9,11),(0,2,7,9,11),(0,5,7,9,11)])
    m=len(marks)
    # Use reversed orientation normalization for the unmatched-point case.
    cols=3840 if n==12 else 23040
    sparse=[bytearray(cols//8)for _ in marks]
    k=0
    for p in permutations(range(6)):
        if n==12 and p[0]:continue
        if n==13 and p[0]<p[-1]:continue
        for bits in product([0,1],repeat=6):
            if n==12 and bits[0]:continue
            seq=[2*j+(bits[j]^q) for j in p for q in [0,1]]+[12]
            for pattern in adj:
                a=ids[tuple(sorted(seq[i]for i in pattern))]
                sparse[a][k//8]|=1<<(k%8)
            k+=1
    assert k==cols
    rows=[int.from_bytes(x,'little') for x in sparse]
    # Classify pairs by the full pattern of incidences in the two rows.
    def shape(x,y):
        split=1 if n==12 else 0
        r=tuple((i in x,i in y)for i in ([0,1]if n==12 else [12]))
        pairs=tuple(sorted(tuple(sorted((j in x,j in y)for j in [2*i,2*i+1]))for i in range(split,6)))
        return r,pairs
    types={}
    ov=[[0]*m for _ in range(m)]
    for i,j in combinations(range(m),2):
        x,y=marks[i],marks[j]
        key=min(shape(x,y),shape(y,x))
        ov[i][j]=ov[j][i]=(rows[i]&rows[j]).bit_count()
        a,b=types.setdefault(key,(i,j))
        assert ov[a][b]==ov[i][j]
    assert len(types)==(40 if n==12 else 30)
    total=0
    for a,b in types.values():
        threshold=ov[a][b]
        def branch(U,rem,pool):
            nonlocal total
            total+=1
            if not U:raise AssertionError('cover')
            if not rem or len(pool)<rem:return
            scores=sorted(((U&rows[i]).bit_count(),i)for i in pool)
            upper=sum(x for x,i in scores[-rem:])
            if upper<U.bit_count():return
            cutoff=U.bit_count()-upper+scores[-rem][0]
            valid={i for x,i in scores if x>=cutoff}
            col=U.bit_length()-1
            for _,i in reversed(scores):
                if i in valid and rows[i]>>col&1:
                    valid.remove(i)
                    branch(U&~rows[i],rem-1,[j for j in valid if ov[i][j]<=threshold])
        branch(((1<<cols)-1)&~(rows[a]|rows[b]),s-2,[j for j in range(m) if j not in (a,b)and max(ov[a][j],ov[b][j])<=threshold])
    print('Order, row bound, types, nodes',n,s,len(types),total,flush=True)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    obstruction()
    cover(12,7)
    cover(13,6)
