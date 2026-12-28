from itertools import permutations,combinations,product
from collections import Counter
def build():
    V=[sum(1<<j for j in S)for S in combinations(range(13),5) if len({j//2 for j in S})==5]
    assert len(V)==432
    ix={x:i for i,x in enumerate(V)}
    masks=[S for S in combinations(range(13),5) if not(S[0]==0 and S[-1]==12) and all(j>i+1 for i,j in zip(S,S[1:]))]
    assert len(masks)==91
    rows=[0]*len(V)
    z=0
    for p in permutations(range(6)):
        if p[0]>p[-1]:continue
        for b in product([0,1],repeat=6):
            order=[2*q+(e^j) for q,e in zip(p,b)for j in range(2)]+[12]
            bit=1<<z
            for m in masks:rows[ix[sum(1<<order[k]for k in m)]]|=bit
            z+=1
    assert z==23040
    print(Counter(x.bit_count()for x in rows),flush=True)
    seen={}
    for i,j in combinations(range(len(V)),2):
        x,y=V[i],V[j]
        key=(x//4096+y//4096,(x&y&4095).bit_count(),((x|y)&4095).bit_count()-sum(bool((x|y)&(3<<k))for k in range(0,12,2)))
        seen.setdefault(key,(i,j))
    print(len(seen),flush=True)
    return rows,list(seen.values())
