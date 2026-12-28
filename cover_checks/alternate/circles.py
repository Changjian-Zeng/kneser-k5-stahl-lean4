"""Paired orders by cutting the endpoint sequence after the omitted pair."""
from itertools import permutations,product

def build():
    rows=[0]*192
    count=0
    for perm in permutations(range(1,6)):
        if perm[0]>perm[-1]:continue
        for bits in product([0,1],repeat=6):
            p=(0,)+perm
            for j in range(6):
                b=p[j]
                seq=p[j+1:]+p[:j]
                for cut in range(6):
                    row=32*b+sum((bits[q]^(i>=cut))<<(q-int(q>b)) for i,q in enumerate(seq))
                    rows[row]|=1<<count
            count+=1
    assert count==3840 and min(r.bit_count()for r in rows)==max(r.bit_count() for r in rows)==720
    return rows

def check(num):
    rows=build()
    joint=[[(x&y).bit_count() for y in rows] for x in rows]
    full=(1<<3840)-1
    for a in [1,3,7,15,31,32,34,38,46,62]:
        threshold=joint[0][a]
        pool=[i for i in range(192) if max(joint[i][0],joint[i][a])<=threshold]
        nodes=[0]*(num+1)
        def rec(U,choices,F):
            s=num-len(F)
            nodes[s]+=1
            if not U:raise ValueError(F)
            if not s:return
            gains=sorted([((rows[i]&U).bit_count(),i) for i in choices],reverse=True)
            if len(gains)<s or sum(x for x,i in gains[:s])<U.bit_count():return
            need=U.bit_count()-sum(x for x,i in gains[:s-1])
            if need>0:
                gains=[(x,i)for x,i in gains if x>=need]
                choices=[i for x,i in gains]
            p=U&-U
            valid=set(choices)
            for x,i in gains:
                if not p&rows[i]:continue
                valid.remove(i)
                rec(U&~rows[i],[j for j in valid if joint[i][j]<=threshold],F+[i])
        rec(full&~rows[0]&~rows[a],pool,[0,a])
        print(num,a,nodes,flush=True)
if __name__=="__main__":
    check(9)
