from single import *
import sys
def check(num):
    rows,orbits=build()
    joint=[[(x&y).bit_count() for y in rows] for x in rows]
    full=(1<<23040)-1
    for a,b in orbits:
        threshold=joint[a][b]
        pool=[i for i in range(len(rows)) if max(joint[i][a],joint[i][b])<=threshold and i!=a and i!=b]
        nodes=[0]*(num+1)
        def rec(U,choices,F):
            s=num-len(F)
            nodes[s]+=1
            if not U:raise ValueError(F)
            if not s or len(choices)<s:return
            gains=sorted([((rows[i]&U).bit_count(),i) for i in choices],reverse=True)
            if sum(x for x,i in gains[:s])<U.bit_count():return
            need=U.bit_count()-sum(x for x,i in gains[:s-1])
            if need>0:gains=[(x,i)for x,i in gains if x>=need]
            p=U&-U
            valid=set(i for x,i in gains)
            for x,i in gains:
                if not p&rows[i]:continue
                valid.remove(i)
                rec(U&~rows[i],[j for j in valid if joint[i][j]<=threshold],F+[i])
        rec(full&~rows[a]&~rows[b],pool,[a,b])
        print(num,a,b,threshold,sum(nodes),flush=True)
if __name__=="__main__":
    check(int(sys.argv[1]))
