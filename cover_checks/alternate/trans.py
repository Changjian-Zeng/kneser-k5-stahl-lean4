from itertools import permutations,product,combinations
import sys
def build():
    rows=[0]*192
    count=0
    for perm in permutations(range(1,6)):
        for bits in product([0,1],repeat=5):
            p=(0,)+perm
            bs=(0,)+bits
            order=[2*q+(bs[q]^i) for q in p for i in range(2)]
            for j in range(6):
                b=p[j]
                seq=p[j+1:]+p[:j]
                for cut in range(6):
                    row=32*b+sum((bs[q]^(i>=cut))<<(q-int(q>b)) for i,q in enumerate(seq))
                    rows[row]|=1<<count
            for positions in ((0,2,4,9,11),(0,2,7,9,11),(0,5,7,9,11)):
                marks=[order[i]for i in positions]
                b,=set(range(6))-set(x//2 for x in marks)
                row=32*b+sum((x%2)<<((x//2)-int(x//2>b)) for x in marks)
                rows[row]|=1<<count
            count+=1
    print(count,[rows[i].bit_count()for i in [0,32,33]])
    return rows
def reps():
    # pair type: absence of 0, presence of p, presence of partner
    for a,b in [(0,0),(0,32),(0,33),(32,32),(33,33),(32,33),(32,64),(33,65),(32,65)]:
        same=a//32==b//32
        start=int(a==b)
        q=5-(a>0)-(not same)
        for h in range(start,q+1):
            yield a,b+((1<<h)-1)*(4 if a>0 and not same else 1+(b>0))
def check(num):
    rows=build()
    joint=[[(x&y).bit_count() for y in rows] for x in rows]
    full=(1<<3840)-1
    for a,b in reps():
        threshold=joint[a][b]
        pool=[i for i in range(192) if max(joint[i][a],joint[i][b])<=threshold and i!=a and i!=b]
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
