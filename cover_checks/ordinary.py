"""Alternative matching incidence and branch check. Python 3.10 or newer."""
from itertools import combinations, permutations, product

def incidence():
    sets=[]
    for skip in range(6):
        for mask in range(32):
            sets.append(sum(1<<(2*i+((mask>>(i-(i>skip)))&1)) for i in range(6) if i!=skip))
    lines=[0]*192
    h=0
    for perm in permutations(range(1,6)):
        if perm[0]>perm[-1]:continue
        for flip in product(range(2),repeat=6):
            cyc=[2*j+(flip[j]^a) for j in (0,)+perm for a in (0,1)]
            adj=[(1<<u)|(1<<v) for u,v in zip(cyc,cyc[1:]+cyc[:1])]
            count=0
            for j,x in enumerate(sets):
                if all(x&e!=e for e in adj):
                    count+=1
                    lines[j]|=1<<h
            assert count==36
            h+=1
    assert h==3840 and all(z.bit_count()==720 for z in lines)
    return lines

def audit():
    lines=incidence()
    full=(1<<3840)-1
    weights=[[(x&y).bit_count() for x in lines] for y in lines]
    for b in [1,3,7,15,31,32,34,38,46,62]:
        limit=weights[b][0]
        pool={i for i in range(192) if max(weights[0][i],weights[b][i])<=limit}
        linked=[{j for j,v in enumerate(row) if v<=limit} for row in weights]
        nodes=[0]*8
        def fail(U,T,k):
            nodes[k]+=1
            assert U
            size=U.bit_count()
            if len(T)<k or 720*k<size: return
            gain=sorted((((U&lines[j]).bit_count(),j) for j in T),reverse=True)
            upper=sum(z for z,_ in gain[:k])
            if upper<size: return
            threshold=size-upper+gain[k-1][0]
            # Each completion must use a row covering the highest remaining bit.
            col=U.bit_length()-1
            choices={j for z,j in gain if z>=threshold}
            for j in sorted(choices):
                if (lines[j]>>col)&1:
                    choices.remove(j)
                    fail(U^ (U&lines[j]),choices & linked[j],k-1)
        fail(full&~(lines[0]|lines[b]),pool,7)
        print("second",b,"nodes",sum(nodes),flush=True)
    print("No cover of size nine.")
if __name__=="__main__":
    audit()
