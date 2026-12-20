"""Finite consistency checks only. These computations are not Lean premises."""
from itertools import combinations
from pathlib import Path

def need(ok,reason):
    if not ok:
        raise ValueError(reason)

def graph6(data):
    a=[x-63 for x in data.strip()]
    need(a[:4]==[63,0,1,9] and len(a)==442 and all(0<=x<64 for x in a),'graph6 header or length')
    g=[0]*73
    for t,(i,j) in enumerate((i,j) for j in range(73) for i in range(j)):
        if a[4+t//6]>>(5-t%6)&1:
            g[i]|=1<<j
            g[j]|=1<<i
    return g

def test_independent(g,k):
    # The next branch fixes the least remaining member of the witness.
    def go(mask,r):
        if r==0: return ()
        while mask.bit_count()>=r:
            b=mask&-mask
            i=b.bit_length()-1
            mask-=b
            w=go(mask & ~g[i],r-1)
            if w is not None: return (i,)+w
        return None
    return go((1<<len(g))-1,k)

def check_witness(g,k):
    for i,adj in enumerate(g):
        need(not (adj>>i&1),'loop')
        for j in range(i):
            need((adj>>j&1)==(g[j]>>i&1),'asymmetry')
            if adj>>j&1: need(not (adj & g[j]),'triangle')
    need(test_independent(g,k) is None,'independent set exists')

def small(n):
    v=range(n)
    pairs=list(combinations(v,2))
    allsets=range(1<<n)
    H=n
    floor=n
    for mask in range(1<<len(pairs)):
        edges=[(1<<i)|(1<<j) for k,(i,j) in enumerate(pairs) if mask>>k&1]
        cliques=[s for s in allsets if all((1<<i | 1<<j) in edges for i,j in pairs
                 if s>>i&1 and s>>j&1)]
        big=[c for c in cliques if c.bit_count()>=2 and
             not any(c!=d and c&d==c for d in cliques)]
        tau=min(s.bit_count() for s in allsets if all(s&c for c in big))
        beta=max(s.bit_count() for s in allsets if not any(s&c==c for c in big))
        need(tau+beta==n,'complements')
        if any(c.bit_count()>=4 for c in cliques): continue
        triangles=[c for c in cliques if c.bit_count()==3]
        lone=[e for e in edges if not any(e&t==e for t in triangles)]
        need(set(big)==set(lone+triangles),'maximal clique decomposition')
        floor=min(floor,beta)
        if not triangles:
            alpha=max(s.bit_count() for s in allsets if not any(s&e==e for e in edges))
            H=min(H,alpha)
            need(alpha==beta,'triangle-free')
        if n==3 and len(edges)==3: need(beta==2 and tau==1,'edge allowed in triangle')
        if not edges: need(tau==0 and beta==n,'isolates')
    need(floor==H,'small H')
    return H

def budgets(first,second):
    # (target, available, next available, current marks)
    for t,r,s,m in [(7,23,14,6),(9,36,23,6),(11,50,36,3),
                    (8,28,18,6),(10,42,28,6),(12,59,42,5)]:
        need(s+2*t-12+m<=r,'pair loss')
    for h,n,r,discount in [(15,first,50,0),(16,second,59,1)]:
        need(n>=r+4*h-25-discount,'star loss')
    for c in range(2,17):
        for x in range(17):
            for y in range(17):
                if min(x,y)+c<7 or x+y+c<10:continue
                costs=lambda z:[0,0,0 if z>=3 else 1,1 if z>=5 else 2,3 if z>=5 else 4]
                need(any(c+i+j>=10 and costs(x)[i]+costs(y)[j]<=6
                         for i in range(min(4,x)+1) for j in range(min(4,y)+1)),'pair selection')

def reject(f,msg):
    try:f()
    except ValueError as e:
        need(str(e)==msg,'wrong rejection')
        print('negative control rejected',msg)
        return
    raise ValueError('negative control accepted')

def main():
    budgets(85,97)
    reject(lambda:budgets(84,97),'star loss')
    reject(lambda:budgets(85,96),'star loss')
    need([small(n) for n in range(6)]==[0,1,1,2,2,2],'boundary H')
    print('all labelled graphs of orders 0 through 5, H = 0 1 1 2 2 2')
    raw=Path(__file__).with_name('graph.g6').read_bytes()
    g=graph6(raw)
    check_witness(g,15)
    for n in (70,73):
        w=test_independent(g[:n],14)
        need(w is not None and all(not (g[i]>>j&1) for i,j in combinations(w,2)),'14 witness')
        print('independent 14 in prefix',n,w)
    reject(lambda:graph6(raw[1:]),'graph6 header or length')
    reject(lambda:check_witness(g,14),'independent set exists')
    reject(lambda:check_witness([6,5,3],3),'triangle')
    reject(lambda:check_witness([0]*73,15),'independent set exists')
    print('no 15-set on 73, thus H(70) <= 14 only')
    print('PASS')

if __name__=='__main__':main()
