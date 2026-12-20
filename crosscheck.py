"""A second checker for the supplied graph6 witness. No imports from check.py."""
from pathlib import Path
from itertools import combinations
from functools import reduce

def read_complement(record):
    if record[:1]!=b'~' or any(b<63 or b>126 for b in record):
        raise ValueError('bad graph6')
    n=reduce(lambda a,b:64*a+b-63,record[1:4],0)
    bits=''.join(format(b-63,'06b') for b in record[4:])
    if n!=73 or len(bits)!=n*(n-1)//2: raise ValueError('expected graph 73')
    adj=[0 for _ in range(n)]
    for i,j in combinations(range(n),2):
        if bits[j*(j-1)//2+i]=='0':
            adj[i]+=2**j
            adj[j]+=2**i
    return adj

def finds_clique(adj,n,k):
    def go(vertices,k):
        if k<=0: return True
        if vertices.bit_count()<k: return False
        # Partition a prefix into k-1 independent colour classes.
        # Every k-clique must take at least one of the leftovers.
        pending=vertices
        for _ in range(k-1):
            box=pending
            while box:
                i=box.bit_length()-1
                pending^=1<<i
                box&=pending & ~adj[i]
            if not pending: return False
        while pending:
            i=pending.bit_length()-1
            if go(vertices & adj[i],k-1):return True
            pending^=1<<i
            vertices^=1<<i
        return False
    return go(2**n-1,k)

def main():
    adj=read_complement(Path(__file__).with_name('graph.g6').read_bytes().strip())
    for i,j,k in combinations(range(73),3):
        if not (adj[i]>>j&1 or adj[i]>>k&1 or adj[j]>>k&1): raise ValueError('triangle')
    for n in [70,73]:
        for k,expected in [(15,False),(14,True)]:
            actual=finds_clique(adj,n,k)
            if actual!=expected: raise ValueError((n,k,actual))
            print(n,k,actual)
    # Negative control for the no-15 claim on the empty original graph.
    if not finds_clique([32767 ^ (1<<i) for i in range(15)],15,15):
        raise ValueError('planted clique missed')
    print('second graph check complete')

if __name__=='__main__':main()
