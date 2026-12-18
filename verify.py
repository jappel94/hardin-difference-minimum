"""Exact finite certificate for Hardin's A250853. Python 3.9+, standard library."""
from itertools import product
from math import comb

def first(m,k):
    # Compress consecutive identical columns, then restore their run lengths.
    pairs=list(product(range(m+1),repeat=2))
    succ={(a,b):[(c,d) for c,d in pairs if (c,d)!=(a,b)
                  and c-a<=d-b and min(a,b)<=min(c,d)] for a,b in pairs}
    out=[0]*(m+1)
    for start in range(m+1):
        count={(a,start):1 for a in range(m+1)}
        for r in range(2*m+1):
            nxt={}
            for p,t in count.items():
                u=p[1]-start
                if not 0<=u<=m or r>m+u:
                    raise ValueError('degree bound')
                out[u]+=comb(k,r)*t
                for q in succ[p]:
                    nxt[q]=nxt.get(q,0)+t
            count=nxt
        if count:
            raise ValueError('long chain')
    return out

def count(m,n,k):
    a=first(m,k)
    for _ in range(n-1):
        a=[(m+1-v)*sum(a[u]*(comb(k+v-u-1,v-u) if v>u else 1)
                        for u in range(v+1)) for v in range(m+1)]
    return sum(a)

# Coefficients of 432*T in ascending powers of k. Signs included.
P=[[0,-48,356,-78,-100,-54,-4],
   [0,-468,1944,3708,1692,432,36],
   [0,-4128,-11328,-10302,-3840,-798,-60],
   [1728,7086,10759,7440,2458,450,31]]

def rhs(n,k):
    return sum(j**n*sum(c*k**i for i,c in enumerate(p)) for j,p in enumerate(P,1))

def direct(m,n,k):
    # Independent enumeration from the two inequalities.
    ans=0
    for a in product(range(m+1),repeat=(n+1)*(k+1)):
        w=k+1
        if all(a[i+1]-a[i]<=a[i+w+1]-a[i+w] and
               min(a[i],a[i+w])<=min(a[i+1],a[i+w+1])
               for i in range(n*w) if i%w<k):
            ans+=1
    return ans

if __name__=='__main__':
    for n in range(1,5):
        row=[count(3,n,k) for k in range(7)]
        print(n,row)
        for k,value in enumerate(row):
            if 432*value!=rhs(n,k):
                raise ValueError((n,k,value,rhs(n,k)))
    for n in (6,7):
        a=[0]+[count(3,n,k) for k in range(1,8)]
        print('GF',n,[sum((-1)**i*comb(7,i)*a[j-i] for i in range(j+1))
                      for j in range(1,8)])
    for args in [(1,2,3),(2,2,2),(3,1,2),(3,2,2),(3,3,1)]:
        if direct(*args)!=count(*args):
            raise ValueError(args)
    print('PASS: 28 polynomial certificate entries and five direct checks')
