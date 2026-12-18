"""Separate column enumeration using only the adjacent inequalities and the claimed RHS."""
from itertools import product
from verify import rhs

def permitted(c,d):
    return all(d[i]-c[i] <= d[i+1]-c[i+1] and min(c[i:i+2])<=min(d[i:i+2])
               for i in range(len(c)-1))

def audit(n):
    states=list(product(range(4),repeat=n+1))
    edges=[[i for i,c in enumerate(states) if permitted(c,d)] for d in states]
    v=[1]*len(states)
    for k in range(7):
        if 432*sum(v)!=rhs(n,k):
            raise ArithmeticError((n,k))
        v=[sum(v[i] for i in row) for row in edges]
    print(f'Checked {len(states)} columns of height {n+1}, k = 0 through 6')

if __name__=='__main__':
    for n in range(1,5):
        audit(n)
