"""Check both fixed heights using all strict column transitions, without row transfer."""
from itertools import product
from math import comb

def edges(height):
    # Build a pair of complete columns from the top down.
    def extend(c, d, a, b, left):
        if left == 0:
            if c != d:
                yield c, d
            return
        for x in range(4):
            for y in range(4):
                if b - a <= y - x and min(a, x) <= min(b, y):
                    yield from extend(4*c+x, 4*d+y, x, y, left-1)
    for a,b in product(range(4), repeat=2):
        yield from extend(a,b,a,b,height-1)

def check(n, expected):
    e = list(edges(n+1))
    v = [1] * 4**(n+1)
    paths = []
    while any(v):
        paths.append(sum(v))
        if len(paths)>7:
            raise ValueError("more than six strict changes")
        w = [0]*len(v)
        for c,d in e:
            w[d] += v[c]
        v = w
    # Insert arbitrary repeats. Sum_{k>=0} binom(k,r) x^k = x^r/(1-x)^(r+1).
    # Remove the k=0 contribution before comparing with Barker.
    num = [0]*8
    for r,p in enumerate(paths):
        for j in range(7-r):
            num[r+j] += p*(-1)**j*comb(6-r,j)
    for j in range(8):
        num[j] -= paths[0]*(-1)**j*comb(7,j)
    if num != [0]+expected:
        raise ArithmeticError(num)
    print("n =",n,"strict path counts",paths,"numerator",num[1:])

if __name__ == "__main__":
    check(6,[233683,-355334,592371,-563481,333624,-114687,16384])
    check(7,[983950,-1406733,2363648,-2238796,1326626,-458751,65536])
