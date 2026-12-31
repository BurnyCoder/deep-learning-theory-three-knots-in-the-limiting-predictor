"""An exact check on the unit circle, using only the Python standard library.

The four inputs cut the circle into eight closed sectors. A linear functional
on an arc has extrema at the ends or at one of its two normal directions.
All comparisons use squared ratios, and thus rational arithmetic suffices.
No project code, plot or previous certificate procedure is imported.
"""
from fractions import Fraction as F
from itertools import product, permutations

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

X = (F(-4), F(-12, 5), F(3, 4), F(2))
Y = (F(2591,2600), F(1717,1800), F(236,4875), F(2564,4875))
lam = F(1,100)

def curve(x):
    return (-max(-5*x-12, F(0))/13 + max(3-4*x, F(0))/5
            + max(12*x-5, F(0))/13)/3

# Recover the dual functional from the published sample labels and the function.
V = list(map(curve,X))
Q = [(y-v)/(4*lam) for y,v in zip(Y,V)]
print("sample predictions", *V)
print("scaled residuals", *Q)
assert sum(q*v for q,v in zip(Q,V)) == 1
def dot(x,y):
    return sum(a*b for a,b in zip(x,y))
def affine(u,x):
    return u[0]*x + u[1]
def response(u):
    return dot(Q,[max(affine(u,x),0) for x in X])
def inside(mask,u):
    return all((1 if m else -1)*affine(u,x)>=0 for m,x in zip(mask,X))

boundary = [(F(e), -e*x) for x in X for e in (1,-1)]
hits = set()
valid = 0
for mask in product([0,1],repeat=4):
    # A nonconstant affine function on sorted inputs has a single change of sign
    # at most. A zero at a training input can be put on either side.
    ends = [r for r in boundary if inside(mask,r)]
    if not ends:
        assert sum(a!=b for a,b in zip(mask,mask[1:])) > 1
        continue
    assert len(ends) == 2
    valid += 1
    normal = (sum((m*q*x for m,q,x in zip(mask,Q,X)),F(0)),
              sum((m*q for m,q in zip(mask,Q)),F(0)))
    candidates = ends.copy()
    if any(normal):
        for e in (-1,1):
            u = tuple(e*t for t in normal)
            if inside(mask,u):
                candidates.append(u)
    largest=F(0)
    for u in candidates:
        v = response(u)
        assert v == dot(normal,u)
        ratio = v**2/dot(u,u)
        assert ratio <= 1
        largest=max(largest,ratio)
        if ratio == 1:
            # At equality the vector length is |response|, a rational number.
            a=1 if v>0 else -1
            w,b = (t/abs(v) for t in u)
            assert w*w + b*b == 1
            hits.add((a,w,b))
    print("".join(map(str,mask)), "squared maximum", largest)
assert valid == 8
print("signed unit contacts")
atoms=sorted(hits, key=lambda a:-a[2]/a[1])
for a,w,b in atoms:
    print(a,w,b,"threshold",-b/w,"slope jump",a*abs(w)/3)
assert len(atoms)==3
assert [-b/w for a,w,b in atoms]==[X[1],F(5,12),X[2]]
assert [a*abs(w)/3 for a,w,b in atoms]==[-F(5,39),F(4,13),F(4,15)]
A=[[a*max(w*x+b,0) for a,w,b in atoms] for x in X]
assert [sum(row)/3 for row in A] == V
det=F(0)
for i,j,k in permutations(range(3)):
    inv=(i>j)+(i>k)+(j>k)
    det+=(-1)**inv * A[0][i]*A[1][j]*A[2][k]
# Columns ordered by knot location, so the sign differs from the original audit.
assert det == F(2016,4225)
print("determinant with columns sorted by increasing threshold",det)
print("All eight sectors and the rank check passed.")

