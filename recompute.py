"""Independent exact rederivation. Run with Python 3 and SymPy, without -O."""
import sympy as sp

if not __debug__:
    raise RuntimeError("Run without -O to enable all checks.")

Q = sp.Rational
t, x, s = sp.symbols("t x s", real=True)
X = [sp.Integer(-4), -Q(12,5), Q(3,4), sp.Integer(2)]
T = [X[1], Q(5,12), X[2]]
assert X[0] < T[0] < T[1] < T[2] < X[3]
print("SymPy", sp.__version__)

# Recover q from the desired values at the two left-hinge contacts and
# the value and derivative at the right-hinge contact. No q is assumed.
q0 = sp.symbols("q0:4")
L = sum(q0[i]*(t-X[i]) for i in [0,1])
R = sum(q0[i]*(X[i]-t) for i in [2,3])
cap = sp.sqrt(1+t*t)
equations = [(L+cap).subs(t,T[0]), (L-cap).subs(t,T[2]),
             (R-cap).subs(t,T[1]), sp.diff(R-cap,t).subs(t,T[1])]
solutions = sp.solve(equations,q0,dict=True)
assert len(solutions)==1
q = [solutions[0][i] for i in q0]
assert q == [-Q(13,8),Q(205,72),-Q(88,65),Q(63,65)]
assert abs(sum(q))<1  # constant units
print("Recovered dual vector",q)

# Each exact quadratic has a complete list of real roots. Test the sign
# on every connected component of the complement using an exact sample.
hits = {"L":set(),"R":set()}
def sample(a,b):
    if a == -sp.oo:
        return b-1
    if b == sp.oo:
        return a+1
    return (a+b)/2

cuts = [-sp.oo]+X+[sp.oo]
for j,(a,b) in enumerate(zip(cuts,cuts[1:])):
    for name,F in [("L",sum((t-X[i])*q[i] for i in range(j))),
                   ("R",sum((X[i]-t)*q[i] for i in range(j,4)))]:
        P = sp.Poly(1+t*t-F**2,t)
        assert not P.is_zero
        roots = sorted({r for r in P.real_roots() if a <= r <= b})
        hits[name].update(roots)
        edges = sorted({a,b,*roots})
        for lo,hi in zip(edges,edges[1:]):
            assert P.eval(sample(lo,hi))>0
        print(name, (a,b), sp.factor(P.as_expr()), "contacts", roots)
assert hits == {"L":{T[0],T[2]},"R":{T[1]}}
print("Exact contacts",hits)

# Use the contacts to construct normalized *signed* neurons.
atoms = []
for k,direction,sign in [(T[0],-1,-1),(T[2],-1,1),(T[1],1,1)]:
    w = direction/sp.sqrt(1+k*k)
    b = -k*w
    assert sign**2+w*w+b*b==2
    atoms.append((sign,w,b))
A = sp.Matrix([[a*max(w*u+b,0) for a,w,b in atoms] for u in X])
assert A.T*sp.Matrix(q) == sp.ones(3,1)
assert A[:3,:].det()!=0
print("First three rows, signed normalized basis",A[:3,:])
print("Determinant",A[:3,:].det())
values = A * sp.ones(3,1)/3
assert list(values)==[Q(69,65),Q(21,25),Q(4,39),Q(19,39)]
assert sp.Matrix(q).dot(values)==1
labels = values+4*s*sp.Matrix(q)
assert list(labels.subs(s,Q(1,100)))==[Q(2591,2600),Q(1717,1800),Q(236,4875),Q(2564,4875)]
print("Labels",list(labels.subs(s,Q(1,100))))
f = sp.Matrix(sp.symbols("f0:4"))
m = sp.Symbol("m")
def J(g,u):
    return (g-labels).dot(g-labels)/8+s*u
assert sp.expand(J(f,m)-J(values,1)-(f-values).dot(f-values)/8-s*(m-sp.Matrix(q).dot(f)))==0
print("Risk identity correct")
pieces=[]
for z in [T[0]-1,(T[0]+T[1])/2,(T[1]+T[2])/2,T[2]+1]:
    basis = sp.Matrix([[a*(w*x+b) if w*z+b>0 else 0 for a,w,b in atoms]])
    coeff = basis*A[:3,:].inv()
    expected = sp.Matrix([[(-5*x-12)/8 if -5*z-12>0 else 0,0,0]])
    expected[1] = -Q(95,63)*expected[0]+(5*(3-4*x)/63 if 3-4*z>0 else 0)
    expected[2] = (12*x-5)/4 if 12*z-5>0 else 0
    assert (coeff-expected).applyfunc(sp.expand)==sp.zeros(1,3)
    pieces.append(sp.expand(sum(basis)/3))
assert all(pieces[i].subs(x,k)==pieces[i+1].subs(x,k) for i,k in enumerate(T))
slopes = [sp.diff(p,x) for p in pieces]
assert slopes==[-Q(9,65),-Q(4,15),Q(8,195),Q(4,13)]
print("Pieces",pieces,"slopes",slopes)

# Check the construction of the saturation shoulder in the prose.
def primitive(z):
    return z**2/2-z**6/10+z**10/30-z**14/182
H = t/2-Q(195,256)*(primitive(t-1)-primitive(sp.Integer(-1)))
assert sp.expand(sp.diff(H,t,2)+Q(195,256)*(1-(t-1)**4)**3)==0
for point,jet in [(0,[0,1,0,0,0]),(2,[1,0,0,0,0])]:
    assert [sp.diff(H,t,i).subs(t,point) for i in range(5)]==jet
print("Both endpoint derivative lists through order four verified.")
print("All exact checks passed.")
