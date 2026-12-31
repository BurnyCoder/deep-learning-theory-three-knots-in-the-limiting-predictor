"""Generate the mathematical review. Run from this directory with ReportLab.
Uses the DejaVu Sans and Serif families. Set DEJAVU_DIR if needed.
"""
from pathlib import Path
from math import atan2, cos, sin, pi
import os, re
from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor as C
from reportlab.lib.pagesizes import A4
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfbase import pdfmetrics
from reportlab.platypus import Paragraph
from reportlab.lib.styles import ParagraphStyle
fontdir = Path(os.environ.get("DEJAVU_DIR","/usr/share/fonts/truetype/dejavu"))
for name,base in [('S','DejaVuSans'), ('B','DejaVuSans-Bold'), ('R','DejaVuSerif'),
                  ('RB','DejaVuSerif-Bold'),('I','DejaVuSerif-Italic'),('M','DejaVuSansMono')]:
    pdfmetrics.registerFont(TTFont(name,str(fontdir/(base+".ttf"))))
pdfmetrics.registerFontFamily("S",normal="S",bold="B")
pdfmetrics.registerFontFamily("R",normal="R",bold="RB",italic="I")
w,h=A4
x=51
right=w-x
width=w-2*x
ink='#102E42'
green='#00685E'
rust='#AC441D'
muted='#465F71'
tint='#E9F5F2'
rule='#B8CDCE'
c=canvas.Canvas("ThreeKnotsReview.pdf",pagesize=A4)
c.setTitle("Three knots in the limiting predictor | Second mathematical audit")
c.setAuthor("ChatGPT")
src='https://jmlr.org/papers/volume23/21-1365/21-1365.pdf#page='
ljm='https://arxiv.org/pdf/2607.03613#page='
def url(label,href):
    return '<link color="'+green+'" href="'+href+'">'+label+'</link>'
def line(x1,y1,x2,y2,col=rule,th=.6):
    c.setLineWidth(th);c.setStrokeColor(C(col));c.line(x1,h-y1,x2,h-y2)
def rect(x1,y1,ww,hh,col):
    c.setFillColor(C(col));c.rect(x1,h-y1-hh,ww,hh,fill=1,stroke=0)
def txt(x1,y1,s,sz=10,f='S',col=ink,how='left'):
    c.setFont(f,sz);c.setFillColor(C(col))
    {'left':c.drawString,'right':c.drawRightString,'mid':c.drawCentredString}[how](x1,h-y1,s)
    tw=pdfmetrics.stringWidth(s,f,sz)
    if how=='left' and x1+tw>right+.4:print('overrun',s[:47],x1+tw-right)
    if how=='mid' and tw>width:print("wide",s,tw)
def p(s,sz=10.6,ld=15.4,after=7.6,xx=x,ww=width,font="R",col=ink):
    global y
    style=ParagraphStyle('par',fontName=font,fontSize=sz,leading=ld,textColor=C(col),
      spaceAfter=0,spaceBefore=0,allowWidows=1,allowOrphans=1,splitLongWords=0)
    item=Paragraph(s,style)
    _,ph=item.wrap(ww,h)
    item.drawOn(c,xx,h-y-ph)
    y+=ph+after
def head(n,tag,title,size=21):
    global y
    c.bookmarkPage('page'+str(n));c.addOutlineEntry(title,'page'+str(n),0)
    txt(x,39,"MATHEMATICAL AUDIT",8.6,'B',green)
    txt(x+122,39,tag,8.6,'S',muted)
    txt(right,39,"28 DEC 2026",8.6,'B',muted,"right")
    line(x,51,right,51,green,1)
    txt(x,87,title,size,'B')
    y=104
    line(x,793,right,793)
    txt(x,811,"THREE KNOTS",8.2,'B',green)
    txt(x+83,811,"Mean-field ReLU regression    /    Second review",8.2,'S',muted)
    txt(right,811,f"{n}   /   5",8.6,'B',green,"right")
def end():
    print("last content",round(y,1),"available",round(785-y,1))
    c.showPage()
def title(t):
    global y
    txt(x,y+15,t,12.4,'B',green)
    y+=23
def math(t,sz=11.2):
    global y
    txt(w/2,y+12.0,t,sz,'R',ink,'mid')
    y+=23.3
def small(t,extra=6.5):
    p(t,9.0,12.9,extra,font='S',col=muted)
def textbar(t,sz=10):
    global y
    y+=2
    r=Paragraph(t,ParagraphStyle('box',fontName='S',fontSize=sz,leading=sz*1.41,textColor=C(ink)))
    _,b=r.wrap(width-26,h)
    rect(x,y,width,b+18,tint);rect(x,y,2.4,b+18,green)
    r.drawOn(c,x+13,h-y-9-b);y+=b+29
def tbl(rows,widths,ht=22,sz=9.4):
    global y
    for j,row in enumerate(rows):
        if j==0:rect(x,y,width,ht,tint)
        for label,l,r in zip(row,widths,widths[1:]):
            txt(x+l+7,y+ht*.67,label,sz if j else sz-.3,'S' if j else 'B',ink if j else green)
            if pdfmetrics.stringWidth(label,'S' if j else 'B',sz if j else sz-.3)>r-l-10:print('cell wide',label)
        y+=ht;line(x,y,right,y)
    y+=10

head(1,'/   Verdict','Three knots in the limiting predictor',21.6)
p('The four-example construction passes a fresh mathematical and formal check. It attains the three-knot count on a <b>closed</b> interval for the limiting mean-field predictor, using a consistent capped activation. Only one knot is strictly between the samples.',11.3,16.3)
title('What was actually asked?')
p('In '+url('§9, p. 41',src+'41')+', Shevchenko, Kungurtsev and Mondelli (2022) ask “whether our theoretical bound of three knots is tight”. Their '+url('Definition 4.2',src+'14')+' counts both endpoints. Their '+url('Theorem 2',src+'15')+' quantifies over a family of approximating functions. These two readings lead to different conclusions.')
tbl([['Question','What the audit establishes'],
     ['Corners of the fixed limit','Three occur. A universal bound of two fails.'],
     ['Knots of varying approximants','Two suffice given the approximation and inner limit.'],
     ['Literally all printed assumptions','The bound (3.8) is incompatible with a finite cap.'],
     ['Finite-width training by SGD','No training convergence claim was checked.']],
    [0,184,width],23,9.25)
title('The four-example test')
p('Write [z]₊ = max(z, 0). For any fixed λ &gt; 0, take the indicated training inputs and define the labels by yᵢ = f<sub>∗</sub>(xᵢ) + 4λqᵢ. These labels stay fixed as the limits are taken.')
math('f∗(x) = (−[−5x − 12]₊ / 13 + [3 − 4x]₊ / 5 + [12x − 5]₊ / 13) / 3')
tbl([['i','xᵢ','qᵢ','f∗(xᵢ)','yᵢ at λ = 1/100'],
     ['1','−4','−13/8','69/65','2591/2600'],
     ['2','−12/5','205/72','21/25','1717/1800'],
     ['3','3/4','−88/65','4/39','236/4875'],
     ['4','2','63/65','19/39','2564/4875']],
    [0,40,130,243,345,width],20.5,9.8)
p('The consecutive slopes are −9/65, −4/15, 8/195 and 4/13. Their differences at −12/5, 5/12 and 3/4 are −5/39, 4/13 and 4/15. All are nonzero. The new Lean proof identifies exactly these three points using ordinary real differentiability.')
textbar('<b>What changed in this review.</b> The saved theorem uses an integer schedule. The added proof covers independent real-valued limits of smoothing, inverse temperature and cutoff. The next two pages give a separate mathematical route to the same answer.')
p('For sufficiently small fixed λ the schedule in the original file eventually satisfies '+url('condition A1',src+'13')+'. Its upper constant is unspecified. The numerical choice 1/100 illustrates the verified model independently of that cutoff.',10.0,14.4,8)
small('This review was generated by ChatGPT to check its earlier work. It uses a fresh environment, a second checker and a different proof strategy. It has not been externally refereed.')
end()

head(2,'/   Independent calculation','A check on the unit circle')
p('For neuron p = (a,w,b), let φₚ(x) = a[wx + b]₊, c(p) = (a² + w² + b²)/2 and Dg = Σᵢ qᵢg(xᵢ). We need Dφₚ ≤ c(p) and an exact description of equality. The original code factors piecewise quadratics in the threshold. This check searches the unit circle in (w,b) using rational arithmetic.')
title('Why only finitely many directions matter')
p('On the unit circle let R(w,b) = Σᵢ qᵢ[wxᵢ + b]₊. Each equation wxᵢ + b = 0 cuts the circle twice. On each of the eight arcs the active set S is fixed, so R(u) = v · u with v = Σᵢ∈S qᵢ(xᵢ,1). The maximum of |R| lies at an endpoint or along ±v, when feasible. If v is zero the whole arc gives zero.')
# Figure of the eight activation sectors with the equality directions.
cx,cy,r=x+104,y+87,69
c.setFillColor(C('#F4F8F8')); c.setStrokeColor(C(green));c.setLineWidth(1)
c.circle(cx,h-cy,r,fill=1,stroke=1)
line(cx-r-8,cy,cx+r+8,cy,rule,.6);line(cx,cy-r-8,cx,cy+r+8,rule,.6)
txt(cx+r+11,cy+3,'w',8,'I',muted);txt(cx+6,cy-r-6,'b',8,'I',muted)
for v in [-4,-12/5,3/4,2]:
    norm=(1+v**2)**.5
    line(cx-r/norm,cy-r*v/norm,cx+r/norm,cy+r*v/norm,'#87ABB1',.9)
for w0,b0,tag,dx,dy in [(-5/13,-12/13,'A',-11,13),(12/13,-5/13,'C',7,9),(-4/5,3/5,'B',-15,-4)]:
    xx=cx+r*w0; yy=cy-r*b0
    line(cx,cy,xx,yy,rust,1.8)
    c.setFillColor(C(rust));c.setStrokeColor(C('#FFFFFF'));c.setLineWidth(.9)
    c.circle(xx,h-yy,4.2,fill=1,stroke=1);txt(xx+dx,yy+dy,tag,10.2,'B',rust)
xx=x+218
txt(xx,y+19,'MAXIMUM OF R² ON EACH CLOSED ARC',8.55,'B',green)
for k,(mask,val) in enumerate([('0000','0'),('0001','3969/4225'),('0011','1'),('0111','212521/232713'),('1000','1'),('1100','1'),('1110','1'),('1111','212521/232713')]):
    tx=xx+(k//4)*138;ty=y+43+(k%4)*19
    txt(tx,ty,mask,9.3,'M',muted);txt(tx+34,ty,val,8.7,'B' if val=='1' else 'S',rust if val=='1' else ink)
base=y
y=base+116
p('Each 1 marks an active input in the given order. Adjacent arcs can share an endpoint. Four arcs reach equality, at three distinct directions in total.',9.2,13,0,xx,width-219,'S',muted)
y=base+181
p('The check divides R(u)² by u · u on each candidate ray. Hence |Dφₚ| ≤ |a|√(w²+b²) ≤ c(p). At positive equality |a| = √(w²+b²), with sign fixed by R. Normalizing c(p) to one leaves exactly the triples below.')
tbl([['Neuron','(a, w, b)','Knot','Jump after weighting by 1/3'],
    ['A','(−1, −5/13, −12/13)','−12/5','−5/39'],
    ['C','(1, 12/13, −5/13)','5/12','4/13'],
    ['B','(1, −4/5, 3/5)','3/4','4/15']],[0,70,234,308,width],20.5,9.3)
title('Why the prediction is unique')
p('Write J(f,u) = Σᵢ(f(xᵢ) − yᵢ)²/8 + λu, where u is mean cost. The equal mixture has u = Df<sub>∗</sub> = 1. Expanding the square using the labels gives')
math('J(f,u) − J(f∗,1) = Σᵢ(f(xᵢ) − f∗(xᵢ))² / 8 + λ(u − Df).',11)
p('Both terms are nonnegative. At optimality, only equality directions can carry positive cost. Evaluating A, C, B on the first three inputs gives determinant 2016/4225, fixing all three coefficients at 1/3. The function is unique even if its parameter distribution is not.')
small('Reproduction file  /  sectors.py checks all sectors with exact fractions from the four printed labels.')
end()

head(3,'/   Independent proof','Why the equilibrium selects the curve')
p('This argument checks the limit without using the original proof’s Gibbs stationarity calculation or its ultrafilter argument. Let T = 1/β, λ &gt; 0 fixed, ρ a probability density on parameter space, f its mean capped prediction, and u = ∫ cρ. The free energy from '+url('equation (3.5)',src+'8')+' is F(ρ) = J(f,u) + T ∫ ρ log ρ.')
title('1    Positive temperature gives a unique density')
p('For every a &gt; 0 and r ≥ 0, r log r ≥ −acr − exp(−ac−1), by scalar minimization with c fixed. Taking a = λ/(2T) bounds F below by λu/2 minus a finite constant. Thus a density with finite second moment and ∫ ρ log ρ = +∞ cannot improve the optimum. A Gaussian supplies a finite competitor.')
p('The midpoint of two densities ρ, η satisfies the following inequality by convexity of the loss and strict convexity of the entropy term.')
math('(F(ρ) + F(η))/2 − F((ρ + η)/2)  ≥  (T/8) ‖ρ − η‖₁².',11.0)
p('Indeed, at values r and s the entropy midpoint gap is at least (r−s)²/[4(r+s)], with zero at r+s = 0. Substitute z = (r−s)/(r+s) and use the second derivative 2/(1−z²) ≥ 2 of (1+z) log(1+z) + (1−z) log(1−z). Integrate and use Cauchy–Schwarz. Any minimizing sequence is Cauchy in L¹. Its limit has mass one. Along an almost everywhere convergent subsequence the moment is bounded by Fatou. Fatou applies also to the combined integrand after adding T exp(−λc/T−1). Bounded features give convergence of predictions. Thus the minimum is attained and is unique up to null sets.')
title('2    Remove smoothing first')
p('At fixed cutoff m and T, the rounded weight clip differs from the hard clip by at most 1/τ. The activation cap is 1-Lipschitz and the softplus error is at most 1/τ. At fixed x this gives uniform feature error at most [2m² + m(|x|+1)]/τ. The two free energies therefore differ uniformly over finite-energy densities by a quantity tending to zero. Smoothed minimizers are a minimizing family for the hard problem. The midpoint inequality gives L¹ convergence, hence pointwise convergence of the predictors.')
title('3    Send T to zero and m to infinity')
p('Take equal masses uniform on balls of radius T about A, C and B. The entropic term is O(T |log T|), and the rest converges to J(f<sub>∗</sub>,1) by local feature convergence. Hence the optimal limsup is at most this value. Using a = 1 in the first inequality bounds u uniformly for T &lt; λ/2 and gives J(f,u) ≤ F(ρ) + o(1).')
p('Project the weights by clipping, and evaluate the resulting exact ReLU at the four inputs and one arbitrary test point. The mean error vanishes by the estimate on page 4. By degree-two homogeneity, this vector of five values lies in u times the convex hull of zero and the evaluation vectors with c = 1. This hull is compact. Every subsequential limit of values and cost thus has a finite neuron representation of cost at most the limiting u. The gap on page 2 forces equality and fixes the test value at f<sub>∗</sub>(x). Every subsequence gives the same answer.')
end()

head(4,'/   Scope and assumptions','Where the wording matters')
title('A finite plateau cannot dominate an unbounded line')
p('On '+url('p. 9 of the paper',src+'9')+', the smoothed activation tends to 2m² at positive infinity. The lower side of (3.8) requires it to be at least [z]₊ − 1/τ for every z. These requirements contradict each other for fixed finite m and τ. The new theorem <b>incompatible</b> proves this for any finite plateau. A second issue is that agreement with ReLU around zero excludes global C⁴ regularity there after smoothing is removed.')
p('The checked cap S agrees with ReLU through m². From m² to 3m² it takes the value m²(1 + H(z/m² − 1)), then stays at 2m². On [0,2], H starts with H(0) = 0 and H′(0) = 1. Its second derivative is −(195/256)(1 − (t−1)⁴)³. Integrating gives H(2) = 1 and H′(2) = 0. Derivatives two through four vanish at both ends. Hence S is 1-Lipschitz. Applying it to softplus gives a consistent replacement for (3.8).')
math('|S(softplusτ(z)) − S(z)| ≤ 1/τ.',11.4)
p('The weight clip uses the same transition scaled to [m−1/τ, m+1/τ] and extended oddly. The derivative and Lipschitz checks here are outside Lean. The original Lean proof uses the bound 1/τ + 2z²/m² relative to ordinary ReLU. For weights clipped by π, it deduces the following estimate, with δ = 0 after smoothing and δ = 1/τ beforehand.')
math('|Kₚ(x) − φ(πp, x)| ≤ (δ + 8(x²+1)/m)(1 + c(p)).',10.9)
p('To check the tail curvature by hand, write s = softplusτ(z). When s ≥ m², the derivative satisfies 0 &lt; s′ ≤ 1 and s″ ≤ τ exp(−τm²). The chain rule gives m² |(S ∘ s)″| ≤ 195/256 + τm² exp(−τm²) &lt; 1 for τm² ≥ 4.',10.3,14.6,6.7)
title('A fixed function and a varying approximation')
p('Let f be a continuous spline on the line. Suppose any three knots in a closed grid cell [a,b] must include both endpoints. Then [a,b) has at most two knots. Pick a small d &gt; 0 such that [a−d,a) contains no knots at every left endpoint. Local affinity to the left and finiteness of the grid allow one d for all cells.')
p('The knots of g(x) = f(x−d) in [a,b] come from knots of f in [a−d,b−d], hence from [a,b). On the finite union of compact cells, g can be made uniformly as close to f as desired. Choose the shift separately at each outer index, with a tolerance tending to zero, before taking the inner limit.')
p('Theorem 2 takes an inner limit of absolute errors. To transfer that limit, <b>two_from_three</b> requires inner prediction convergence. For the actual example <b>real_parameters</b> proves this directly. In the source see '+url('Lemma A.4',src+'49')+' with bounded features at fixed m. A related result appears in '+url('Liang et al., Lemma 3',ljm+'9')+'.')
textbar('<b>What this does not prove.</b> Two is a sufficient bound for moving approximants. This example alone cannot prove its minimality. Moving the two outer knots slightly outward and keeping the middle one fixed even gives one per cell here.')
end()

head(5,'/   Verification and prior work','What the check establishes')
p('The saved standalone source and the versions inside both saved archives were identical. The archives contained no compiled project proofs. I rebuilt the original and the first supplement with Lean 4.19.0, mathlib v4.19.0, trust level zero and warnings as errors. I applied the same checks to the new supplement.')
tbl([['Source','Lines','Theorem constants','What it proves'],
    ['ThreeKnots.lean','2,201','234','Gibbs equilibrium and exact limit'],
    ['KnotAudit.lean','331','30','Uniqueness and spline translation'],
    ['LimitCheck.lean','346','30','Real limits and differentiability']],[0,121,174,302,width],22,9.1)
p('All 294 theorem constants, including auxiliaries, passed kernel replay. The only reachable axioms were propext, Classical.choice and Quot.sound. The replay starts from imported dependencies and excludes listed compiler helpers. A separate '+url('Lean4Lean', 'https://github.com/digama0/lean4lean')+' run checked the proofs of each project module. It derives from Lean’s C++ implementation, so some errors could be shared. Neither replay independently rechecks all of mathlib.')
title('How to read the new statements')
p('<b>real_parameters</b> first proves minimizers exist. It then quantifies over every choice of them. At each real x it proves the inner prediction limit as τ → ∞ for fixed (β,m), followed by convergence to f<sub>∗</sub> as β and m independently go to infinity. It also proves joint convergence. This holds for fixed λ &gt; 0. The clamps on β, τ and m do nothing on β, τ ≥ 1 and m ≥ 2.')
p('<b>derivative_check</b> characterizes exactly where f<sub>∗</sub> fails to be differentiable. <b>two_for_the_example</b> proves coexistence with a two-knot approximating family on all five cells. The alternate arguments on pages 2 and 3 explain independent checks. The Lean files use the original analytic route.')
title('How much appears new?')
p(url('<b>Liang, Jacobs and Montúfar (2026)</b>',ljm+'65')+' recover the endpoint restriction in Appendix H, Corollary 20. Their explicit two-point analysis in Proposition 7 does not realize the three-corner configuration. Their '+url('Appendix A.1',ljm+'28')+' also gives a consistent cap convention.')
p(url('<b>Kim, Mishkin and Pilanci (2025)</b>','https://arxiv.org/pdf/2411.07729#page=40')+' design inputs and labels via a dual problem for nonunique interpolators. '+url('<b>Del Grande, Brune and Carioni (2026)</b>','https://arxiv.org/pdf/2603.17785#page=9')+' use dual regions to study sparsity. '+url('<b>Boursier and Flammarion (2023)</b>','https://arxiv.org/pdf/2303.01353#page=4')+' allow a free affine skip in the relevant interpolation result. These are antecedents for the methods and nearby questions.')
textbar('<b>Priority remains open.</b> The specific signed three-contact example with a proved Gibbs limit is the candidate contribution. Searches across the web, arXiv, SciSpace and citation records did not locate an earlier resolution. A search cannot establish priority. The archive documents its coverage.')
end()
c.save()

