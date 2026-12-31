"""Reproduce the two vector figures with Python 3 and ReportLab."""
import math
from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor
from pathlib import Path
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
try:
    d = Path('/usr/share/fonts/truetype/artifacts/inter')
    pdfmetrics.registerFont(TTFont('Ir',str(d/'Inter_400Regular.ttf')))
    pdfmetrics.registerFont(TTFont('Ib',str(d/'Inter_700Bold.ttf')))
    reg,bold='Ir','Ib'
except Exception:
    reg,bold='Helvetica','Helvetica-Bold'
ink='#112d40'; slate='#405e70'; teal='#006d65'; amber='#b85323'; grid='#cddade'; shade='#eaf5f2'; paper='#ffffff'
def pen(c,col,width=1,dash=()):
    c.setLineWidth(width);c.setStrokeColor(HexColor(col));c.setDash(list(dash))
def label(c,x,y,txt,size=8.5,col=slate,weight=reg,align='left'):
    c.setFont(weight,size);c.setFillColor(HexColor(col))
    {'left':c.drawString,'center':c.drawCentredString,'right':c.drawRightString}[align](x,y,txt)
def dot(c,x,y,r,bg,fg,w=1.1):
    pen(c,fg,w);c.setFillColor(HexColor(bg));c.circle(x,y,r,stroke=1,fill=1)
def path(c,ps,col=teal,w=2,dash=()):
    pen(c,col,w,dash);p=c.beginPath();p.moveTo(*ps[0])
    for xy in ps[1:]: p.lineTo(*xy)
    c.drawPath(p,stroke=1,fill=0)
W=478
x0,a,b,x3=xs=[-4,-12/5,3/4,2]
t=5/12
q=[-13/8,205/72,-88/65,63/65]
def f(x):
    return (-max(-5*x-12,0)/13+max(3-4*x,0)/5+max(12*x-5,0)/13)/3
def g(x,s):
    return sum(c*max(s*(u-x),0) for c,u in zip(q,xs))/math.hypot(1,x)
def graph():
    c=canvas.Canvas('predictor.pdf',pagesize=(W,212),invariant=True)
    c.setTitle('Four inputs and three changes of slope')
    X=lambda x:35+431*(x+4.16)/6.32
    Y=lambda v:25+134*v
    c.setFillColor(HexColor(shade));c.rect(X(a),Y(0),X(b)-X(a),Y(1.2)-Y(0),stroke=0,fill=1)
    for y in [0,.25,.5,.75,1]:
        pen(c,grid,.5);c.line(X(-4.16),Y(y),X(2.16),Y(y))
        label(c,28,Y(y)-3,('%g'%y),8,align='right')
    for x,n in zip([x0,a,t,b,x3],['-4','-12/5','5/12','3/4','2']):
        pen(c,'#90aaa8' if x in (a,b,t) else grid,.65,(2,2))
        c.line(X(x),Y(0),X(x),Y(1.2))
        label(c,X(x),8,n,8.5,teal if x in (a,b,t) else slate,bold if x in (a,b,t) else reg,'center')
    label(c,(X(a)+X(b))/2,169,'Closed middle interval',8.4,teal,bold,'center')
    c.setLineJoin(1)
    path(c,[(X(x),Y(f(x))) for x in [-4.16,a,t,b,2.16]],ink,2.1)
    for x,p in zip(xs,q):
        dot(c,X(x),Y(f(x)+p/25),2.9,paper,amber,1.25)
    for j,x in enumerate([a,t,b]):
        dot(c,X(x),Y(f(x)),3.45,teal,paper,1)
    for x,dx,dy,num in [(a,15,12,'1'),(t,-15,21,'2'),(b,9,24,'3')]:
        u,v=X(x)+dx,Y(f(x))+dy
        pen(c,teal,.6);c.line(X(x),Y(f(x)),u,v)
        dot(c,u,v,6.6,teal,teal,.2);label(c,u,v-2.8,num,7.7,paper,bold,'center')
    path(c,[(35,202),(52,202)],ink,2.2);label(c,58,199,'Limit predictor',8.7,ink,bold)
    dot(c,169,202,3.2,teal,teal,.1);label(c,178,199,'Slope change',8.7,teal,bold)
    dot(c,289,202,2.9,paper,amber,1.25);label(c,298,199,'Training label at weight decay 0.01',8.5,amber,bold)
    c.showPage();c.save()
def duals():
    c=canvas.Canvas('certificate.pdf',pagesize=(W,147),invariant=True)
    c.setTitle('Normalized responses of both orientations')
    X=lambda x:29+(x+4.5)/7*435
    Y=lambda y:71+49*y
    c.setFillColor(HexColor(shade));c.rect(X(a),Y(-1),X(b)-X(a),Y(1)-Y(-1),stroke=0,fill=1)
    for y in [-1,0,1]:
        pen(c,grid,.7);c.line(X(-4.5),Y(y),X(2.5),Y(y))
        label(c,22,Y(y)-2.5,str(y),8,align='right')
    for x,n in zip([x0,a,t,b,x3],['-4','-12/5','5/12','3/4','2']):
        pen(c,grid,.6,(2,2));c.line(X(x),Y(-1),X(x),Y(1))
        label(c,X(x),6,n,8.4,slate,bold,'center')
    ss=sorted(set([-4.5+7*i/900 for i in range(901)]+xs+[t]))
    for s,col,dash in [(1,amber,()),(-1,teal,(4,2))]:
        path(c,[(X(x),Y(g(x,s))) for x in ss],col,1.6,dash)
    for x,y,col in [(a,-1,teal),(b,1,teal),(t,1,amber)]:
        dot(c,X(x),Y(y),3,col,paper,.8)
    path(c,[(29,138),(51,138)],amber,1.6);label(c,57,135,'Right-facing hinge',8.5,amber,bold)
    path(c,[(193,138),(215,138)],teal,1.6,(4,2));label(c,221,135,'Left-facing hinge',8.5,teal,bold)
    label(c,465,135,'Threshold t',8.5,ink,bold,'right')
    c.showPage();c.save()
if __name__=='__main__':
    graph();duals()
