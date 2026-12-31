"""One-dimensional knot coordinates for the audit. All positions share a scale."""
from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor
W,H=474,148
p=canvas.Canvas("translation.pdf",pagesize=(W,H))
p.setTitle("Counting the knots after translating by 1/5")
ink="#142C44"; gray="#546A7A"; blue="#215796"; copper="#A14218"
def txt(x,y,s,c=ink,sz=10,how="left",b=False):
    p.setFillColor(HexColor(c))
    p.setFont("Helvetica-Bold" if b else "Helvetica",sz)
    {"left":p.drawString,"mid":p.drawCentredString,"right":p.drawRightString}[how](x,y,s)
def line(a,b,x,y,c=gray,w=1,dash=[]):
    p.setDash(dash);p.setStrokeColor(HexColor(c));p.setLineWidth(w);p.line(a,b,x,y)
def dot(x,y,c):
    p.setDash([]);p.setFillColor(HexColor(c));p.setStrokeColor(HexColor("#ffffff"))
    p.setLineWidth(1.0);p.circle(x,y,5,fill=1,stroke=1)
a,c,b=-12/5,5/12,3/4
scale=lambda t: 85+78*(t+2.9)
p.setFillColor(HexColor("#EDF3FA"))
p.rect(scale(a),22,scale(b)-scale(a),99,fill=1,stroke=0)
for k,text in [(a,"-12/5"),(b,"3/4")]:
    line(scale(k),17,scale(k),123,gray,.72,[2,2])
    txt(scale(k),129,text,gray,9,"mid",True)
txt((scale(a)+scale(b))/2,129,"Closed training interval",blue,9.5,"mid",True)
txt(1,129,"Knot locations",ink,9.5,"left",True)
txt(472,129,"Count",ink,9.5,"right",True)
for y,t,d,col,score in [(95,"Limit",0,blue,3),(50,"Shifted",1/5,copper,2)]:
    txt(1,y-3,t,col,10,"left",True)
    txt(460,y-4,str(score),col,13,"mid",True)
    line(77,y,423,y,gray,.8)
    for k in (a,c,b):
        if not d:line(scale(k),y-6,scale(k+1/5),50+6,"#97ABBA",.95,[3,2])
        dot(scale(k+d),y,col)
txt(scale(c)-3,106,"5/12",blue,8.5,"mid",True)
txt(scale(b+.2)+3,32,"19/20",copper,8.5,"left",True)
txt(scale(c+.2)-4,32,"37/60",copper,8.5,"right",True)
txt(scale(a+.2)+1,32,"-11/5",copper,8.5,"mid",True)
txt(77,4,"All three knots move right by 1/5. The rightmost knot leaves the interval.",gray,9)
p.showPage();p.save()
