"""Draw the division of labour between the two prime-counting arguments."""
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
from pathlib import Path

def draw(path):
    c=Canvas(str(path),pagesize=(445,86),invariant=1,pageCompression=1)
    c.setTitle("Two ranges of coefficient primes")
    c.setAuthor("twinheterodox")
    ink=HexColor("#112642")
    for a,b,color,head,sub in [(18,196,'#15559b','Count conjugacy classes','One finite cover for each prime'),
                           (196,428,'#006952','Use one good reduction','The same test works for the entire tail')]:
        c.setFillColor(HexColor(color))
        c.setFont("Times-Bold",11.1)
        c.drawCentredString((a+b)/2,69,head)
        c.setFillColor(ink)
        c.setFont("Times-Roman",10.1)
        c.drawCentredString((a+b)/2,54,sub)
        c.setStrokeColor(HexColor(color))
        c.setLineWidth(2.1)
        c.line(a,41,b,41)
    c.setLineWidth(1); c.setStrokeColor(ink)
    for x in (18,196):
        c.line(x,36,x,46)
    c.setFillColor(HexColor("#006952"))
    v=c.beginPath(); v.moveTo(433,41); v.lineTo(424,45); v.lineTo(424,37); v.close()
    c.drawPath(v,fill=1,stroke=0)
    c.setFillColor(ink);c.setFont("Times-Italic",11)
    c.drawCentredString(18,23,'L')
    c.drawCentredString(196,23,'M(N)')
    c.setFont("Times-Roman",10.1)
    c.drawCentredString(21,10,'fixed')
    c.drawCentredString(196,10,'a power of log N')
    c.drawRightString(430,19,'coefficient prime')
    c.showPage();c.save()
if __name__=='__main__':
    draw(Path("ranges.pdf"))
