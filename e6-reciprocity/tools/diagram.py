"""Draw the common array and its two sets of totals."""
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor


def draw(path):
    c = Canvas(str(path), pagesize=(450, 104), invariant=1, pageCompression=1)
    c.setTitle("Rows and columns of the same nine multiplicities")
    c.setAuthor("twinheterodox")
    ink, blue, green = map(HexColor, ('#19293C', '#194d87', '#006153'))

    def label(x, y, s, color=ink, face='Times-Roman', size=11):
        c.setFillColor(color)
        c.setFont(face, size)
        c.drawCentredString(x, y, s)

    def indexed(x, y, symbol, sub, color):
        x -= 1.8 * len(sub)
        label(x, y, symbol, color, 'Times-Italic', 12)
        c.setFont('Times-Roman', 8)
        c.drawString(x + (5 if symbol=='m' else 4), y-2.5, sub)

    def segment(x1, y1, x2, y2, color, width=.75):
        c.setStrokeColor(color)
        c.setLineWidth(width)
        c.line(x1, y1, x2, y2)

    def heading(x, y, title, color):
        parts = [(ch, 8 if ch.isdigit() else 12) for ch in title]
        c.setFillColor(color)
        x -= sum(c.stringWidth(ch, 'Times-Bold', z) for ch, z in parts) / 2
        for ch, z in parts:
            c.setFont('Times-Bold', z)
            c.drawString(x, y-(2 if ch.isdigit() else 0), ch)
            x += c.stringWidth(ch, 'Times-Bold', z)

    # Any row may be exceptional. Keep the original row and column order.
    x, y, w, h = 181, 26, 39, 25
    c.setFillColor(HexColor('#f1f4f8'))
    c.rect(x,y,3*w,3*h,fill=1,stroke=0)
    for n in range(4):
        segment(x+n*w,y,x+n*w,y+3*h,HexColor('#bdcbd9'),.55)
        segment(x,y+n*h,x+3*w,y+n*h,HexColor('#bdcbd9'),.55)
    for i in range(3):
        cy=y+(2.5-i)*h
        for j in range(3):
            indexed(x+(j+.5)*w,cy-3,'m',str(i)+str(j),ink)
        segment(x-10,cy,x-2,cy,blue)
        indexed(x-21,cy-3,'R',str(i),blue)
    for j in range(3):
        cx=x+(j+.5)*w
        segment(cx,y-2,cx,y-8,green)
        indexed(cx,5,'C',str(j),green)
    segment(144,34,144,93,blue)
    for end in (34,93):
        segment(144,end,148,end,blue)
    heading(68,79,'The A8 trace',blue)
    label(68,60,'Two row totals agree.')
    label(68,46,'The third differs by one.')
    segment(293,9,374,9,green)
    segment(374,9,374,33,green)
    heading(374,79,'The E6 + A2 trace',green)
    label(374,60,'The three column totals')
    label(374,46,'cannot all be equal.')
    c.showPage()
    c.save()
