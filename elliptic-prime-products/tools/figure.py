"""Plot the verified samples as a vector figure with direct labels."""
from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor
from pathlib import Path


def draw(samples, destination):
    rows = [tuple(map(float, r.split())) for r in Path(samples).read_text().splitlines()]
    blue, amber, muted = "#12558a", "#ac4413", "#3e4f5b"
    c = canvas.Canvas(str(destination), pagesize=(455, 133), invariant=1, pageCompression=1)
    c.setAuthor("twinheterodox")
    c.setTitle("Observed prime products relative to prediction")
    x0, x1 = 30, 378
    a, b = rows[0][0], rows[-1][0]

    def x(p):
        return x0 + (x1-x0)*(p-a)/(b-a)

    def y(r):
        return 61 + 1500*(r-1)

    def label(xpos, ypos, string, color=muted, size=9, align="right", face="Helvetica"):
        c.setFillColor(HexColor(color))
        c.setFont(face, size)
        method = {"left": c.drawString, "right": c.drawRightString, "mid": c.drawCentredString}
        method[align](xpos, ypos, string)

    for r in [.98, 1, 1.02, 1.04]:
        yp = y(r)
        c.setLineWidth(.7 if r == 1 else .34)
        c.setStrokeColor(HexColor("#83929a" if r == 1 else "#cdd6dc"))
        c.line(x0, yp, x1, yp)
        label(x0-5, yp-3, f"{r:.2f}")
    label(x1+6, y(1)-3, "Prediction", align="left")
    for p in [a, 1658000, 1662000, 1666000, b]:
        c.setStrokeColor(HexColor("#677786"))
        c.setLineWidth(.45)
        c.line(x(p), 18, x(p), 21)
        label(x(p), 6, f"{int(p):,}", size=8.7, align="mid")
    for j, color in [(1, blue), (2, amber)]:
        c.setStrokeColor(HexColor(color))
        c.setFillColor(HexColor(color))
        c.setLineJoin(1)
        c.setLineCap(1)
        c.setLineWidth(.92)
        path = c.beginPath()
        path.moveTo(x0, y(rows[0][j]))
        for row in rows[1:]:
            path.lineTo(x(row[0]), y(row[j]))
        c.drawPath(path)
        last = rows[-1][j]
        c.circle(x1, y(last), 1.65, fill=1, stroke=0)
        label(x1+6, y(last)-3, "d = " + ("1" if j == 1 else "5"),
              color, 9.5, "left", "Helvetica-Bold")
        label(x1+67, y(last)-3, f"{last:.4f}", color)
    c.showPage()
    c.save()
