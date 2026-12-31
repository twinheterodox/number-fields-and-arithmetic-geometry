"""An area and the solid whose height is the product of the two ordinates."""

import math

from reportlab.lib.colors import HexColor
from reportlab.pdfgen.canvas import Canvas


def height(t):
    a, b = t * t, (1 - t) ** 2
    return 2 / math.sqrt((a + b) * (2 * a + 3 * b))


def draw(path):
    c = Canvas(str(path), pagesize=(448, 142), pageCompression=1, invariant=1)
    c.setAuthor("twinheterodox")
    c.setTitle("An area and its square")
    ink, navy, mint = map(HexColor, ("#16334a", "#1c6288", "#14685b"))
    c.setLineCap(1)
    c.setLineJoin(1)

    def plot(points, stroke, width=0.7, fill=None):
        p = c.beginPath()
        p.moveTo(*points[0])
        for xy in points[1:]:
            p.lineTo(*xy)
        if fill is not None:
            p.close()
            c.setFillColor(fill)
        c.setStrokeColor(stroke)
        c.setLineWidth(width)
        c.drawPath(p, stroke=1, fill=int(fill is not None))

    def text(x, y, word, face="Times-Roman", size=10.4, color=ink):
        c.setFont(face, size)
        c.setFillColor(color)
        c.drawCentredString(x, y, word)

    n = 96
    a, b, w, h = 28, 23, 151, 32.5
    top = [(a + w * i / n, b + h * height(i / n)) for i in range(n + 1)]
    plot([(a, b)] + top + [(a + w, b)], navy, 0.9, HexColor("#d8eaf4"))
    for i in range(1, 12):
        if i == 6:
            continue
        t = i / 12
        plot([(a + w * t, b), (a + w * t, b + h * height(t))], HexColor("#91b8ce"), 0.38)
    plot(top, navy, 1.45)
    plot([(a, b + 99), (a, b), (a + w + 7, b)], ink, 0.8)
    text(a - 1, b - 12, "0")
    text(a + w, b - 12, "1")
    text(a + w + 10, b - 3, "u", "Times-Italic")
    for j in [1, 2]:
        plot([(a - 2, b + j * h), (a + 2, b + j * h)], ink)
        text(a - 9, b + j * h - 3.4, str(j))
    text(a + 88, 115, "g(u)", "Times-Italic", 12.2, navy)
    text(a + w * 0.5, 48, "Area", "Times-Italic", 10.5, navy)
    text(221, 72, "square", "Times-Italic", 10.6)
    plot([(198, 64), (243, 64)], ink, 0.85)
    plot([(238, 67), (243, 64), (238, 61)], ink, 0.85)

    def pos(x, y, z=0):
        return (345 + 84 * (x - y), 66 - 25 * (x + y) + 13.6 * z)

    def roof(x, y):
        return pos(x, y, height(x) * height(y))

    def shade(f):
        components = (
            round((1 - f) * lo + f * hi)
            for lo, hi in zip((222, 242, 234), (101, 185, 164))
        )
        return HexColor("#" + "".join(f"{v:02x}" for v in components))

    # The depth of the projected mesh increases with x+y.
    n = 48
    for diag in range(2 * n - 1):
        for i in range(max(0, diag - n + 1), min(n - 1, diag) + 1):
            j = diag - i
            x, y = i / n, j / n
            tx, ty = (i + 1) / n, (j + 1) / n
            face = [roof(x, y), roof(tx, y), roof(tx, ty), roof(x, ty)]
            white = shade(0.20 + 0.36 * x + 0.17 * y + 0.17 * height(x) / 2.55)
            plot(face, white, 0.42, white)
            for k, pair in [(i, face[:1] + face[-1:]), (j, face[:2])]:
                if k % 4 == 0:
                    plot(pair, mint, 0.34)
    for f, fill in [(lambda t: (1, t), "#83c9b6"), (lambda t: (t, 1), "#c5e7de")]:
        curve = [roof(*f(i / n)) for i in range(n + 1)]
        plot([pos(*f(0))] + curve + [pos(*f(1))], mint, 0.72, HexColor(fill))
        for j in range(1, 12):
            plot([pos(*f(j / 12)), roof(*f(j / 12))], mint, 0.35)
    for f in [lambda t: (0, t), lambda t: (t, 0), lambda t: (1, t), lambda t: (t, 1)]:
        plot([roof(*f(i / n)) for i in range(n + 1)], mint, 0.85)
    plot([pos(0, 1), pos(1, 1), pos(1, 0)], ink, 0.8)
    text(345, 134, "g(u)g(v)", "Times-Italic", 12.2, mint)
    text(295, 14, "u", "Times-Italic", 11.5)
    text(395, 14, "v", "Times-Italic", 11.5)
    c.showPage()
    c.save()
