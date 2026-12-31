"""Two possible multiplicity tables with opposite column order."""

from reportlab.lib.colors import HexColor as color
from reportlab.pdfgen.canvas import Canvas


def draw(path):
    c = Canvas(str(path), pagesize=(426, 159), invariant=1, pageCompression=1)
    c.setTitle("Two local choices and their joint multiplicities")
    c.setAuthor("twinheterodox")
    ink = "#132c46"

    def text(x, y, s, sz=9.6, face="Times-Roman", tone=ink):
        c.setFillColor(color(tone))
        c.setFont(face, sz)
        c.drawCentredString(x, y, str(s))

    # Negate the column labels modulo three. Each pair is written without a comma.
    def label(i):
        return f"{i // 3}{i % 3}"

    for s, x in enumerate((23, 243)):
        w, h = 18.8, 12.9
        text(x + 4.5 * w, 146, ("Nine copies", "Ninety copies")[s], 12.8, "Times-Bold")
        for j in range(9):
            opp = 3 * (-(j // 3) % 3) + (-j) % 3
            text(x + (j + 0.5) * w, 130, label(opp), 8.8, "Helvetica")
        for i in range(9):
            y = 9 + (8 - i) * h
            text(x - 10.8, y + 3.25, label(i), 8.8, "Helvetica")
            for j in range(9):
                c.setFillColor(color("#175180" if i == j else ("#f0f3f6", "#d7ece8")[s]))
                c.rect(x + w * j + 0.35, y + 0.35, w - 0.70, h - 0.70, stroke=0, fill=1)
                text(
                    x + w * (j + 0.5),
                    y + 3.18,
                    s + int(j == i),
                    10.3,
                    "Times-Bold" if i == j else "Times-Roman",
                    "#ffffff" if i == j else ("#667480", "#153e43")[s],
                )
    c.showPage()
    c.save()
