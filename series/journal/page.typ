// The page of draft.pdf. pandoc fills the names between dollar signs.
#set document(title: [$title$], date: none)
#set page(paper: "a4", margin: 2.5cm, numbering: "1")
#set text(font: "New Computer Modern", size: 11pt, lang: "en", region: "gb")
#set par(justify: true, leading: 0.68em, spacing: 1.05em)
#set math.equation(numbering: "(1)")
#set enum(spacing: 0.9em)

#show heading.where(level: 1): set text(size: 13pt)
#show heading.where(level: 2): set text(size: 11pt)
#show heading: set block(above: 1.6em, below: 0.9em, sticky: true)
#show heading: set text(hyphenate: false)
#show link: set text(size: 0.95em)

// Figures carry their number in the words of the caption, as in the Word file.
#set figure(numbering: none, supplement: none, placement: auto)
#show figure: set block(breakable: false, above: 1.6em, below: 1.6em)
#show figure.caption: it => block(width: 100%, align(left, text(size: 9.5pt, it.body)))

// Tables: a caption above, a line above and below the head, and one at the end.
#let table-caption(body) = block(
  width: 100%, sticky: true, above: 1.6em, below: 0.8em, text(size: 9.5pt, body),
)
#set table(
  inset: (x: 5pt, y: 4pt),
  stroke: (_, y) => if y == 0 { (top: 0.8pt, bottom: 0.5pt) },
)
#show table: set text(size: 9.5pt)
#show table: set par(justify: false, leading: 0.55em)
// A table stays on one page unless it is taller than a third of it.
#show table: it => layout(space => {
  let tall = measure(block(width: space.width, it)).height > 9cm
  block(stroke: (bottom: 0.8pt), breakable: tall, below: 1.6em, it)
})

#align(center)[
  #text(size: 17pt, weight: "bold")[#par(justify: false)[$title$]]
  #v(0.3em)
  $subtitle$
]
#v(1em)

$body$
