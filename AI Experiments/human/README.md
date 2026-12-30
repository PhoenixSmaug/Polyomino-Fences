# Two proofs by hand
Two documents that can be read separately. Each one proves the optimal area for one n with pencil and paper. The programs only check them again.

| folder | document | result |
|---|---|---|
| `pentomino/` | *The optimal pentomino fence: a proof by hand* (`pentomino-fence.pdf`, 11 pages) | 128 is optimal for n = 5 |
| `hexomino/` | *The optimal hexomino fence: a proof by hand* (`hexomino-fence.pdf`, 13 pages) | 1597 is optimal for n = 6 |

Both quote one result without proof: the model lemma (Lemma 4 in `../paper/optimal-fences.pdf`). The same method does not work directly for n = 7: in floating-point arithmetic, the linear program behind it gives 19742.25 there, which is more than 19734.

## Checks (exact arithmetic; they stop with an error at any mismatch)
    python3 human/pentomino/verify.py              # every table and number of the text    10 seconds
    python3 human/hexomino/verify.py               # the same; needs numpy                 10 seconds
    python3 human/hexomino/independent_check.py    # second program, written separately     1 second

`verify.py` tests the general geometric lemmas (sorting by direction, area of a corner) on random examples; they are proved in the text. The model lemma is not tested here.

## Files
| file | content |
|---|---|
| `*-fence.tex`, `tab-*.tex`, `fig/` | LaTeX source; build with `pdflatex` (twice) inside the folder |
| `gen_fig.py`, `gen_tab.py` | write the figures and tables again |
| `opts.py` | all options of a piece from its boundary. Run as a program, it compares the options of the pentominoes with the list in `../lean/Fences/K5U.lean` |
| `words.py`, `classes.py` | options as paths through the piece, as in the text |
| `hexomino/6omino-1597.csv` | the fence in Figure 1 |
