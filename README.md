# Polyomino Fences

The $n$-omino fence problem (sometimes also called the $n$-omino farm problem) asks how many tiles can be surrounded by placing every n-omino exactly once in the grid. This repository contains the code and data for our papers on the problem.

## Extremal fences with polyforms

Our first paper on the problem is:

Alexis Langlois-Rémillard, Mia N. Müßig, Erika Roldan. **Maximale Zäune mit Polyformen**, Mitteilungen der Deutschen Mathematiker-Vereinigung, vol. 33, no. 3, 2025, pp. 187-199. https://doi.org/10.1515/dmvm-2025-0056

We also have an English version of the paper:

Alexis Langlois-Rémillard, Mia N. Müßig, Erika Roldan. **Extremal fences with polyforms**, 2026, https://arxiv.org/abs/2607.22379

The code and data for the paper is found in `First Paper/`. Note that `First Paper/Hexominoes` also contains follow-up work from Helmut Podhaisky and Mykhailo Lyader.

## Optimal Polyomino Fences

Our second paper on the problem is:

Alexis Langlois-Rémillard, Mia N. Müßig, Helmut Podhaisky, Erika Roldan, Günter Rote, Maximilian Brömme, Matthes Norden, Maximilian Prietzel, Daniel Yu and Mykhailo Lyader. **Optimal Polyomino Fences**, 2026, https://arxiv.org/abs/2611.16883

The code and data for the paper is found in `Second Paper/`.

## AI Experiments

In our own experiments with Claude Opus 5.6 on 21.12.2026, which were meant to just find better heuristic heptomino/octomino solutions, the model found two clever strengthenings of our pruning inequalities. Those allowed it to prove optimality of both fences (showing that the heptomino fence solution of our pruned DP is optimal). Remarkably, the new bounds stay incredibly sharp even for larger $n$-omino fences (since the large number of pieces means that they're quite evenly distributed), and so surprisingly the $n$-omino fence problem does not become significantly harder for larger $n$. Thus, one can determine the optimal fence area for all $n \leq 22$ in just a few hours on a standard laptop, with most of the time spent on generating the pieces.

We have carefully vetted Claude's proof of optimality ourselves, and `AI Experiments/` contains a cleaned-up version of the artifacts Claude produced:
- A [human-readable write-up](AI%20Experiments/paper/optimal-fences.pdf) of optimality for $n \leq 22$, including all the code used to find the [upper](AI%20Experiments/upper-bound/) and [lower bound](AI%20Experiments/lower-bound/).
- [Lean certificates](AI%20Experiments/lean/) for the optimality for $n \leq 17$ (using native_decide and a C compiler to avoid high memory usage for larger n)
- A [longer write-up with general bounds](AI%20Experiments/general-bounds/general-bounds.pdf) on any $n$-omino fence, which have not been reviewed in detail by us but most of which are verified in Lean.
- An [alternative proof of hexomino optimality](AI%20Experiments/human/hexomino/hexomino-fence.pdf), which avoids any computational search thanks to the new methods and so can be followed entirely by hand.
