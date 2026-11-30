## Fix Note

The grid handling in the old implementations for the hexagonal and triangular grid had a subtle bug (the top row of every tetrahex/hexiamonds was forced to be in an odd row). The new implementation fixes this bug, so here are the correct entries compared to the previously reported ones (Table 2 of ["Extremal fences with polyforms"](https://arxiv.org/pdf/2607.22379)):

### Tetrahex Orders

| **Area** | **Corrected Count** | **Previously Reported Count** |
|:---:|:---:|:---:|
| 35 | 60 | 2 |
| 34 | 244 | 21 |
| 33 | 56 | 89 |
| 32 | 0 | 101 |
| 31 | 0 | 115 |

Note that there are only $\frac{7!}{2} = 360$ different tetrahex orders, so we now know the optimal area for all orders.

### Hexiamond Orders

| **Area** | **Corrected Count** | **Previously Reported Count** |
|:---:|:---:|:---:|
| 116 | 624 | 546 |
| 115 | 2520 | 2360 |
| 114 | 22,164 | -- |

### Pentominoes Orders

The pentominoes on the square grid where not affected by the bug. Additionally, we have reconfirmed all values and furthermore determined the orders for all remaining areas with the dynamic programming approach described in the new paper ["Optimal Polyomino Fences"](https://arxiv.org/abs/2611.16883).