# Four-fold extension study

- [x] Recover the source parent of each of the 302 saved four-fold witnesses.
- [x] Rank all 303 candidate parents by longest consecutive run for unrestricted insertions and insertions above the maximum.
- [x] Test a periodic continuation of the unrestricted winner and prove a formula for the family obtained by lengthening the right-extension winner.
- [x] Derive the interval $[4k-15,26k-141]$ for every $k\ge11$ using an interval and four additional points. Document its proof and reproduce the finite checks.
- [x] Prove the exact structured interval $[4k-15,32k-192]$ for all $k\ge11$ and formalize both directions in Lean, allowing the block to start at any integer.
- [x] Verify the explicit witnesses for all 132 structured targets at $k=11$ and formalize the exact extension interval for the lengthened parent.
- [x] Compile the project from a clean build directory, replay each proof module, inspect the main theorems’ axiom dependencies, and independently enumerate sample upper-band witnesses.
- [x] Check the structured statement against related literature and document the overlap with the interval-plus-one-point results and the Knowledge Sense preprint.

- [x] Formalize the exact spectrum for a growing number $r$ of outside points when $m\ge\binom r2+3$. Deduce the optimal consecutive-run length between adjacent caps and a dense-block initial band of order $k^{5/2}$.
- [x] Give a paper proof for $m\ge3r+6$ using groups of four outside points. Check representative collisions by direct enumeration and compare the structured conclusion with the existing quartic range for unrestricted witnesses.

- [x] Determine the exact spectrum for every positive prescribed block length. Use the finite starting cases through 17 outliers, finite pure fourth-order deficits, and an elementary construction for unbounded tag budgets.
- [x] Verify the conditional spectrum transfer and the separated-union identities in Lean. Replay the finite certificates with exact integer computation.

## Formalization remaining

- [ ] Formalize the finite certificate checks, the long-block starting arguments, and the large-budget deficit construction to discharge the two hypotheses of `block_spectrum_total` in Lean.
