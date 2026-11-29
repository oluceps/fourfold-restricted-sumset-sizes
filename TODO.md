# Four-fold extension study

- [x] Recover the source parent of each of the 302 saved four-fold witnesses.
- [x] Rank all 303 candidate parents by longest consecutive run for unrestricted insertions and insertions above the maximum.
- [x] Test a periodic continuation of the unrestricted winner and prove a formula for the family obtained by lengthening the right-extension winner.
- [x] Derive the interval $[4k-15,26k-141]$ for every $k\ge11$ using an interval and four additional points. Document its proof and reproduce the finite checks.
- [x] Prove the exact structured interval $[4k-15,32k-192]$ for all $k\ge11$ and formalize both directions in Lean, allowing the block to start at any integer.
- [x] Verify the explicit witnesses for all 132 structured targets at $k=11$ and formalize the exact extension interval for the lengthened parent.
- [x] Compile the project from a clean build directory, replay each proof module, inspect the main theorems’ axiom dependencies, and independently enumerate sample upper-band witnesses.
- [x] Check the structured statement against related literature and document the overlap with the interval-plus-one-point results and the Knowledge Sense preprint.

## Open direction

- [ ] Extend uniform four-fold coverage above $32k-192$ for unrestricted integer sets. The longest consecutive block in any witness above this bound has length at most $k-5$.
