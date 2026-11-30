# Sizes of four-fold restricted sumsets of integers

For a finite set $A \subset \mathbb{Z}$, let $S_j(A)$ be the set of sums of $j$ distinct elements of $A$. This repository contains a paper and a Lean 4 formalization of the following two results.

**Theorem 1.** For every $k \ge 4$,

$$
\lbrace \lvert S_4(A) \rvert : A \subset \mathbb{Z} \text{ with } \lvert A \rvert = k \rbrace = \left[ 4k-15, \binom{k}{4} \right] \cap \mathbb{Z}.
$$

**Theorem 2.** Let $m \ge 1$, $r \ge 0$ and $k = m + r \ge 4$. The sizes $\lvert S_4(A) \rvert$ of the $k$-element sets $A \subset \mathbb{Z}$ containing $\lbrace 0, 1, \dots, m-1 \rbrace$ are exactly the integers in $[4k-15, U_r(m)]$, where

$$
U_r(m) = \sum_{j=0}^{\min(4,m)} \binom{r}{4-j} \bigl( j(m-j) + 1 \bigr).
$$

Theorem 1 follows from the case $m = 3$ of Theorem 2, where $U_{k-3}(3) = \binom{k}{4}$, together with the bounds $4k-15 \le \lvert S_4(A) \rvert \le \binom{k}{4}$, which hold for every $k$-element set $A \subset \mathbb{Z}$. It answers the existence question in [Nathanson's Problem 5](https://arxiv.org/abs/2411.02365) for sums of four distinct elements at every set size. The proofs, the background and the references are in the paper:

- [paper/main.pdf](paper/main.pdf), with Typst source [paper/main.typ](paper/main.typ)

## Lean formalization

The main declarations are in [Fourfold/ExactSpectrum.lean](Fourfold/ExactSpectrum.lean).

| Declaration | Statement |
| --- | --- |
| `Fourfold.fourfold_spectrum_exact` | Theorem 1 |
| `Fourfold.block_spectrum_exact` | Theorem 2 |
| `Fourfold.consecutive_spectrum_exact` | Theorem 2 for the block $\lbrace a, \dots, a+m-1 \rbrace$ with any $a \in \mathbb{Z}$ |
| `Fourfold.fourfold_spectrum_exact_with_three` | Theorem 1 with $\lbrace 0, 1, 2 \rbrace \subseteq A$ prescribed |

They depend only on the axioms `propext`, `Classical.choice` and `Quot.sound`. The finite certificates, namely 856 short-block layers and 483 pure deficit profiles, are checked by `decide +kernel`. [Challenge.lean](Challenge.lean) and [comparator.json](comparator.json) state `Fourfold.consecutive_spectrum_exact`, `Fourfold.fourfold_spectrum_exact_with_three` and `Fourfold.fourfold_spectrum_exact` for the Palomar comparator, and [formalization.yaml](formalization.yaml) records the metadata.

## Reproduction

Lean and Mathlib are pinned to `v4.36.0`. Building the certificate modules one at a time limits peak memory.

```bash
mapfile -t imports < <(rg --no-filename -o 'Mathlib\.[A-Za-z0-9_.]+' Fourfold -g '*.lean' | sort -u)
lake exe cache get "${imports[@]}"
for part in Fourfold/Certificates/SmallBlockPart*.lean; do
  lake build "$part" || exit 1
done
for r in {1..17}; do
  lake build "Fourfold.Certificates.SmallBlockRows$r" || exit 1
done
lake build

# Replay every module in the kernel checker
while IFS= read -r source; do
  module=${source%.lean}
  lake env leanchecker -v "${module//\//.}" || exit 1
done < <(rg --files Fourfold -g '*.lean' | sort)
printf 'import Fourfold\n#print axioms Fourfold.fourfold_spectrum_exact\n' | lake env lean --stdin

# Palomar comparator (needs Bubblewrap)
lake env lake comparator

# Independent Python checks (standard library only)
python3 check_deficits.py
python3 check_short_blocks.py
python3 check_short_blocks.py --extended
python3 check_outliers.py
python3 analyze.py

# Paper
typst compile paper/main.typ
```

`python3 Fourfold/Certificates/SmallBlockGenerate.py --write {1..17}` regenerates the short-block certificate modules. The workflow [.github/workflows/palomar-preflight.yml](.github/workflows/palomar-preflight.yml) runs Palomar's complete mechanical verification on a GitHub-hosted runner. Start it from the Actions tab.

## Repository layout

- [Fourfold/](Fourfold) contains the Lean development, and [Fourfold/Certificates/](Fourfold/Certificates) the generated certificate modules.
- [data/](data) contains the certificate data and the tables of the experiments for $k = 11$.
- `check_*.py` and `analyze.py` are the Python checks.
- [thresholds.md](thresholds.md), [outliers.md](outliers.md), [spectrum.md](spectrum.md) and [families.md](families.md) are working notes from the development. The paper supersedes them.

## Provenance and license

[data/source_witnesses.txt](data/source_witnesses.txt) is copied unchanged from Git blob `1d4c5393ae05fc1716190ee3b8e7ca0fa0fe5a07` of [restricted-triple-sumset-spectrum-over-z](https://github.com/oluceps/restricted-triple-sumset-spectrum-over-z), under the license in [data/LICENSE](data/LICENSE). The Lean definitions and parts of the elementary interval and lower-bound proofs build on that project. AI tools assisted with the research, the formalization, the verification and the writing, as described in the paper.

The project is licensed under [Apache-2.0](LICENSE).
