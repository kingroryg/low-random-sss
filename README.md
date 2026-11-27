# Low-Randomness Constructions for Physical-Probing-Resilient Shamir Secret Sharing

Machine-checked **Lean 4 / Mathlib 4.20.0** formalization and reproducible Python verification script accompanying the paper *"Low-Randomness Constructions for Physical-Probing-Resilient Shamir Secret Sharing"*.

## Contents

### Lean 4 Formalization (`LrssShamir`)
All modules build with zero `sorry`s and depend only on Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`):

| File | Paper Results Verified | Key Declarations |
| :--- | :--- | :--- |
| `LrssShamir/DualCondition.lean` | Remark 2.4, Prop. 5.1 | `DualAttack`, `dual_attack_smul`, `vandermonde_support_bound`, `hyperplane_fixed_probe_secure` |
| `LrssShamir/AdditiveShift.lean` | Thm. 3.1 (Part 1), Prop. 3.2, Lemma 3.3, Thm. 3.4 | `shift_unique_root`, `shift_bad_card_le`, `moment_rank_characterization`, `collusion_dichotomy_necessity`, `collusion_dichotomy_sufficiency`, `vanishingPoly_shift_invariant`, `collusion_shift_unique_root`, `collusion_binomial_bound`, `collusion_bad_card_le` |
| `LrssShamir/TwoSeedPole.lean` | Core algebraic steps of Thm. 4.1 (all characteristics $p \ge 2$) | `pole_x1_elim`, `pole_univariate_reduction`, `Pc_eval_zero_of_attack`, `Pc_ne_zero_of_nonconst`, `Pc_natDegree_le`, `Pc_roots_card_le`, `Pc_char2_sq_root_bound`, `case2_const_support_x1`, `case2_subset_count_le` |
| `LrssShamir/ZeroRandomness.lean` | Thm. 5.2 (Parts 1–2), Thm. 6.1 | `bch_primitive_power_secure`, `bch_primitive_power_sharp`, `bchGenPoly_eval_one_ne_zero`, `tower_multiplication_code_secure` |

> **Scope note:** Starting from the algebraic attack predicate `DualAttack`, Lean checks the declarations above. The leakage-distribution interpretation (Lemma 2.3), fixed- and multi-pattern counting extensions, hyperplane cardinality $p^{d-m}$, final setup probabilities (Theorem 4.1 and Table 2), and the BCH cyclotomic-coset degree formula (Theorem 5.2, Part 3) are proved in the manuscript.

### Reproducible Python Audit (`verify_paper.py`)
Uses only the Python 3 standard library (`seed=42`) to verify:
* All 10 rows of Table 2 (published Venkitesh, recounted Venkitesh, single-seed shift, and two-seed pole under both conditioned and unconditional sampling at $\delta \in \{2^{-64}, 2^{-40}, 2^{-10}\}$), plus the $M = 187$ fixed multi-block check over $\mathbb{F}_{2^{128}}$.
* Exhaustive distance verification over all $69{,}905$ projective nonzero codewords for the MDS multiplication code over $\mathbb{F}_{16}[T]/(T^5 - 2)$ ($d_{\min} = 6$, $d_\cup = 3$), plus the sparse $x_1 = \theta$ threshold check ($5/125$ insecure at $k = 2$; $0/125$ at $k = 3$).
* Exact BCH phase transition over $\mathbb{F}_{2^8}$, affine-hyperplane check over $\mathbb{F}_{2^6}$, small-field tightness histograms (algebraic roots and valid setup pairs), collusion shift audit over $\mathbb{F}_{2^5}$, and the Möbius orbit slice equivalence across all 245 admissible orbit starts in $\mathbb{F}_{2^8}$.

### Reference Scheme Implementation (`schemes.py`)
Standalone Python 3 reference implementation of Algorithms 1–4 from Appendix A (single-seed additive shift, two-seed rational pole, zero-randomness affine hyperplane / BCH primitive prefix / tower MDS over $\mathbb{F}_{16}[T]/(T^5 - 2)$, and unmodified standard Shamir `share` / `reconstruct`) with self-tests over $\mathbb{F}_{2^{128}}$, $\mathbb{F}_{2^{256}}$, and $\mathbb{F}_{2^8}$.

## Reproduction

### Build the Lean 4 library
Requires [elan](https://github.com/leanprover/elan) (which installs Lean `v4.20.0` automatically from `lean-toolchain`):

```bash
lake exe cache get   # fetches precompiled Mathlib v4.20.0 .olean files
lake build
```

### Run the Python audit and reference self-tests
```bash
python3 verify_paper.py
python3 schemes.py
```
