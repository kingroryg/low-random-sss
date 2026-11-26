import LrssShamir.DualCondition
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.LinearAlgebra.Basis.Defs

/-!
# Zero-Randomness Regimes: BCH Primitive-Power Threshold & Tower Multiplication Codes

Formalizes Sections 5 and 6 of the paper:
* `bch_primitive_power_secure`: Theorem 5.1(1) — for fixed subfield probes
  `V_i = K • b*` and primitive powers `α_i = ω^{i-1}`, perfect security holds whenever
  `n ≤ deg_K(g_K)`.
* `bch_primitive_power_sharp`: Theorem 5.1(2) — when `n = deg_K(g_K) + 1` and
  `g_K(1) ≠ 0`, taking `λ_i = coeff_i(g_K)` yields an explicit `DualAttack`.
* `bchGenPoly_eval_one_ne_zero`: proves `g_K(1) ≠ 0` whenever `ω^j ≠ 1` for all
  `1 ≤ j ≤ k - 1` (e.g., primitive `ω` with `k - 1 < orderOf ω`).
* `tower_multiplication_code_secure`: Theorem 6.1 — deterministic security over a
  subfield tower `K ⊆ L` reduces to `n < d_cup(C(x₁))`.
-/

open scoped BigOperators
open Finset Polynomial

namespace LrssShamir

/-! ### Theorem 5.1: Exact BCH Threshold for Primitive-Power Domains -/

/-- The BCH generator polynomial `g_K(X) = lcm_{1 ≤ j ≤ k - 1} minpoly K (ω^j)` over `K`. -/
noncomputable def bchGenPoly (K : Type*) {F : Type*} [Field K] [DecidableEq K] [Field F] [Algebra K F]
    (ω : F) (k : ℕ) : Polynomial K :=
  (Finset.Icc 1 (k - 1)).lcm (fun j => minpoly K (ω ^ j))

/-- Every `minpoly K (ω^j)` (`1 ≤ j ≤ k - 1`) divides `bchGenPoly K ω k`. -/
lemma minpoly_dvd_bchGenPoly (K : Type*) {F : Type*} [Field K] [DecidableEq K] [Field F] [Algebra K F]
    (ω : F) (k j : ℕ) (hj1 : 1 ≤ j) (hjk : j ≤ k - 1) :
    minpoly K (ω ^ j) ∣ bchGenPoly K ω k :=
  Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hj1, hjk⟩)

/-- **Theorem 5.1(1) (BCH Security up to `deg_K(g_K)`):**
For fixed subfield probes `V_i = K • b*` (`b* ≠ 0`) and primitive-power evaluation
places `α_i = ω^{i-1}` (0-indexed: `ω^i`), if `n ≤ (bchGenPoly K ω k).natDegree`,
then no tuple `c_i = λ_i • b*` satisfies `DualAttack`. -/
theorem bch_primitive_power_secure {K F : Type*} [Field K] [DecidableEq K] [Field F] [Algebra K F]
    {n k : ℕ} {ω bstar : F} (hb : bstar ≠ 0)
    (hn : n ≤ (bchGenPoly K ω k).natDegree)
    (lam : Fin n → K) :
    ¬ DualAttack (fun i : Fin n => ω ^ (i : ℕ)) k
        (fun i => algebraMap K F (lam i) * bstar) := by
  intro ⟨hC0, hEq⟩
  by_cases hn0 : n = 0
  · subst hn0
    exact hC0 (by simp)
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
  -- Build Λ(X) = ∑_{i : Fin n} lam i * X^i ∈ K[X]
  let Λ : Polynomial K := ∑ i : Fin n, Polynomial.C (lam i) * Polynomial.X ^ (i : ℕ)
  -- Λ ≠ 0 because Λ(1) * bstar = ∑ (lam i) * bstar ≠ 0
  have hΛ_ne : Λ ≠ 0 := by
    intro h0
    have hev1 : Λ.eval 1 = 0 := by rw [h0, Polynomial.eval_zero]
    simp only [Λ, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one] at hev1
    have hsum0 : ∑ i : Fin n, algebraMap K F (lam i) * bstar = 0 := by
      rw [← Finset.sum_mul, ← map_sum, hev1, map_zero, zero_mul]
    exact hC0 hsum0
  -- Each minpoly K (ω^j) divides Λ
  have hdvd : bchGenPoly K ω k ∣ Λ := by
    refine Finset.lcm_dvd ?_
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hjk : j ≤ k - 1 := (Finset.mem_Icc.mp hj).2
    refine minpoly.dvd K (ω ^ j) ?_
    have h0 := hEq j hj1 hjk
    have hmul : (Polynomial.aeval (ω ^ j) Λ) * bstar = 0 := by
      simp only [Λ, map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
      rw [Finset.sum_mul]
      convert h0 using 1
      apply Finset.sum_congr rfl
      intro i _
      dsimp only
      rw [← pow_mul, mul_comm j (i : ℕ), pow_mul]
      ring
    exact (mul_eq_zero.mp hmul).resolve_right hb
  -- Hence deg(g_K) ≤ deg(Λ) ≤ n - 1 < n, contradicting n ≤ deg(g_K)
  have hdeg_le : (bchGenPoly K ω k).natDegree ≤ Λ.natDegree :=
    Polynomial.natDegree_le_of_dvd hdvd hΛ_ne
  have hΛ_deg_le : Λ.natDegree ≤ n - 1 := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr ?_
    intro d hd
    simp only [Λ, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow]
    apply Finset.sum_eq_zero
    intro i _
    have hne : d ≠ (i : ℕ) := by omega
    simp [hne]
  omega

/-- **Theorem 5.1(2) (Exact BCH Failure at `n = deg_K(g_K) + 1`):**
When `g_K(1) ≠ 0` and `n = deg_K(g_K) + 1`, taking `λ_i = g_K.coeff i` gives an
explicit `DualAttack` against primitive-power evaluation places `α_i = ω^i`. -/
theorem bch_primitive_power_sharp {K F : Type*} [Field K] [DecidableEq K] [Field F] [Algebra K F]
    {k : ℕ} {ω bstar : F} (hb : bstar ≠ 0)
    (hg1 : (bchGenPoly K ω k).eval 1 ≠ 0) :
    let g := bchGenPoly K ω k
    let n := g.natDegree + 1
    DualAttack (fun i : Fin n => ω ^ (i : ℕ)) k
      (fun i => algebraMap K F (g.coeff (i : ℕ)) * bstar) := by
  intro g n
  have hsum_coeff : ∀ x : F,
      ∑ i : Fin n, algebraMap K F (g.coeff (i : ℕ)) * x ^ (i : ℕ) = Polynomial.aeval x g := by
    intro x
    conv_rhs => rw [Polynomial.as_sum_range_C_mul_X_pow g]
    simp only [map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
    rw [← Fin.sum_univ_eq_sum_range (fun r => algebraMap K F (g.coeff r) * x ^ r) n]
  refine ⟨?_, ?_⟩
  · have h1 : ∑ i : Fin n, algebraMap K F (g.coeff (i : ℕ)) * bstar =
        algebraMap K F (g.eval 1) * bstar := by
      rw [← Finset.sum_mul]
      congr 1
      have hsc := hsum_coeff 1
      simp only [one_pow, mul_one] at hsc
      rw [hsc, show (1 : F) = algebraMap K F 1 from (map_one _).symm,
          Polynomial.aeval_algebraMap_apply]
      congr 1
    rw [h1]
    exact mul_ne_zero ((map_ne_zero_iff (algebraMap K F) (RingHom.injective _)).mpr hg1) hb
  · intro j hj1 hjk
    have hdvd : minpoly K (ω ^ j) ∣ g := minpoly_dvd_bchGenPoly K ω k j hj1 hjk
    rcases hdvd with ⟨q, hq⟩
    have haeval : Polynomial.aeval (ω ^ j) g = 0 := by
      rw [hq, map_mul, minpoly.aeval K (ω ^ j), zero_mul]
    calc ∑ i : Fin n, (algebraMap K F (g.coeff (i : ℕ)) * bstar) * (ω ^ (i : ℕ)) ^ j
        = (∑ i : Fin n, algebraMap K F (g.coeff (i : ℕ)) * (ω ^ j) ^ (i : ℕ)) * bstar := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro i _
          rw [← pow_mul, mul_comm (i : ℕ) j, pow_mul]
          ring
      _ = Polynomial.aeval (ω ^ j) g * bstar := by rw [hsum_coeff (ω ^ j)]
      _ = 0 := by rw [haeval, zero_mul]

/-- Auxiliary lemma proving `g_K(1) ≠ 0` whenever `ω^j ≠ 1` for all `1 ≤ j ≤ k - 1`
(which holds immediately for primitive `ω` when `k - 1 < orderOf ω`). -/
theorem bchGenPoly_eval_one_ne_zero {K F : Type*} [Field K] [DecidableEq K] [Field F] [Algebra K F]
    {k : ℕ} {ω : F}
    (hint : ∀ j ∈ Finset.Icc 1 (k - 1), IsIntegral K (ω ^ j))
    (hne1 : ∀ j ∈ Finset.Icc 1 (k - 1), ω ^ j ≠ 1) :
    (bchGenPoly K ω k).eval 1 ≠ 0 := by
  intro hev
  have hdvd_X1 : (Polynomial.X - Polynomial.C (1 : K)) ∣ bchGenPoly K ω k :=
    Polynomial.dvd_iff_isRoot.mpr hev
  have hprime : Prime (Polynomial.X - Polynomial.C (1 : K)) :=
    (Polynomial.irreducible_X_sub_C (1 : K)).prime
  have hex : ∃ j ∈ Finset.Icc 1 (k - 1),
      (Polynomial.X - Polynomial.C (1 : K)) ∣ minpoly K (ω ^ j) := by
    have hfin : ∀ s : Finset ℕ,
        (Polynomial.X - Polynomial.C (1 : K)) ∣ s.lcm (fun j => minpoly K (ω ^ j)) →
        ∃ j ∈ s, (Polynomial.X - Polynomial.C (1 : K)) ∣ minpoly K (ω ^ j) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro h
        simp only [Finset.lcm_empty] at h
        exact absurd (isUnit_of_dvd_one h) hprime.not_unit
      | @insert a t ha ih =>
        intro h
        rw [Finset.lcm_insert] at h
        have hmul : (Polynomial.X - Polynomial.C (1 : K)) ∣
            minpoly K (ω ^ a) * t.lcm (fun j => minpoly K (ω ^ j)) :=
          dvd_trans h (lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
        rcases hprime.dvd_or_dvd hmul with h1 | h2
        · exact ⟨a, Finset.mem_insert_self a t, h1⟩
        · rcases ih h2 with ⟨j, hj, hdj⟩
          exact ⟨j, Finset.mem_insert_of_mem hj, hdj⟩
    exact hfin (Finset.Icc 1 (k - 1)) hdvd_X1
  rcases hex with ⟨j, hj, hdvd_j⟩
  have hirr : Irreducible (minpoly K (ω ^ j)) := minpoly.irreducible (hint j hj)
  rcases hdvd_j with ⟨q, hq⟩
  have hq_unit : IsUnit q := (hirr.isUnit_or_isUnit hq).resolve_left hprime.not_unit
  have hroot : Polynomial.aeval (ω ^ j) (Polynomial.X - Polynomial.C (1 : K)) = 0 := by
    have hae : Polynomial.aeval (ω ^ j) (minpoly K (ω ^ j)) = 0 := minpoly.aeval K (ω ^ j)
    rw [hq, map_mul] at hae
    have hq_ne : Polynomial.aeval (ω ^ j) q ≠ 0 := by
      rcases hq_unit with ⟨u, rfl⟩
      have : Polynomial.aeval (ω ^ j) (u : Polynomial K) *
             Polynomial.aeval (ω ^ j) ((u⁻¹ : (Polynomial K)ˣ) : Polynomial K) = 1 := by
        rw [← map_mul, Units.mul_inv, map_one]
      exact left_ne_zero_of_mul_eq_one this
    exact (mul_eq_zero.mp hae).resolve_right hq_ne
  simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, map_one, sub_eq_zero] at hroot
  exact hne1 j hj hroot

/-! ### Theorem 6.1: Tower-Field Reduction to Multiplication Codes -/

/-- Support of `u ∈ L` with respect to a `K`-basis `vstar : Basis (Fin m) K L`. -/
noncomputable def suppK {K L : Type*} [Field K] [Field L] [Algebra K L] [DecidableEq K] {m : ℕ}
    (vstar : Basis (Fin m) K L) (u : L) : Finset (Fin m) :=
  Finset.univ.filter (fun b => vstar.repr u b ≠ 0)

/-- **Theorem 6.1 (Tower-Field Reduction to Multiplication Codes):**
In a tower `K ⊆ L` with `K`-basis `vstar : Basis (Fin m) K L`, fix `γ : Fin n → K`
and `x₁ : L`, and set `α_i = γ_i + x₁`. If every non-zero `u ∈ L` has union-support
weight `|supp_K(u) ∪ supp_K(x₁ * u)| > n`, then for every threshold `k ≥ 2`, every
block choice `b : Fin n → Fin m`, and every `μ : Fin n → K`, the tuple
`c_i = μ_i • vstar (b_i)` cannot satisfy `DualAttack α k c`. -/
theorem tower_multiplication_code_secure {K L : Type*} [Field K] [Field L] [Algebra K L]
    [DecidableEq K] {m n k : ℕ} (hk : 2 ≤ k)
    (vstar : Basis (Fin m) K L)
    (γ : Fin n → K) (x₁ : L)
    (hdcup : ∀ u : L, u ≠ 0 → n < (suppK vstar u ∪ suppK vstar (x₁ * u)).card)
    (b : Fin n → Fin m) (μ : Fin n → K) :
    ¬ DualAttack (fun i => algebraMap K L (γ i) + x₁) k
        (fun i => algebraMap K L (μ i) * vstar (b i)) := by
  intro ⟨hC0, hEq⟩
  set C0 : L := ∑ i : Fin n, algebraMap K L (μ i) * vstar (b i)
  set C1 : L := ∑ i : Fin n, algebraMap K L (γ i) * (algebraMap K L (μ i) * vstar (b i))
  set T : Finset (Fin m) := Finset.univ.image b
  have h1 := hEq 1 (le_refl 1) (Nat.le_sub_one_of_lt hk)
  simp only [pow_one] at h1
  have hx1C0 : x₁ * C0 = -C1 := by
    have hexp : ∑ i : Fin n, (algebraMap K L (μ i) * vstar (b i)) * (algebraMap K L (γ i) + x₁) =
        C1 + x₁ * C0 := by
      calc ∑ i : Fin n, (algebraMap K L (μ i) * vstar (b i)) * (algebraMap K L (γ i) + x₁)
          = ∑ i : Fin n, (algebraMap K L (γ i) * (algebraMap K L (μ i) * vstar (b i)) +
                          x₁ * (algebraMap K L (μ i) * vstar (b i))) := by
            congr 1; ext i; ring
        _ = C1 + ∑ i : Fin n, x₁ * (algebraMap K L (μ i) * vstar (b i)) := Finset.sum_add_distrib
        _ = C1 + x₁ * C0 := by rw [← Finset.mul_sum]
    rw [hexp] at h1
    exact eq_neg_of_add_eq_zero_right h1
  have hsupp_in_T : ∀ (w : Fin n → K),
      suppK vstar (∑ i : Fin n, algebraMap K L (w i) * vstar (b i)) ⊆ T := by
    intro w r hr
    have hne : vstar.repr (∑ i : Fin n, algebraMap K L (w i) * vstar (b i)) r ≠ 0 :=
      (Finset.mem_filter.mp hr).2
    have hsmul : ∑ i : Fin n, algebraMap K L (w i) * vstar (b i) =
        ∑ i : Fin n, w i • vstar (b i) := by
      congr 1; ext i; rw [Algebra.smul_def]
    rw [hsmul, map_sum, Finsupp.finset_sum_apply] at hne
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    rw [map_smul, Finsupp.smul_apply, Basis.repr_self, Finsupp.single_apply] at hi
    by_cases hbi : b i = r
    · exact hbi ▸ Finset.mem_image_of_mem b (Finset.mem_univ i)
    · simp [hbi] at hi
  have hC0_sub : suppK vstar C0 ⊆ T := hsupp_in_T μ
  have hC1_sub : suppK vstar (x₁ * C0) ⊆ T := by
    have hneg : suppK vstar (-C1) ⊆ suppK vstar C1 := by
      intro r hr
      simp only [suppK, Finset.mem_filter, Finset.mem_univ, true_and, map_neg,
        Finsupp.neg_apply, neg_ne_zero] at hr ⊢
      exact hr
    have hC1_eq : C1 = ∑ i : Fin n, algebraMap K L (γ i * μ i) * vstar (b i) := by
      apply Finset.sum_congr rfl
      intro i _; rw [map_mul, mul_assoc]
    rw [hx1C0]
    exact subset_trans hneg (hC1_eq ▸ hsupp_in_T (fun i => γ i * μ i))
  have hunion_sub : suppK vstar C0 ∪ suppK vstar (x₁ * C0) ⊆ T :=
    Finset.union_subset hC0_sub hC1_sub
  have hcard_T : T.card ≤ n := by
    calc T.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
      _ = n := by simp
  have hlt := hdcup C0 hC0
  have hle := le_trans (Finset.card_le_card hunion_sub) hcard_T
  omega

end LrssShamir
