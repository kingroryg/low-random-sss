import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Data.Fintype.Card

/-!
# Exact Dual Condition, Vandermonde Support Bound, and Hyperplane Construction

Formalizes:
* `DualAttack`: the exact algebraic attack condition of Lemma 2.3 (Nguyen, EUROCRYPT 2025).
* `dual_attack_smul`: projective invariance under non-zero scalar scaling.
* `vandermonde_support_bound`: Remark 2.4 (any attack vector has Hamming weight `≥ k`).
* `hyperplane_fixed_probe_secure`: Proposition 5.1 (zero-randomness affine-hyperplane
  construction supporting up to `p^{d-m}` parties for fixed `K`-probes).
-/

open scoped BigOperators Matrix
open Finset

namespace LrssShamir

/-- Exact dual-code attack criterion (Lemma 2.3 / Eq. (2)):
a tuple `c : Fin n → F` breaks perfect security of Shamir `(k, n)` at evaluation
places `α : Fin n → F` iff `∑ c_i ≠ 0` and `∑ c_i * α_i^j = 0` for `1 ≤ j ≤ k - 1`. -/
def DualAttack {F : Type*} [CommRing F] {n : ℕ}
    (α : Fin n → F) (k : ℕ) (c : Fin n → F) : Prop :=
  (∑ i, c i ≠ 0) ∧ ∀ j : ℕ, 1 ≤ j → j ≤ k - 1 → ∑ i, c i * (α i) ^ j = 0

/-- Scaling an attack vector by a non-zero field element preserves `DualAttack`. -/
lemma dual_attack_smul {F : Type*} [Field F] {n : ℕ}
    {α : Fin n → F} {k : ℕ} {c : Fin n → F} {lam : F}
    (hlam : lam ≠ 0) (hc : DualAttack α k c) :
    DualAttack α k (fun i => lam * c i) := by
  refine ⟨?_, ?_⟩
  · rw [← Finset.mul_sum]
    exact mul_ne_zero hlam hc.1
  · intro j hj1 hjk
    have h := hc.2 j hj1 hjk
    calc ∑ i, lam * c i * α i ^ j
        = ∑ i, lam * (c i * α i ^ j) := by congr 1; ext i; ring
      _ = lam * ∑ i, c i * α i ^ j := by rw [← Finset.mul_sum]
      _ = 0 := by rw [h, mul_zero]

/-- Support of a vector `c : Fin n → F`. -/
def supportFinset {F : Type*} [Zero F] [DecidableEq F] {n : ℕ} (c : Fin n → F) : Finset (Fin n) :=
  Finset.univ.filter (fun i => c i ≠ 0)

lemma sum_eq_sum_support {F : Type*} [AddCommMonoid F] [DecidableEq F] {n : ℕ}
    (c : Fin n → F) (g : Fin n → F) (h0 : ∀ i, c i = 0 → g i = 0) :
    ∑ i, g i = ∑ i ∈ supportFinset c, g i := by
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ hi
  simp only [supportFinset, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
  exact h0 i hi

/-- **Remark 2.4 (Vandermonde Support Bound):**
For pairwise distinct non-zero evaluation places `α : Fin n → F` over a field `F`,
no tuple `c` satisfying `DualAttack α k c` can have Hamming weight `≤ k - 1`. -/
theorem vandermonde_support_bound {F : Type*} [Field F] [DecidableEq F] {n k : ℕ}
    {α : Fin n → F} (hα_inj : Function.Injective α) (hα_ne : ∀ i, α i ≠ 0)
    {c : Fin n → F} (hc : DualAttack α k c) :
    k ≤ (supportFinset c).card := by
  by_contra hlt
  push_neg at hlt
  set W := supportFinset c with hW_def
  set w := W.card with hw_def
  have hw_le : w ≤ k - 1 := Nat.le_sub_one_of_lt hlt
  -- Equiv between Fin w and W
  let e : Fin w ≃ W := (Fintype.equivFinOfCardEq (by simp [Fintype.card_coe, hw_def])).symm
  -- Define vector v : Fin w → F by v r = c (e r) * α (e r)
  let v : Fin w → F := fun r => c (e r) * α (e r)
  let a : Fin w → F := fun r => α (e r)
  have ha_inj : Function.Injective a := fun r₁ r₂ h =>
    e.injective (Subtype.ext (hα_inj h))
  -- Build the transpose Vandermonde matrix M r s = (a s) ^ r.val
  let M : Matrix (Fin w) (Fin w) F := (Matrix.vandermonde a)ᵀ
  have hMv : M.mulVec v = 0 := by
    ext r
    simp only [M, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde_apply,
      Pi.zero_apply]
    have hr1 : 1 ≤ r.val + 1 := Nat.succ_le_succ (Nat.zero_le _)
    have hrk : r.val + 1 ≤ k - 1 := le_trans r.isLt hw_le
    have hsum := hc.2 (r.val + 1) hr1 hrk
    rw [sum_eq_sum_support c (fun i => c i * α i ^ (r.val + 1))
      (fun i hi => by simp [hi])] at hsum
    have hsum' : ∑ x : W, c x.1 * α x.1 ^ (r.val + 1) = 0 := by
      rw [Finset.sum_coe_sort W (fun i => c i * α i ^ (r.val + 1))]
      exact hsum
    rw [← Equiv.sum_comp e] at hsum'
    convert hsum' using 1
    apply Finset.sum_congr rfl
    intro s _
    simp only [a, v, pow_succ']
    ring
  have hdet : M.det ≠ 0 := by
    rw [Matrix.det_transpose, Matrix.det_vandermonde]
    rw [Finset.prod_ne_zero_iff]
    intro i _
    rw [Finset.prod_ne_zero_iff]
    intro j hj
    simp only [Finset.mem_Ioi] at hj
    exact sub_ne_zero.mpr (fun h => ne_of_gt hj (ha_inj h))
  have hv0 : v = 0 := Matrix.eq_zero_of_mulVec_eq_zero hdet hMv
  -- Therefore c i = 0 for all i ∈ W, contradicting ∑ c_i ≠ 0
  have hc0 : ∀ i, c i = 0 := by
    intro i
    by_cases hi : i ∈ W
    · have hvr := congr_fun hv0 (e.symm ⟨i, hi⟩)
      simp only [v, Equiv.apply_symm_apply, Pi.zero_apply] at hvr
      exact (mul_eq_zero.mp hvr).resolve_right (hα_ne i)
    · simp only [W, supportFinset, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
      exact hi
  exact hc.1 (by simp [hc0])

/-- **Proposition 5.1 (Affine-Hyperplane Fixed-Probe Construction):**
For any subfield/base field `K` with `Algebra K F`, non-zero `K`-linear functional
`L : F →ₗ[K] K`, fixed non-zero `bstar : F`, and evaluation places `α_i` lying in the
affine hyperplane `L (α_i) = 1`, no fixed-subfield probe tuple `c_i = lam_i • bstar`
satisfies `DualAttack α k c` for any `k ≥ 2`. -/
theorem hyperplane_fixed_probe_secure {K F : Type*} [Field K] [Field F] [Algebra K F]
    {n k : ℕ} (hk : 2 ≤ k)
    (L : F →ₗ[K] K) {α : Fin n → F} (hH : ∀ i, L (α i) = 1)
    {bstar : F} (hb : bstar ≠ 0) (lam : Fin n → K) :
    ¬ DualAttack α k (fun i => algebraMap K F (lam i) * bstar) := by
  intro ⟨hC0, hEq⟩
  have h1 : ∑ i, (algebraMap K F (lam i) * bstar) * α i ^ 1 = 0 :=
    hEq 1 (le_refl 1) (Nat.le_sub_one_of_lt hk)
  have h1' : (∑ i, algebraMap K F (lam i) * α i) * bstar = 0 := by
    rw [Finset.sum_mul]
    convert h1 using 1
    apply Finset.sum_congr rfl
    intro i _
    simp only [pow_one]
    ring
  have hsum_zero : ∑ i, lam i • α i = 0 := by
    have hmul := (mul_eq_zero.mp h1').resolve_right hb
    simpa [Algebra.smul_def] using hmul
  have hL := congr_arg L hsum_zero
  rw [map_zero, map_sum] at hL
  simp only [map_smul, hH, smul_eq_mul, mul_one] at hL
  have hC0_zero : ∑ i, algebraMap K F (lam i) * bstar = 0 := by
    rw [← Finset.sum_mul, ← map_sum, hL, map_zero, zero_mul]
  exact hC0 hC0_zero

end LrssShamir
