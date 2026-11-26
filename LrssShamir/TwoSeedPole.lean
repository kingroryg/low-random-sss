import LrssShamir.AdditiveShift
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.CharP.Basic
import Mathlib.Data.Finset.SymmDiff

/-!
# Two-Seed Rational-Pole Construction (Section 4)

Formalizes every algebraic step of Theorem 4.1 across all characteristics `p ≥ 2`:
* `pole_x1_elim`: linear elimination of `x₁` from `F₁(x₁, x₂) = 0`.
* `pole_univariate_reduction`: characteristic-agnostic reduction of `F₁ = F₂ = 0`
  to the univariate identity `G_c(x₂) = 0`.
* `Pc`: cleared-denominator polynomial of nominal degree `2w - 2`.
* `Pc_eval_zero_of_attack`: roots of `F₁ = F₂ = 0` are roots of `Pc`.
* `Pc_ne_zero_of_nonconst`: Case 1 non-vanishing via pole evaluation `Pc(γ_ℓ) ≠ 0`.
* `Pc_natDegree_le`: Case 1 top-two coefficient cancellation (`deg Pc ≤ 2w - 4 ≤ 2n - 4`).
* `Pc_roots_card_le`: at most `2n - 4` distinct roots in every characteristic.
* `Pc_char2_sq_root_bound`: Characteristic-2 Frobenius square-root halving (`Pc = Qc^2`
  with `deg Qc ≤ w - 2 ≤ n - 2`, giving at most `n - 2` distinct roots).
* `case2_const_support_x1` & `case2_subset_count_le`: Case 2 constant-support
  cancellation of `C₀` and the `W ↦ W △ {0}` involution bound `≤ 2^{n-1}`.
-/

open scoped BigOperators
open Finset Polynomial

namespace LrssShamir

/-! ### Univariate Elimination (Characteristic-Agnostic) -/

/-- The two-seed rational-pole map `α_i(x₁, x₂) = x₁ + (x₂ - γ_i)⁻¹`. -/
def twoSeedAlpha {F : Type*} [Field F] {n : ℕ}
    (γ : Fin n → F) (x₁ x₂ : F) (i : Fin n) : F :=
  x₁ + (x₂ - γ i)⁻¹

/-- Linear elimination of `x₁` from `F₁(x₁, x₂) = 0`. -/
theorem pole_x1_elim {F : Type*} [Field F] {n : ℕ}
    (γ c : Fin n → F) (x₁ x₂ : F) (hC0 : ∑ i, c i ≠ 0) :
    (∑ i, c i * (x₁ + (x₂ - γ i)⁻¹) = 0) ↔
      x₁ = -(∑ i, c i * (x₂ - γ i)⁻¹) / (∑ i, c i) := by
  have h := shift_unique_root (fun i => (x₂ - γ i)⁻¹) c x₁ hC0
  have hcomm : (∑ i, c i * (x₁ + (x₂ - γ i)⁻¹)) = ∑ i, c i * ((x₂ - γ i)⁻¹ + x₁) := by
    congr 1; ext i; ring
  rw [hcomm]
  exact h

/-- Characteristic-agnostic reduction of `F₁ = F₂ = 0` to `G_c(x₂) = 0`:
holds uniformly in every field `F` (both `char F = 2` and `char F ≠ 2`). -/
theorem pole_univariate_reduction {F : Type*} [Field F] {n : ℕ}
    (γ c : Fin n → F) (x₁ x₂ : F) (hC0 : ∑ i, c i ≠ 0)
    (hF1 : ∑ i, c i * (x₁ + (x₂ - γ i)⁻¹) = 0)
    (hF2 : ∑ i, c i * (x₁ + (x₂ - γ i)⁻¹) ^ 2 = 0) :
    (∑ i, c i * ((x₂ - γ i)⁻¹) ^ 2) -
      (∑ i, c i)⁻¹ * (∑ i, c i * (x₂ - γ i)⁻¹) ^ 2 = 0 := by
  set C0 := ∑ i, c i
  set S1 := ∑ i, c i * (x₂ - γ i)⁻¹
  set S2 := ∑ i, c i * ((x₂ - γ i)⁻¹) ^ 2
  have hx1 : x₁ = -S1 / C0 := (pole_x1_elim γ c x₁ x₂ hC0).mp hF1
  have hF2_exp : ∑ i, c i * (x₁ + (x₂ - γ i)⁻¹) ^ 2 =
      C0 * x₁ ^ 2 + 2 * x₁ * S1 + S2 := by
    calc ∑ i, c i * (x₁ + (x₂ - γ i)⁻¹) ^ 2
        = ∑ i, (c i * x₁ ^ 2 + 2 * x₁ * (c i * (x₂ - γ i)⁻¹) +
                c i * ((x₂ - γ i)⁻¹) ^ 2) := by
          congr 1; ext i; ring
      _ = (∑ i, c i * x₁ ^ 2) + (∑ i, 2 * x₁ * (c i * (x₂ - γ i)⁻¹)) + S2 := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ = C0 * x₁ ^ 2 + 2 * x₁ * S1 + S2 := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
  rw [hF2_exp, hx1] at hF2
  have hfield : C0 * (-S1 / C0) ^ 2 + 2 * (-S1 / C0) * S1 + S2 =
      S2 - C0⁻¹ * S1 ^ 2 := by
    field_simp [hC0]
    ring
  rw [← hfield]
  exact hF2

/-! ### Cleared-Denominator Polynomial `Pc` and Degree Cancellation -/

/-- Helper polynomial `L_W(i) := ∏_{r ∈ W \ {i}} (X - γ_r)`. -/
noncomputable def prodErase {F : Type*} [CommRing F] {n : ℕ}
    (γ : Fin n → F) (W : Finset (Fin n)) (i : Fin n) : Polynomial F :=
  ∏ r ∈ W.erase i, (Polynomial.X - Polynomial.C (γ r))

/-- Cleared-denominator polynomial `P_c(X)` from Eq. (9). -/
noncomputable def Pc {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (γ c : Fin n → F) : Polynomial F :=
  let W := supportFinset c
  let C0 := ∑ i, c i
  (∑ i ∈ W, Polynomial.C (c i) * (prodErase γ W i) ^ 2) -
    Polynomial.C (C0⁻¹) * (∑ i ∈ W, Polynomial.C (c i) * prodErase γ W i) ^ 2

/-- Every solution `(x₁, x₂)` of `F₁ = F₂ = 0` with `x₂ ∉ γ(W)` is a root of `Pc`. -/
theorem Pc_eval_zero_of_attack {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (γ c : Fin n → F) (x₁ x₂ : F) (hC0 : ∑ i, c i ≠ 0)
    (hx2 : ∀ i ∈ supportFinset c, x₂ - γ i ≠ 0)
    (hF1 : ∑ i, c i * (x₁ + (x₂ - γ i)⁻¹) = 0)
    (hF2 : ∑ i, c i * (x₁ + (x₂ - γ i)⁻¹) ^ 2 = 0) :
    (Pc γ c).eval x₂ = 0 := by
  set W := supportFinset c
  set D := ∏ r ∈ W, (x₂ - γ r)
  have hG := pole_univariate_reduction γ c x₁ x₂ hC0 hF1 hF2
  -- Rewrite sums over univ as sums over W
  have hS1 : ∑ i, c i * (x₂ - γ i)⁻¹ = ∑ i ∈ W, c i * (x₂ - γ i)⁻¹ :=
    sum_eq_sum_support c _ (fun i hi => by rw [hi, zero_mul])
  have hS2 : ∑ i, c i * ((x₂ - γ i)⁻¹) ^ 2 = ∑ i ∈ W, c i * ((x₂ - γ i)⁻¹) ^ 2 :=
    sum_eq_sum_support c _ (fun i hi => by rw [hi, zero_mul])
  rw [hS1, hS2] at hG
  -- Notice (prodErase γ W i).eval x₂ = D * (x₂ - γ i)⁻¹ for i ∈ W
  have hpe : ∀ i ∈ W, (prodErase γ W i).eval x₂ = D * (x₂ - γ i)⁻¹ := by
    intro i hi
    have hD : D = (x₂ - γ i) * ∏ r ∈ W.erase i, (x₂ - γ r) :=
      (Finset.mul_prod_erase W (fun r => x₂ - γ r) hi).symm
    simp only [prodErase, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C]
    rw [hD, mul_comm (x₂ - γ i), mul_assoc, mul_inv_cancel₀ (hx2 i hi), mul_one]
  -- Evaluate Pc at x₂ = D^2 * G_c(x₂)
  have heval : (Pc γ c).eval x₂ =
      D ^ 2 * ((∑ i ∈ W, c i * ((x₂ - γ i)⁻¹) ^ 2) -
        (∑ i, c i)⁻¹ * (∑ i ∈ W, c i * (x₂ - γ i)⁻¹) ^ 2) := by
    simp only [Pc, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_finset_sum, Polynomial.eval_C]
    have ht1 : ∑ i ∈ W, c i * ((prodErase γ W i).eval x₂) ^ 2 =
        D ^ 2 * ∑ i ∈ W, c i * ((x₂ - γ i)⁻¹) ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [hpe i hi]; ring
    have ht2 : ∑ i ∈ W, c i * (prodErase γ W i).eval x₂ =
        D * ∑ i ∈ W, c i * (x₂ - γ i)⁻¹ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [hpe i hi]; ring
    rw [ht1, ht2]
    ring
  rw [heval, hG, mul_zero]

/-- Evaluating `Pc` at a pole `γ ℓ` (`ℓ ∈ W`) annihilates every summand except `i = ℓ`. -/
theorem Pc_eval_pole {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (γ c : Fin n → F) {ℓ : Fin n} (hℓ : ℓ ∈ supportFinset c) :
    (Pc γ c).eval (γ ℓ) =
      (c ℓ - (∑ i, c i)⁻¹ * (c ℓ) ^ 2) * (∏ r ∈ (supportFinset c).erase ℓ, (γ ℓ - γ r)) ^ 2 := by
  set W := supportFinset c
  have hzero : ∀ i ∈ W, i ≠ ℓ → (prodErase γ W i).eval (γ ℓ) = 0 := by
    intro i _ hne
    simp only [prodErase, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C]
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne.symm, hℓ⟩) (sub_self _)
  simp only [Pc, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_finset_sum, Polynomial.eval_C]
  have hs1 : ∑ i ∈ W, c i * ((prodErase γ W i).eval (γ ℓ)) ^ 2 =
      c ℓ * ((prodErase γ W ℓ).eval (γ ℓ)) ^ 2 := by
    rw [Finset.sum_eq_single ℓ]
    · intro i hi hne; rw [hzero i hi hne, zero_pow two_ne_zero, mul_zero]
    · intro h; exact absurd hℓ h
  have hs2 : ∑ i ∈ W, c i * (prodErase γ W i).eval (γ ℓ) =
      c ℓ * (prodErase γ W ℓ).eval (γ ℓ) := by
    rw [Finset.sum_eq_single ℓ]
    · intro i hi hne; rw [hzero i hi hne, mul_zero]
    · intro h; exact absurd hℓ h
  rw [hs1, hs2]
  simp only [prodErase, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C]
  ring

/-- **Case 1 Non-Vanishing:** If `∃ ℓ ∈ supp(c)` with `c ℓ ≠ C₀` and `γ` is injective,
then `Pc γ c ≠ 0`. -/
theorem Pc_ne_zero_of_nonconst {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    {γ c : Fin n → F} (hγ_inj : Function.Injective γ) (hC0 : ∑ i, c i ≠ 0)
    {ℓ : Fin n} (hℓ : ℓ ∈ supportFinset c) (hnc : c ℓ ≠ ∑ i, c i) :
    Pc γ c ≠ 0 := by
  intro h0
  have hev := Pc_eval_pole γ c hℓ
  rw [h0, Polynomial.eval_zero] at hev
  have hcℓ : c ℓ ≠ 0 := (Finset.mem_filter.mp hℓ).2
  have hfac1 : c ℓ - (∑ i, c i)⁻¹ * (c ℓ) ^ 2 ≠ 0 := by
    have : c ℓ - (∑ i, c i)⁻¹ * (c ℓ) ^ 2 = (∑ i, c i)⁻¹ * c ℓ * ((∑ i, c i) - c ℓ) := by
      field_simp [hC0]; ring
    rw [this]
    exact mul_ne_zero (mul_ne_zero (inv_ne_zero hC0) hcℓ) (sub_ne_zero.mpr hnc.symm)
  have hfac2 : (∏ r ∈ (supportFinset c).erase ℓ, (γ ℓ - γ r)) ^ 2 ≠ 0 := by
    refine pow_ne_zero 2 (Finset.prod_ne_zero_iff.mpr ?_)
    intro r hr
    exact sub_ne_zero.mpr (fun h => (Finset.mem_erase.mp hr).1 (hγ_inj h).symm)
  exact mul_ne_zero hfac1 hfac2 hev.symm

/-! ### Top-Two Coefficient Lemmas for `∏_{r ∈ s} (X - γ_r)` -/

private lemma prod_X_sub_C_natDegree {F : Type*} [Field F] {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → F) :
    (∏ r ∈ s, (Polynomial.X - Polynomial.C (f r))).natDegree = s.card := by
  rw [Polynomial.natDegree_prod _ _ (fun r _ => Polynomial.X_sub_C_ne_zero _)]
  simp [Polynomial.natDegree_X_sub_C]

private lemma prod_X_sub_C_coeff_top {F : Type*} [Field F] {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → F) :
    (∏ r ∈ s, (Polynomial.X - Polynomial.C (f r))).coeff s.card = 1 := by
  have hm : (∏ r ∈ s, (Polynomial.X - Polynomial.C (f r))).Monic :=
    Polynomial.monic_prod_of_monic _ _ (fun r _ => Polynomial.monic_X_sub_C _)
  rw [← prod_X_sub_C_natDegree s f]
  exact hm.leadingCoeff

private lemma prod_X_sub_C_coeff_sub_one {F : Type*} [Field F] {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → F) (hs : 1 ≤ s.card) :
    (∏ r ∈ s, (Polynomial.X - Polynomial.C (f r))).coeff (s.card - 1) = -∑ r ∈ s, f r := by
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    simp only [Nat.add_sub_cancel]
    set Q := ∏ r ∈ t, (Polynomial.X - Polynomial.C (f r))
    have hQdeg : Q.natDegree = t.card := prod_X_sub_C_natDegree t f
    have hQtop : Q.coeff t.card = 1 := prod_X_sub_C_coeff_top t f
    rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    by_cases ht : t.card = 0
    · have hte : t = ∅ := Finset.card_eq_zero.mp ht
      subst hte
      simp [Q]
    · have ht1 : 1 ≤ t.card := Nat.one_le_iff_ne_zero.mpr ht
      have hX : (Polynomial.X * Q).coeff t.card = Q.coeff (t.card - 1) := by
        cases htc : t.card with
        | zero => exact absurd htc ht
        | succ m => simp [Polynomial.coeff_X_mul]
      rw [hX, ih ht1, hQtop, mul_one]
      ring

private lemma coeff_sq_top_two {F : Type*} [CommRing F] (P : Polynomial F) (m : ℕ)
    (hdeg : P.natDegree ≤ m) (hm : 1 ≤ m) :
    (P ^ 2).natDegree ≤ 2 * m ∧
    (P ^ 2).coeff (2 * m) = (P.coeff m) ^ 2 ∧
    (P ^ 2).coeff (2 * m - 1) = 2 * P.coeff m * P.coeff (m - 1) := by
  have hsq_deg : (P ^ 2).natDegree ≤ 2 * m := by
    calc (P ^ 2).natDegree ≤ 2 * P.natDegree := Polynomial.natDegree_pow_le
      _ ≤ 2 * m := Nat.mul_le_mul_left 2 hdeg
  have hgt : ∀ j : ℕ, m < j → P.coeff j = 0 := fun j hj =>
    Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg hj)
  have hc_top : (P ^ 2).coeff (2 * m) = (P.coeff m) ^ 2 := by
    rw [sq, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    rw [Finset.sum_eq_single m]
    · rw [show 2 * m - m = m by omega, sq]
    · intro k hk hne
      have hle : k ≤ 2 * m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      by_cases hkm : m < k
      · rw [hgt k hkm, zero_mul]
      · have hgt2 : m < 2 * m - k := by omega
        rw [hgt (2 * m - k) hgt2, mul_zero]
    · intro h; exfalso; exact h (Finset.mem_range.mpr (by omega))
  have hc_sub : (P ^ 2).coeff (2 * m - 1) = 2 * P.coeff m * P.coeff (m - 1) := by
    rw [sq, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hsplit : ∑ k ∈ Finset.range (2 * m - 1 + 1), P.coeff k * P.coeff (2 * m - 1 - k) =
        ∑ k ∈ ({m - 1, m} : Finset ℕ), P.coeff k * P.coeff (2 * m - 1 - k) := by
      symm
      apply Finset.sum_subset
      · intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        exact Finset.mem_range.mpr (by omega)
      · intro k hk hnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        have hle : k ≤ 2 * m - 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        by_cases hkm : m < k
        · rw [hgt k hkm, zero_mul]
        · have hgt2 : m < 2 * m - 1 - k := by omega
          rw [hgt (2 * m - 1 - k) hgt2, mul_zero]
    rw [hsplit, Finset.sum_pair (by omega : m - 1 ≠ m)]
    have heq1 : 2 * m - 1 - (m - 1) = m := by omega
    have heq2 : 2 * m - 1 - m = m - 1 := by omega
    rw [heq1, heq2]
    ring
  exact ⟨hsq_deg, hc_top, hc_sub⟩

/-- **Case 1 Degree Cancellation:** For `|supp(c)| ≥ 3`, both the `X^{2w-2}` and
`X^{2w-3}` terms of `Pc γ c` cancel identically, so `deg(Pc) ≤ 2w - 4 ≤ 2n - 4`. -/
theorem Pc_natDegree_le {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (γ c : Fin n → F) (hC0 : ∑ i, c i ≠ 0) (hw : 3 ≤ (supportFinset c).card) :
    (Pc γ c).natDegree ≤ 2 * (supportFinset c).card - 4 := by
  set W := supportFinset c
  set w := W.card
  set m := w - 1
  have hm1 : 1 ≤ m := by omega
  have h2m : 2 * m = 2 * w - 2 := by omega
  set C0 := ∑ i, c i
  have hC0W : ∑ i ∈ W, c i = C0 := (sum_eq_sum_support c c (fun _ h => h)).symm
  -- Properties of prodErase γ W i (degree m = w - 1)
  have hpe_card : ∀ i ∈ W, (W.erase i).card = m := fun i hi => Finset.card_erase_of_mem hi
  have hpe_deg : ∀ i ∈ W, (prodErase γ W i).natDegree = m := fun i hi => by
    rw [prodErase, prod_X_sub_C_natDegree, hpe_card i hi]
  have hpe_top : ∀ i ∈ W, (prodErase γ W i).coeff m = 1 := fun i hi => by
    rw [← hpe_card i hi]; exact prod_X_sub_C_coeff_top (W.erase i) γ
  have hpe_sub : ∀ i ∈ W, (prodErase γ W i).coeff (m - 1) = -∑ r ∈ W.erase i, γ r := fun i hi => by
    have hc1 : 1 ≤ (W.erase i).card := by rw [hpe_card i hi]; exact hm1
    rw [← hpe_card i hi]; exact prod_X_sub_C_coeff_sub_one (W.erase i) γ hc1
  -- Define A = ∑ c_i (prodErase i)^2 and B = ∑ c_i (prodErase i)
  set A : Polynomial F := ∑ i ∈ W, Polynomial.C (c i) * (prodErase γ W i) ^ 2
  set B : Polynomial F := ∑ i ∈ W, Polynomial.C (c i) * prodErase γ W i
  have hA_deg : A.natDegree ≤ 2 * m := by
    refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
    refine Finset.sup_le ?_
    intro i hi
    refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
    exact (coeff_sq_top_two (prodErase γ W i) m (le_of_eq (hpe_deg i hi)) hm1).1
  have hB_deg : B.natDegree ≤ m := by
    refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
    refine Finset.sup_le ?_
    intro i hi
    exact le_trans (Polynomial.natDegree_C_mul_le _ _) (le_of_eq (hpe_deg i hi))
  have hB_top : B.coeff m = C0 := by
    simp only [B, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul]
    rw [Finset.sum_congr rfl (fun i hi => by rw [hpe_top i hi, mul_one]), hC0W]
  have hB_sub : B.coeff (m - 1) = -∑ i ∈ W, c i * ∑ r ∈ W.erase i, γ r := by
    simp only [B, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul]
    rw [Finset.sum_congr rfl (fun i hi => by rw [hpe_sub i hi, mul_neg]), Finset.sum_neg_distrib]
  have hBsq := coeff_sq_top_two B m hB_deg hm1
  have hPc_deg_le : (Pc γ c).natDegree ≤ 2 * m := by
    change (A - Polynomial.C (C0⁻¹) * B ^ 2).natDegree ≤ 2 * m
    exact le_trans (Polynomial.natDegree_sub_le _ _)
      (max_le hA_deg (le_trans (Polynomial.natDegree_C_mul_le _ _) hBsq.1))
  -- Show coeff (2*m) = 0
  have hc_2m : (Pc γ c).coeff (2 * m) = 0 := by
    change (A - Polynomial.C (C0⁻¹) * B ^ 2).coeff (2 * m) = 0
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, hBsq.2.1, hB_top]
    have hA_top : A.coeff (2 * m) = C0 := by
      simp only [A, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul]
      rw [Finset.sum_congr rfl (fun i hi => by
        rw [(coeff_sq_top_two (prodErase γ W i) m (le_of_eq (hpe_deg i hi)) hm1).2.1,
            hpe_top i hi, one_pow, mul_one]), hC0W]
    rw [hA_top]
    field_simp [hC0]
    ring
  -- Show coeff (2*m - 1) = 0
  have hc_2m1 : (Pc γ c).coeff (2 * m - 1) = 0 := by
    change (A - Polynomial.C (C0⁻¹) * B ^ 2).coeff (2 * m - 1) = 0
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, hBsq.2.2, hB_top, hB_sub]
    have hA_sub : A.coeff (2 * m - 1) = -2 * ∑ i ∈ W, c i * ∑ r ∈ W.erase i, γ r := by
      simp only [A, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul]
      rw [Finset.sum_congr rfl (fun i hi => by
        rw [(coeff_sq_top_two (prodErase γ W i) m (le_of_eq (hpe_deg i hi)) hm1).2.2,
            hpe_top i hi, hpe_sub i hi])]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hA_sub]
    field_simp [hC0]
    ring
  -- Combine: every coeff at index > 2*w - 4 vanishes
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr ?_
  intro d hd
  by_cases h1 : 2 * m < d
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hPc_deg_le h1)
  · have hcases : d = 2 * m ∨ d = 2 * m - 1 := by omega
    rcases hcases with rfl | rfl
    · exact hc_2m
    · exact hc_2m1

/-- **Case 1 General Root-Count Bound (All Characteristics `p ≥ 2`):**
For any non-constant tuple `c` with `|supp(c)| ≥ 3`, `Pc γ c` has at most `2n - 4`
distinct roots in `F`. -/
theorem Pc_roots_card_le {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    {γ c : Fin n → F} (hγ_inj : Function.Injective γ) (hC0 : ∑ i, c i ≠ 0)
    (hw : 3 ≤ (supportFinset c).card)
    {ℓ : Fin n} (hℓ : ℓ ∈ supportFinset c) (hnc : c ℓ ≠ ∑ i, c i) :
    (Finset.univ.filter (fun x₂ : F => (Pc γ c).eval x₂ = 0)).card ≤ 2 * n - 4 := by
  have hne : Pc γ c ≠ 0 := Pc_ne_zero_of_nonconst hγ_inj hC0 hℓ hnc
  have hsub : Finset.univ.filter (fun x₂ : F => (Pc γ c).eval x₂ = 0) ⊆ (Pc γ c).roots.toFinset := by
    intro x₂ hx₂
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def]
    exact (Finset.mem_filter.mp hx₂).2
  have hcard_le : (supportFinset c).card ≤ n := by
    simpa [Fintype.card_fin] using (supportFinset c).card_le_univ
  calc (Finset.univ.filter (fun x₂ : F => (Pc γ c).eval x₂ = 0)).card
      ≤ (Pc γ c).roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ (Pc γ c).roots.card := Multiset.toFinset_card_le _
    _ ≤ (Pc γ c).natDegree := Polynomial.card_roots' _
    _ ≤ 2 * (supportFinset c).card - 4 := Pc_natDegree_le γ c hC0 hw
    _ ≤ 2 * n - 4 := by omega

/-! ### Characteristic 2 Frobenius Square-Root Halving (`≤ n - 2` Distinct Roots) -/

private lemma char2_add_sq {R : Type*} [CommRing R] [CharP R 2] (a b : R) :
    (a + b) ^ 2 = a ^ 2 + b ^ 2 := by
  have h2 : (2 : R) = 0 := CharP.cast_eq_zero R 2
  calc (a + b) ^ 2 = a ^ 2 + 2 * (a * b) + b ^ 2 := by ring
    _ = a ^ 2 + b ^ 2 := by rw [h2, zero_mul, add_zero]

private lemma char2_sum_sq {R : Type*} [CommRing R] [CharP R 2] {ι : Type*}
    (s : Finset ι) (f : ι → R) :
    (∑ i ∈ s, f i) ^ 2 = ∑ i ∈ s, (f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, char2_add_sq, ih]

private lemma char2_sub_eq_add {R : Type*} [CommRing R] [CharP R 2] (a b : R) :
    a - b = a + b := by
  have h2 : (2 : R) = 0 := CharP.cast_eq_zero R 2
  have hneg : -b = b := by
    have : b + b = 0 := by rw [← two_mul, h2, zero_mul]
    exact eq_neg_of_add_eq_zero_left this |>.symm
  rw [sub_eq_add_neg, hneg]

private lemma char2_sq_surjective {F : Type*} [Field F] [Fintype F] [CharP F 2] :
    Function.Surjective (fun x : F => x ^ 2) := by
  have hinj : Function.Injective (fun x : F => x ^ 2) := by
    intro a b hab
    dsimp only at hab
    have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
    have hdiff : (a - b) ^ 2 = 0 := by
      rw [char2_sub_eq_add, char2_add_sq, hab, ← two_mul, h2, zero_mul]
    exact sub_eq_zero.mp (pow_eq_zero hdiff)
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, rfl⟩ |>.2

/-- **Case 1 Characteristic-2 Frobenius Halving:**
Over any finite field `F` of characteristic `2`, `Pc γ c = Qc^2` for a non-zero
polynomial `Qc` of degree `≤ |supp(c)| - 2 ≤ n - 2`. Consequently, `Pc` has at
most `n - 2` distinct roots in `F` (halving the general `2n - 4` bound). -/
theorem Pc_char2_sq_root_bound {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    {n : ℕ} {γ c : Fin n → F} (hγ_inj : Function.Injective γ) (hC0 : ∑ i, c i ≠ 0)
    (hw : 3 ≤ (supportFinset c).card)
    {ℓ : Fin n} (hℓ : ℓ ∈ supportFinset c) (hnc : c ℓ ≠ ∑ i, c i) :
    (Finset.univ.filter (fun x₂ : F => (Pc γ c).eval x₂ = 0)).card ≤ n - 2 := by
  set W := supportFinset c
  set C0 := ∑ i, c i
  have hC0W : ∑ i ∈ W, c i = C0 := (sum_eq_sum_support c c (fun _ h => h)).symm
  -- Choose κ_i with κ_i^2 = c_i + C0⁻¹ * c_i^2 via Frobenius surjectivity
  let κ : Fin n → F := fun i => Classical.choose (char2_sq_surjective (c i + C0⁻¹ * (c i) ^ 2))
  have hκ_sq : ∀ i, (κ i) ^ 2 = c i + C0⁻¹ * (c i) ^ 2 :=
    fun i => Classical.choose_spec (char2_sq_surjective (c i + C0⁻¹ * (c i) ^ 2))
  -- Define Q_c(X) = ∑_{i ∈ W} κ_i * prodErase γ W i
  let Qc : Polynomial F := ∑ i ∈ W, Polynomial.C (κ i) * prodErase γ W i
  -- Prove Pc γ c = Qc ^ 2
  have hPc_eq : Pc γ c = Qc ^ 2 := by
    haveI : CharP (Polynomial F) 2 := Polynomial.instCharP 2
    rw [char2_sum_sq]
    unfold Pc
    rw [char2_sub_eq_add, char2_sum_sq, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_pow, mul_pow, ← map_pow, ← map_pow, hκ_sq i, map_add, map_mul, add_mul]
    ring
  -- Qc ≠ 0 since Pc ≠ 0
  have hQc_ne : Qc ≠ 0 := by
    intro h0
    have := Pc_ne_zero_of_nonconst hγ_inj hC0 hℓ hnc
    rw [hPc_eq, h0, zero_pow two_ne_zero] at this
    exact this rfl
  -- Show ∑_{i ∈ W} κ_i = 0 (its square is C0 + C0⁻¹ * C0^2 = C0 + C0 = 0)
  have hsum_κ : ∑ i ∈ W, κ i = 0 := by
    have hsq : (∑ i ∈ W, κ i) ^ 2 = 0 := by
      rw [char2_sum_sq]
      simp only [hκ_sq, Finset.sum_add_distrib, ← Finset.mul_sum, ← char2_sum_sq, hC0W]
      have hterm : C0⁻¹ * C0 ^ 2 = C0 := by field_simp [hC0]; ring
      have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
      rw [hterm, ← two_mul, h2, zero_mul]
    exact pow_eq_zero hsq
  -- Therefore deg(Qc) ≤ W.card - 2
  have hQc_deg : Qc.natDegree ≤ W.card - 2 := by
    set m := W.card - 1
    have hdeg_le : Qc.natDegree ≤ m := by
      refine le_trans (Polynomial.natDegree_sum_le _ _) (Finset.sup_le ?_)
      intro i hi
      refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
      rw [prodErase, prod_X_sub_C_natDegree, Finset.card_erase_of_mem hi]
    have htop_zero : Qc.coeff m = 0 := by
      simp only [Qc, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul]
      have h1 : ∀ i ∈ W, (prodErase γ W i).coeff m = 1 := fun i hi => by
        have hm_eq : (W.erase i).card = m := Finset.card_erase_of_mem hi
        rw [← hm_eq]
        exact prod_X_sub_C_coeff_top (W.erase i) γ
      rw [Finset.sum_congr rfl (fun i hi => by rw [h1 i hi, mul_one])]
      exact hsum_κ
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr ?_
    intro d hd
    by_cases hlt : m < d
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg_le hlt)
    · have : d = m := by omega
      subst this; exact htop_zero
  -- Every root of Pc is a root of Qc
  have hsub : Finset.univ.filter (fun x₂ : F => (Pc γ c).eval x₂ = 0) ⊆ Qc.roots.toFinset := by
    intro x₂ hx₂
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hQc_ne, Polynomial.IsRoot.def]
    have hev := (Finset.mem_filter.mp hx₂).2
    rw [hPc_eq, Polynomial.eval_pow] at hev
    exact pow_eq_zero hev
  have hW_le : W.card ≤ n := by simpa [Fintype.card_fin] using W.card_le_univ
  calc (Finset.univ.filter (fun x₂ : F => (Pc γ c).eval x₂ = 0)).card
      ≤ Qc.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ Qc.roots.card := Multiset.toFinset_card_le _
    _ ≤ Qc.natDegree := Polynomial.card_roots' _
    _ ≤ W.card - 2 := hQc_deg
    _ ≤ n - 2 := by omega

/-! ### Case 2: Constant Support (`C₀` Cancellation and `W ↦ W △ {0}` Involution) -/

/-- **Case 2 (`C₀` Cancellation):** If `c_i = C₀` for every `i ∈ W = supp(c)`,
then `F₁(x₁, x₂) = 0` determines `x₁ = -∑_{i ∈ W} (x₂ - γ_i)⁻¹` independently of `C₀`,
and `(W.card : F) = 1`. -/
theorem case2_const_support_x1 {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (γ c : Fin n → F) (x₁ x₂ : F) (hC0 : ∑ i, c i ≠ 0)
    (hconst : ∀ i ∈ supportFinset c, c i = ∑ j, c j)
    (hF1 : ∑ i, c i * (x₁ + (x₂ - γ i)⁻¹) = 0) :
    x₁ = -∑ i ∈ supportFinset c, (x₂ - γ i)⁻¹ ∧ ((supportFinset c).card : F) = 1 := by
  set W := supportFinset c
  set C0 := ∑ j, c j
  have hcard1 : (W.card : F) = 1 := by
    have hsum : ∑ i ∈ W, c i = C0 := (sum_eq_sum_support c c (fun _ h => h)).symm
    rw [Finset.sum_congr rfl (fun i hi => hconst i hi), Finset.sum_const, nsmul_eq_mul] at hsum
    exact mul_right_cancel₀ hC0 (by simpa using hsum)
  have hx1 := (pole_x1_elim γ c x₁ x₂ hC0).mp hF1
  have hS1 : ∑ i, c i * (x₂ - γ i)⁻¹ = C0 * ∑ i ∈ W, (x₂ - γ i)⁻¹ := by
    rw [sum_eq_sum_support c _ (fun i hi => by rw [hi, zero_mul])]
    rw [Finset.sum_congr rfl (fun i hi => by rw [hconst i hi]), ← Finset.mul_sum]
  have hx1' : x₁ = -∑ i ∈ W, (x₂ - γ i)⁻¹ := by
    rw [hx1, hS1]
    change -(C0 * ∑ i ∈ W, (x₂ - γ i)⁻¹) / C0 = -∑ i ∈ W, (x₂ - γ i)⁻¹
    field_simp [hC0]
    ring
  exact ⟨hx1', hcard1⟩

/-- **Case 2 Involution Bound:** For `n ≥ 1` and `p ≥ 2`, the number of subsets
`W ⊆ Fin n` with `|W| ≡ 1 (mod p)` is at most `2^{n-1}`, proved via the fixed-point-free
involution `W ↦ W △ {0}`. -/
theorem case2_subset_count_le {n p : ℕ} (hn : 1 ≤ n) (hp : 2 ≤ p) :
    ((Finset.univ : Finset (Finset (Fin n))).filter (fun W => W.card % p = 1)).card
      ≤ 2 ^ (n - 1) := by
  set A := (Finset.univ : Finset (Finset (Fin n))).filter (fun W => W.card % p = 1)
  let e0 : Fin n := ⟨0, hn⟩
  let toggle : Finset (Fin n) → Finset (Fin n) := fun W => symmDiff W {e0}
  have htoggle_inv : ∀ W, toggle (toggle W) = W := fun W => by
    simp [toggle, symmDiff_symmDiff_cancel_right]
  have htoggle_card : ∀ W, (toggle W).card = if e0 ∈ W then W.card - 1 else W.card + 1 := by
    intro W
    by_cases h : e0 ∈ W
    · simp only [if_pos h, toggle]
      have : symmDiff W {e0} = W.erase e0 := by
        ext x; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase]
        constructor
        · rintro (⟨hxW, hx0⟩ | ⟨rfl, hxW⟩)
          · exact ⟨hx0, hxW⟩
          · exact absurd h hxW
        · rintro ⟨hx0, hxW⟩
          exact Or.inl ⟨hxW, hx0⟩
      rw [this, Finset.card_erase_of_mem h]
    · simp only [if_neg h, toggle]
      have : symmDiff W {e0} = insert e0 W := by
        ext x; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
        constructor
        · rintro (⟨hxW, _⟩ | ⟨rfl, _⟩)
          · exact Or.inr hxW
          · exact Or.inl rfl
        · rintro (rfl | hxW)
          · exact Or.inr ⟨rfl, h⟩
          · exact Or.inl ⟨hxW, fun hx => h (hx ▸ hxW)⟩
      rw [this, Finset.card_insert_of_notMem h]
  have h2mod : 2 % p ≠ 1 := by
    by_cases hp2 : p = 2
    · subst hp2; decide
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hdisj : Disjoint A (A.image toggle) := by
    rw [Finset.disjoint_left]
    intro X hXA hXim
    rcases Finset.mem_image.mp hXim with ⟨W, hWA, rfl⟩
    have hW1 : W.card % p = 1 := (Finset.mem_filter.mp hWA).2
    have hT1 : (toggle W).card % p = 1 := (Finset.mem_filter.mp hXA).2
    rw [htoggle_card W] at hT1
    split_ifs at hT1 with h
    · have hWpos : 1 ≤ W.card := Finset.card_pos.mpr ⟨e0, h⟩
      have h1 : W.card = (W.card - 1) + 1 := (Nat.sub_add_cancel hWpos).symm
      rw [h1, Nat.add_mod, hT1, Nat.mod_eq_of_lt (by omega : 1 < p)] at hW1
      exact h2mod hW1
    · rw [Nat.add_mod, hW1, Nat.mod_eq_of_lt (by omega : 1 < p)] at hT1
      exact h2mod hT1
  have hinj : Function.Injective toggle := Function.LeftInverse.injective htoggle_inv
  have hunion : (A ∪ A.image toggle).card ≤ 2 ^ n := by
    calc (A ∪ A.image toggle).card
        ≤ (Finset.univ : Finset (Finset (Fin n))).card := Finset.card_le_univ _
      _ = 2 ^ n := by simp [Fintype.card_finset, Fintype.card_fin]
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinj] at hunion
  have h2n : 2 ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ, mul_comm]
  omega

end LrssShamir
