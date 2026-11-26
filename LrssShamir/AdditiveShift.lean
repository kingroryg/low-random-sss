import LrssShamir.DualCondition
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Definitions

/-!
# Single-Seed Additive Shifts, Moment-Rank Characterization, and Collusion Resilience

Formalizes Section 3 of the paper:
* `shift_unique_root` & `shift_bad_card_le`: Theorem 3.1 (degree-1 additive shift
  `α_i = γ_i + x₀` and its projective bad-set cardinality bound).
* `moment_rank_characterization`: Proposition 3.2 (geometric-progression condition
  `C₀^{j-1} C_j = C₁^j` for `k ≥ 3`).
* `collusion_dichotomy_necessity` & `collusion_dichotomy_sufficiency`: Lemma 3.3
  (Collusion Dichotomy Lemma).
* `vanishingPoly_shift_invariant`, `collusion_shift_unique_root`, and
  `collusion_bad_card_le`: Theorem 3.4 (simultaneous collusion resilience for all
  `0 ≤ t ≤ k - 2` using the same `d log₂ p`-bit additive shift).
-/

open scoped BigOperators Matrix
open Finset

namespace LrssShamir

/-! ### Theorem 3.1: Degree-1 Additive Shift -/

/-- Under `α_i = γ_i + x₀` with `C₀ = ∑ c_i ≠ 0`, the `j = 1` dual equation
determines `x₀ = -(∑ c_i γ_i) / (∑ c_i)` uniquely. -/
theorem shift_unique_root {F : Type*} [Field F] {n : ℕ}
    (γ c : Fin n → F) (x₀ : F) (hC0 : ∑ i, c i ≠ 0) :
    (∑ i, c i * (γ i + x₀) = 0) ↔ x₀ = -(∑ i, c i * γ i) / (∑ i, c i) := by
  have hexp : ∑ i, c i * (γ i + x₀) = (∑ i, c i) * x₀ + ∑ i, c i * γ i := by
    calc ∑ i, c i * (γ i + x₀)
        = ∑ i, (c i * x₀ + c i * γ i) := by congr 1; ext i; ring
      _ = (∑ i, c i * x₀) + ∑ i, c i * γ i := Finset.sum_add_distrib
      _ = (∑ i, c i) * x₀ + ∑ i, c i * γ i := by rw [← Finset.sum_mul]
  rw [hexp]
  constructor
  · intro h
    have h1 : (∑ i, c i) * x₀ = -(∑ i, c i * γ i) := eq_neg_of_add_eq_zero_left h
    rw [eq_div_iff hC0, mul_comm]
    exact h1
  · intro hx
    rw [hx, mul_div_cancel₀ _ hC0, neg_add_cancel]

/-- Corollary: any `DualAttack` at `α_i = γ_i + x₀` (for `k ≥ 2`) fixes `x₀`. -/
lemma shift_attack_fixes_x0 {F : Type*} [Field F] {n k : ℕ} (hk : 2 ≤ k)
    {γ c : Fin n → F} {x₀ : F} (hc : DualAttack (fun i => γ i + x₀) k c) :
    x₀ = -(∑ i, c i * γ i) / (∑ i, c i) := by
  have h1 := hc.2 1 (le_refl 1) (Nat.le_sub_one_of_lt hk)
  simp only [pow_one] at h1
  exact (shift_unique_root γ c x₀ hc.1).mp h1

open Classical in
/-- **Theorem 3.1 (Projective Bad-Set Bound):**
Over a finite field `F` containing `Fp` (e.g., `Fp = ZMod p`), for any `Fp*`-scaling-closed
probe set `S ⊆ F`, the set `Bad` of shifts `x₀ ∈ F` admitting a `DualAttack` in `S^n`
satisfies `(|Fp| - 1) * |Bad| ≤ |S|^n - 1` (hence `|Bad| ≤ (|S|^n - 1) / (|Fp| - 1)`). -/
theorem shift_bad_card_le {Fp F : Type*} [Field Fp] [Fintype Fp] [DecidableEq Fp]
    [Field F] [Fintype F] [DecidableEq F] [Algebra Fp F]
    {n k : ℕ} (hk : 2 ≤ k) (γ : Fin n → F) (S : Finset F)
    (hS_zero : (0 : F) ∈ S)
    (hS_scale : ∀ a : Fp, a ≠ 0 → ∀ x ∈ S, algebraMap Fp F a * x ∈ S) :
    (Fintype.card Fp - 1) *
      (Finset.univ.filter (fun x₀ : F =>
        ∃ c : Fin n → F, (∀ i, c i ∈ S) ∧ DualAttack (fun i => γ i + x₀) k c)).card
      ≤ S.card ^ n - 1 := by
  set Bad := Finset.univ.filter (fun x₀ : F =>
    ∃ c : Fin n → F, (∀ i, c i ∈ S) ∧ DualAttack (fun i => γ i + x₀) k c)
  set FpStar := Finset.univ.filter (fun a : Fp => a ≠ 0)
  set SnNonzero := (Fintype.piFinset (fun _ : Fin n => S)).erase 0
  let witness : (x₀ : F) → x₀ ∈ Bad → (Fin n → F) := fun x₀ hx =>
    Classical.choose (Finset.mem_filter.mp hx).2
  have hw_spec : ∀ (x₀ : F) (hx : x₀ ∈ Bad),
      (∀ i, witness x₀ hx i ∈ S) ∧ DualAttack (fun i => γ i + x₀) k (witness x₀ hx) :=
    fun x₀ hx => Classical.choose_spec (Finset.mem_filter.mp hx).2
  let φ : (p : F × Fp) → p ∈ Bad ×ˢ FpStar → (Fin n → F) := fun p hp =>
    let hx := (Finset.mem_product.mp hp).1
    fun i => algebraMap Fp F p.2 * witness p.1 hx i
  have hφ_mem : ∀ p hp, φ p hp ∈ SnNonzero := by
    intro ⟨x₀, a⟩ hp
    have hx : x₀ ∈ Bad := (Finset.mem_product.mp hp).1
    have ha : a ≠ 0 := (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).2
    have hspec := hw_spec x₀ hx
    refine Finset.mem_erase.mpr ⟨?_, Fintype.mem_piFinset.mpr (fun i => hS_scale a ha _ (hspec.1 i))⟩
    intro hzero
    have hsum0 : ∑ i, algebraMap Fp F a * witness x₀ hx i = 0 := by
      simp [show (fun i => algebraMap Fp F a * witness x₀ hx i) = 0 from hzero]
    rw [← Finset.mul_sum] at hsum0
    have ha_ne : algebraMap Fp F a ≠ 0 :=
      (map_ne_zero_iff (algebraMap Fp F) (RingHom.injective _)).mpr ha
    exact hspec.2.1 ((mul_eq_zero.mp hsum0).resolve_left ha_ne)
  have hφ_inj : ∀ p₁ hp₁ p₂ hp₂, φ p₁ hp₁ = φ p₂ hp₂ → p₁ = p₂ := by
    intro ⟨x₁, a₁⟩ hp₁ ⟨x₂, a₂⟩ hp₂ heq
    have hx₁ : x₁ ∈ Bad := (Finset.mem_product.mp hp₁).1
    have hx₂ : x₂ ∈ Bad := (Finset.mem_product.mp hp₂).1
    have ha₁ : a₁ ≠ 0 := (Finset.mem_filter.mp (Finset.mem_product.mp hp₁).2).2
    have ha₂ : a₂ ≠ 0 := (Finset.mem_filter.mp (Finset.mem_product.mp hp₂).2).2
    have hne₁ : algebraMap Fp F a₁ ≠ 0 :=
      (map_ne_zero_iff (algebraMap Fp F) (RingHom.injective _)).mpr ha₁
    have hne₂ : algebraMap Fp F a₂ ≠ 0 :=
      (map_ne_zero_iff (algebraMap Fp F) (RingHom.injective _)).mpr ha₂
    have hatt₁ := dual_attack_smul hne₁ (hw_spec x₁ hx₁).2
    have hatt₂ := dual_attack_smul hne₂ (hw_spec x₂ hx₂).2
    have hx1_eq := shift_attack_fixes_x0 hk hatt₁
    have hx2_eq := shift_attack_fixes_x0 hk hatt₂
    have hfun_i : ∀ i, algebraMap Fp F a₁ * witness x₁ hx₁ i =
        algebraMap Fp F a₂ * witness x₂ hx₂ i := congr_fun heq
    have hxeq : x₁ = x₂ := by
      rw [hx1_eq, hx2_eq]
      simp only [hfun_i]
    subst hxeq
    have hsum_eq : ∑ i, algebraMap Fp F a₁ * witness x₁ hx₁ i =
                   ∑ i, algebraMap Fp F a₂ * witness x₁ hx₁ i := by
      apply Finset.sum_congr rfl; intro i _; exact hfun_i i
    rw [← Finset.mul_sum, ← Finset.mul_sum] at hsum_eq
    have ha_map : algebraMap Fp F a₁ = algebraMap Fp F a₂ :=
      mul_right_cancel₀ (hw_spec x₁ hx₁).2.1 hsum_eq
    have ha_eq : a₁ = a₂ := RingHom.injective (algebraMap Fp F) ha_map
    exact Prod.ext rfl ha_eq
  let ψ : F × Fp → (Fin n → F) := fun p => if hp : p ∈ Bad ×ˢ FpStar then φ p hp else 0
  have hcard : (Bad ×ˢ FpStar).card ≤ SnNonzero.card :=
    Finset.card_le_card_of_injOn ψ
      (fun p hp => by
        have hp' : p ∈ Bad ×ˢ FpStar := Finset.mem_coe.mp hp
        dsimp only [ψ]; rw [dif_pos hp']; exact hφ_mem p hp')
      (fun p₁ hp₁ p₂ hp₂ heq => by
        have hp₁' : p₁ ∈ Bad ×ˢ FpStar := Finset.mem_coe.mp hp₁
        have hp₂' : p₂ ∈ Bad ×ˢ FpStar := Finset.mem_coe.mp hp₂
        dsimp only [ψ] at heq
        rw [dif_pos hp₁', dif_pos hp₂'] at heq
        exact hφ_inj p₁ hp₁' p₂ hp₂' heq)
  have hFpStar : FpStar.card = Fintype.card Fp - 1 := by
    have : FpStar = Finset.univ.erase (0 : Fp) := by
      ext a; simp [FpStar]
    rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  have hSn : SnNonzero.card = S.card ^ n - 1 := by
    have h0mem : (0 : Fin n → F) ∈ Fintype.piFinset (fun _ : Fin n => S) :=
      Fintype.mem_piFinset.mpr (fun _ => hS_zero)
    rw [Finset.card_erase_of_mem h0mem, Fintype.card_piFinset]
    simp
  rw [Finset.card_product, hFpStar, mul_comm] at hcard
  rw [hSn] at hcard
  exact hcard

/-! ### Proposition 3.2: Moment-Rank Characterization for `k ≥ 3` -/

private lemma alternating_choose_sum {F : Type*} [CommRing F] (j : ℕ) (hj : 1 ≤ j) :
    ∑ r ∈ Finset.range j, (Nat.choose j r : F) * (-1 : F) ^ (j - r) = -1 := by
  have h := add_pow (1 : F) (-1 : F) j
  rw [add_neg_cancel, zero_pow (Nat.pos_iff_ne_zero.mp hj)] at h
  rw [Finset.sum_range_succ] at h
  simp only [one_pow, one_mul, Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero, mul_one] at h
  have hcomm : (∑ r ∈ Finset.range j, (Nat.choose j r : F) * (-1 : F) ^ (j - r)) + 1 =
      (∑ r ∈ Finset.range j, (-1 : F) ^ (j - r) * (Nat.choose j r : F)) + 1 := by
    congr 1
    apply Finset.sum_congr rfl
    intro r _
    ring
  exact eq_neg_of_add_eq_zero_left (hcomm.trans h.symm)

/-- **Proposition 3.2 (Moment-Rank Characterization):**
For `k ≥ 3` and `α_i = γ_i + x₀`, a tuple `c` with `C₀ = ∑ c_i ≠ 0` satisfies
`DualAttack α k c` iff `x₀ = -C₁/C₀` and the moments `C_m = ∑ c_i γ_i^m` form a
geometric progression `C₀^{j-1} C_j = C₁^j` for all `2 ≤ j ≤ k - 1`. -/
theorem moment_rank_characterization {F : Type*} [Field F] {n k : ℕ} (hk : 3 ≤ k)
    (γ c : Fin n → F) (x₀ : F) (hC0 : ∑ i, c i ≠ 0) :
    DualAttack (fun i => γ i + x₀) k c ↔
      x₀ = -(∑ i, c i * γ i) / (∑ i, c i) ∧
      ∀ j : ℕ, 2 ≤ j → j ≤ k - 1 →
        (∑ i, c i) ^ (j - 1) * (∑ i, c i * γ i ^ j) = (∑ i, c i * γ i) ^ j := by
  set C0 := ∑ i, c i
  set C1 := ∑ i, c i * γ i
  set a0 := C1 / C0
  -- Helper: C_m = C0 * a0^m <=> C0^(m-1) * C_m = C1^m (for m ≥ 1)
  have hgeom_equiv : ∀ m : ℕ, 1 ≤ m →
      (∑ i, c i * γ i ^ m = C0 * a0 ^ m ↔ C0 ^ (m - 1) * (∑ i, c i * γ i ^ m) = C1 ^ m) := by
    intro m hm
    have hpow : C0 ^ (m - 1) * (C0 * a0 ^ m) = C1 ^ m := by
      have hm_eq : m - 1 + 1 = m := Nat.sub_add_cancel hm
      calc C0 ^ (m - 1) * (C0 * a0 ^ m)
          = (C0 ^ (m - 1) * C0) * (C1 / C0) ^ m := by ring
        _ = C0 ^ m * (C1 ^ m / C0 ^ m) := by rw [← pow_succ, hm_eq, div_pow]
        _ = C1 ^ m := mul_div_cancel₀ _ (pow_ne_zero m hC0)
    constructor
    · intro h; rw [h, hpow]
    · intro h
      have hne : C0 ^ (m - 1) ≠ 0 := pow_ne_zero _ hC0
      exact mul_left_cancel₀ hne (h.trans hpow.symm)
  -- Binomial expansion of ∑ c_i (γ_i - a0)^j
  have hbinom : ∀ j : ℕ,
      ∑ i, c i * (γ i + (-a0)) ^ j =
        ∑ r ∈ Finset.range (j + 1),
          (Nat.choose j r : F) * (-a0) ^ (j - r) * (∑ i, c i * γ i ^ r) := by
    intro j
    calc ∑ i, c i * (γ i + (-a0)) ^ j
        = ∑ i, c i * ∑ r ∈ Finset.range (j + 1),
            γ i ^ r * (-a0) ^ (j - r) * (Nat.choose j r : F) := by
          congr 1; ext i; rw [add_pow]
      _ = ∑ i, ∑ r ∈ Finset.range (j + 1),
            (Nat.choose j r : F) * (-a0) ^ (j - r) * (c i * γ i ^ r) := by
          congr 1; ext i; rw [Finset.mul_sum]; congr 1; ext r; ring
      _ = ∑ r ∈ Finset.range (j + 1), ∑ i,
            (Nat.choose j r : F) * (-a0) ^ (j - r) * (c i * γ i ^ r) := Finset.sum_comm
      _ = ∑ r ∈ Finset.range (j + 1),
            (Nat.choose j r : F) * (-a0) ^ (j - r) * (∑ i, c i * γ i ^ r) := by
          congr 1; ext r; rw [← Finset.mul_sum]
  constructor
  · intro hda
    have hx0 : x₀ = -a0 := by
      have h := shift_attack_fixes_x0 (by omega) hda
      simpa [a0, C0, C1, neg_div] using h
    refine ⟨by simpa [a0, C0, C1, neg_div] using hx0, ?_⟩
    -- Prove ∑ c_i γ_i^m = C0 * a0^m for all m ≤ k - 1 by strong induction
    have hall : ∀ m : ℕ, m ≤ k - 1 → ∑ i, c i * γ i ^ m = C0 * a0 ^ m := by
      intro m
      induction m using Nat.strongRecOn with
      | ind m ih =>
        intro hm
        cases m with
        | zero => simp [C0]
        | succ m' =>
          have hm1 : 1 ≤ m' + 1 := Nat.succ_le_succ (Nat.zero_le _)
          have hzero := hda.2 (m' + 1) hm1 hm
          rw [hx0, hbinom (m' + 1), Finset.sum_range_succ] at hzero
          simp only [Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero, mul_one, one_mul] at hzero
          have hlower : ∑ r ∈ Finset.range (m' + 1),
              (Nat.choose (m' + 1) r : F) * (-a0) ^ (m' + 1 - r) * (∑ i, c i * γ i ^ r)
              = -(C0 * a0 ^ (m' + 1)) := by
            have hstep : ∀ r ∈ Finset.range (m' + 1),
                (Nat.choose (m' + 1) r : F) * (-a0) ^ (m' + 1 - r) * (∑ i, c i * γ i ^ r) =
                (C0 * a0 ^ (m' + 1)) * ((Nat.choose (m' + 1) r : F) * (-1 : F) ^ (m' + 1 - r)) := by
              intro r hr
              have hrlt : r < m' + 1 := Finset.mem_range.mp hr
              rw [ih r hrlt (le_trans (Nat.le_of_lt hrlt) hm)]
              have hneg : (-a0) ^ (m' + 1 - r) = (-1 : F) ^ (m' + 1 - r) * a0 ^ (m' + 1 - r) := by
                rw [neg_eq_neg_one_mul, mul_pow]
              rw [hneg]
              have hadd : m' + 1 - r + r = m' + 1 := Nat.sub_add_cancel (Nat.le_of_lt hrlt)
              calc (Nat.choose (m' + 1) r : F) * ((-1 : F) ^ (m' + 1 - r) * a0 ^ (m' + 1 - r)) *
                    (C0 * a0 ^ r)
                  = C0 * (a0 ^ (m' + 1 - r) * a0 ^ r) *
                    ((Nat.choose (m' + 1) r : F) * (-1 : F) ^ (m' + 1 - r)) := by ring
                _ = (C0 * a0 ^ (m' + 1)) *
                    ((Nat.choose (m' + 1) r : F) * (-1 : F) ^ (m' + 1 - r)) := by
                  rw [← pow_add, hadd]
            rw [Finset.sum_congr rfl hstep, ← Finset.mul_sum,
                alternating_choose_sum (m' + 1) hm1, mul_neg_one]
          rw [hlower] at hzero
          exact eq_of_sub_eq_zero (by linear_combination hzero)
    intro j hj2 hjk
    exact (hgeom_equiv j (by omega)).mp (hall j hjk)
  · rintro ⟨hx0, hgeom⟩
    have hx0' : x₀ = -a0 := by simpa [a0, C0, C1, neg_div] using hx0
    have hall : ∀ m : ℕ, m ≤ k - 1 → ∑ i, c i * γ i ^ m = C0 * a0 ^ m := by
      intro m hm
      by_cases hm0 : m = 0
      · subst hm0; simp [C0]
      · by_cases hm1 : m = 1
        · subst hm1
          simp only [pow_one, a0, mul_div_cancel₀ _ hC0, C1]
        · exact (hgeom_equiv m (by omega)).mpr (hgeom m (by omega) hm)
    refine ⟨hC0, ?_⟩
    intro j hj1 hjk
    rw [hx0', hbinom j, Finset.sum_range_succ]
    simp only [Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero, mul_one, one_mul]
    rw [hall j hjk]
    have hstep : ∀ r ∈ Finset.range j,
        (Nat.choose j r : F) * (-a0) ^ (j - r) * (∑ i, c i * γ i ^ r) =
        (C0 * a0 ^ j) * ((Nat.choose j r : F) * (-1 : F) ^ (j - r)) := by
      intro r hr
      have hrlt : r < j := Finset.mem_range.mp hr
      rw [hall r (le_trans (Nat.le_of_lt hrlt) hjk)]
      have hneg : (-a0) ^ (j - r) = (-1 : F) ^ (j - r) * a0 ^ (j - r) := by
        rw [neg_eq_neg_one_mul, mul_pow]
      rw [hneg]
      have hadd : j - r + r = j := Nat.sub_add_cancel (Nat.le_of_lt hrlt)
      calc (Nat.choose j r : F) * ((-1 : F) ^ (j - r) * a0 ^ (j - r)) * (C0 * a0 ^ r)
          = C0 * (a0 ^ (j - r) * a0 ^ r) * ((Nat.choose j r : F) * (-1 : F) ^ (j - r)) := by ring
        _ = (C0 * a0 ^ j) * ((Nat.choose j r : F) * (-1 : F) ^ (j - r)) := by
          rw [← pow_add, hadd]
    rw [Finset.sum_congr rfl hstep, ← Finset.mul_sum, alternating_choose_sum j hj1,
        mul_neg_one, neg_add_cancel]

/-! ### Lemma 3.3 & Theorem 3.4: Collusion Dichotomy and Translation-Invariant Additive Shift -/

/-- Vanishing polynomial `P_T(X) = ∏_{u ∈ T} (X - α_u)`. -/
noncomputable def vanishingPoly {F : Type*} [CommRing F] {n : ℕ}
    (α : Fin n → F) (T : Finset (Fin n)) : Polynomial F :=
  ∏ u ∈ T, (Polynomial.X - Polynomial.C (α u))

lemma vanishingPoly_eval {F : Type*} [CommRing F] {n : ℕ}
    (α : Fin n → F) (T : Finset (Fin n)) (x : F) :
    (vanishingPoly α T).eval x = ∏ u ∈ T, (x - α u) := by
  simp [vanishingPoly, Polynomial.eval_prod]

lemma vanishingPoly_natDegree {F : Type*} [Field F] {n : ℕ}
    (α : Fin n → F) (T : Finset (Fin n)) :
    (vanishingPoly α T).natDegree = T.card := by
  unfold vanishingPoly
  rw [Polynomial.natDegree_prod _ _ (fun u _ => Polynomial.X_sub_C_ne_zero _)]
  simp [Polynomial.natDegree_X_sub_C]

/-- Exact algebraic collusion attack criterion on the remaining shares `Tᶜ` (Lemma 3.3 / Eq. (5)). -/
def CollusionAttack {F : Type*} [CommRing F] {n : ℕ}
    (α : Fin n → F) (k : ℕ) (T : Finset (Fin n)) (c : Fin n → F) : Prop :=
  (∑ i ∈ Tᶜ, c i * (∏ u ∈ T, (α i - α u)) ≠ 0) ∧
  ∀ j : ℕ, 1 ≤ j → j ≤ k - 1 - T.card →
    ∑ i ∈ Tᶜ, c i * (∏ u ∈ T, (α i - α u)) * (α i) ^ j = 0

/-- **Lemma 3.3 (Collusion Dichotomy — Necessity):**
If a full vector `c : Fin n → F` satisfies `DualAttack α k c` (modeling full corruptions
on `T` by allowing arbitrary `c_u` for `u ∈ T`), then its restriction to `Tᶜ` satisfies
`CollusionAttack α k T c`. -/
theorem collusion_dichotomy_necessity {F : Type*} [Field F] {n k : ℕ}
    {α : Fin n → F} (hα_ne : ∀ i, α i ≠ 0)
    (T : Finset (Fin n)) (hT : T.card ≤ k - 2)
    {c : Fin n → F} (hc : DualAttack α k c) :
    CollusionAttack α k T c := by
  -- Define functional Λ(g) = (-∑ c_i) * g(0) + ∑ c_i * g(α_i)
  have hΛ : ∀ g : Polynomial F, g.natDegree ≤ k - 1 →
      (-(∑ i, c i)) * g.eval 0 + ∑ i, c i * g.eval (α i) = 0 := by
    intro g hg
    rw [Polynomial.as_sum_range_C_mul_X_pow g]
    simp only [Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    rw [Finset.mul_sum]
    have hswap : ∑ i, c i * ∑ j ∈ Finset.range (g.natDegree + 1), g.coeff j * α i ^ j =
        ∑ j ∈ Finset.range (g.natDegree + 1), g.coeff j * ∑ i, c i * α i ^ j := by
      calc ∑ i, c i * ∑ j ∈ Finset.range (g.natDegree + 1), g.coeff j * α i ^ j
          = ∑ i, ∑ j ∈ Finset.range (g.natDegree + 1), g.coeff j * (c i * α i ^ j) := by
            congr 1; ext i; rw [Finset.mul_sum]; congr 1; ext j; ring
        _ = ∑ j ∈ Finset.range (g.natDegree + 1), ∑ i, g.coeff j * (c i * α i ^ j) :=
            Finset.sum_comm
        _ = ∑ j ∈ Finset.range (g.natDegree + 1), g.coeff j * ∑ i, c i * α i ^ j := by
            congr 1; ext j; rw [← Finset.mul_sum]
    rw [hswap, ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro j hj
    have hj_le : j ≤ k - 1 := le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hg
    cases j with
    | zero => simp; ring
    | succ j' =>
      have hzero_pow : (0 : F) ^ (j' + 1) = 0 := zero_pow (Nat.succ_ne_zero _)
      have hterm := hc.2 (j' + 1) (Nat.succ_le_succ (Nat.zero_le _)) hj_le
      rw [hzero_pow, mul_zero, mul_zero, zero_add, hterm, mul_zero]
  -- Evaluate Λ on P_T(X) * X^j for j = 0 and 1 ≤ j ≤ k - 1 - |T|
  have heval_T : ∀ j : ℕ, j ≤ k - 1 - T.card →
      (-(∑ i, c i)) * ((∏ u ∈ T, (0 - α u)) * (0 : F) ^ j) +
      ∑ i ∈ Tᶜ, c i * (∏ u ∈ T, (α i - α u)) * α i ^ j = 0 := by
    intro j hj
    let g : Polynomial F := vanishingPoly α T * Polynomial.X ^ j
    have hg_deg : g.natDegree ≤ k - 1 := by
      calc g.natDegree
          ≤ (vanishingPoly α T).natDegree + (Polynomial.X ^ j : Polynomial F).natDegree :=
            Polynomial.natDegree_mul_le
        _ = T.card + j := by rw [vanishingPoly_natDegree, Polynomial.natDegree_X_pow]
        _ ≤ k - 1 := by omega
    have h0 := hΛ g hg_deg
    have hsplit : ∑ i : Fin n, c i * g.eval (α i) =
        ∑ i ∈ Tᶜ, c i * (∏ u ∈ T, (α i - α u)) * α i ^ j := by
      rw [← Finset.sum_add_sum_compl T]
      have hT0 : ∑ i ∈ T, c i * g.eval (α i) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        simp only [g, Polynomial.eval_mul, vanishingPoly_eval, Polynomial.eval_pow,
          Polynomial.eval_X]
        have : ∏ u ∈ T, (α i - α u) = 0 :=
          Finset.prod_eq_zero hi (sub_self _)
        rw [this, zero_mul, mul_zero]
      rw [hT0, zero_add]
      apply Finset.sum_congr rfl
      intro i _
      simp only [g, Polynomial.eval_mul, vanishingPoly_eval, Polynomial.eval_pow,
        Polynomial.eval_X]
      ring
    rw [hsplit] at h0
    simpa [g, Polynomial.eval_mul, vanishingPoly_eval, Polynomial.eval_pow,
      Polynomial.eval_X] using h0
  constructor
  · have h0 := heval_T 0 (Nat.zero_le _)
    simp only [pow_zero, mul_one] at h0
    have hPT0 : ∏ u ∈ T, (0 - α u) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun u _ => by simp [hα_ne u])
    intro hcontra
    rw [hcontra, add_zero] at h0
    exact (mul_ne_zero (neg_ne_zero.mpr hc.1) hPT0) h0
  · intro j hj1 hjk
    have hj0 := heval_T j hjk
    have hzp : (0 : F) ^ j = 0 := zero_pow (Nat.pos_iff_ne_zero.mp hj1)
    rw [hzp, mul_zero, mul_zero, zero_add] at hj0
    exact hj0

/-- **Lemma 3.3 (Collusion Dichotomy — Sufficiency):**
Given `(c_i)_{i ∈ Tᶜ}` satisfying `CollusionAttack α k T c`, there exists an extension
`c' : Fin n → F` agreeing with `c` on `Tᶜ` that satisfies `DualAttack α k c'`. -/
theorem collusion_dichotomy_sufficiency {F : Type*} [Field F] {n k : ℕ}
    {α : Fin n → F} (hα_inj : Function.Injective α) (hα_ne : ∀ i, α i ≠ 0)
    (T : Finset (Fin n)) (_hT : T.card ≤ k - 2)
    {c : Fin n → F} (hca : CollusionAttack α k T c) :
    ∃ c' : Fin n → F, (∀ i ∈ Tᶜ, c' i = c i) ∧ DualAttack α k c' := by
  classical
  set t := T.card with ht_def
  have hPT0 : ∏ u ∈ T, (0 - α u) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun u _ => by simp [hα_ne u])
  set c₀ : F := -(∑ i ∈ Tᶜ, c i * ∏ u ∈ T, (α i - α u)) / ∏ u ∈ T, (0 - α u)
  have hc₀_ne : c₀ ≠ 0 := div_ne_zero (neg_ne_zero.mpr hca.1) hPT0
  -- Solve the t × t Vandermonde system on T for r = 0, ..., t - 1
  let e : Fin t ≃ T := (Fintype.equivFinOfCardEq (by simp [Fintype.card_coe, ht_def])).symm
  let aT : Fin t → F := fun s => α (e s)
  have haT_inj : Function.Injective aT := fun s₁ s₂ h => e.injective (Subtype.ext (hα_inj h))
  let M : Matrix (Fin t) (Fin t) F := (Matrix.vandermonde aT)ᵀ
  have hM_det : M.det ≠ 0 := by
    rw [Matrix.det_transpose, Matrix.det_vandermonde, Finset.prod_ne_zero_iff]
    intro i _
    rw [Finset.prod_ne_zero_iff]
    intro j hj
    simp only [Finset.mem_Ioi] at hj
    exact sub_ne_zero.mpr (fun h => ne_of_gt hj (haT_inj h))
  let rhs : Fin t → F := fun r =>
    -(if r.val = 0 then c₀ else 0) - ∑ i ∈ Tᶜ, c i * (α i) ^ r.val
  let sol : Fin t → F := M⁻¹.mulVec rhs
  have hMsol : M.mulVec sol = rhs := by
    simp only [sol, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hM_det),
      Matrix.one_mulVec]
  -- Define c' agreeing with c on Tᶜ and sol on T
  let c' : Fin n → F := fun i => if hi : i ∈ T then sol (e.symm ⟨i, hi⟩) else c i
  have hc'_compl : ∀ i ∈ Tᶜ, c' i = c i := by
    intro i hi
    have hni : i ∉ T := Finset.mem_compl.mp hi
    simp [c', hni]
  -- Define functional Λ(g) = c₀ * g(0) + ∑ i, c' i * g(α i)
  let Λ : Polynomial F →ₗ[F] F :=
    { toFun := fun g => c₀ * g.eval 0 + ∑ i, c' i * g.eval (α i)
      map_add' := fun g₁ g₂ => by
        simp only [Polynomial.eval_add, mul_add, Finset.sum_add_distrib]; ring
      map_smul' := fun r g => by
        simp only [Polynomial.smul_eq_C_mul, Polynomial.eval_mul, Polynomial.eval_C,
          smul_eq_mul, RingHom.id_apply]
        calc c₀ * (r * g.eval 0) + ∑ i, c' i * (r * g.eval (α i))
            = r * (c₀ * g.eval 0) + ∑ i, r * (c' i * g.eval (α i)) := by
              congr 1; · ring
              · apply Finset.sum_congr rfl; intro i _; ring
          _ = r * (c₀ * g.eval 0 + ∑ i, c' i * g.eval (α i)) := by
              rw [← Finset.mul_sum, ← mul_add] }
  -- Step 1: Λ(X^r) = 0 for all r < t
  have hΛ_low : ∀ r : ℕ, r < t → Λ (Polynomial.X ^ r) = 0 := by
    intro r hr
    have hrow := congr_fun hMsol ⟨r, hr⟩
    simp only [M, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde_apply,
      aT, rhs] at hrow
    have hsumT : ∑ u ∈ T, c' u * (α u) ^ r = ∑ s : Fin t, (α (e s)) ^ r * sol s := by
      have h1 : ∑ u ∈ T, c' u * (α u) ^ r = ∑ u : T, c' u.1 * (α u.1) ^ r :=
        (Finset.sum_coe_sort T (fun u => c' u * (α u) ^ r)).symm
      rw [h1, ← Equiv.sum_comp e]
      apply Finset.sum_congr rfl
      intro s _
      have hs : (e s).1 ∈ T := (e s).2
      simp only [c', dif_pos hs, Subtype.coe_eta, Equiv.symm_apply_apply]
      ring
    have hsplit : ∑ i : Fin n, c' i * (α i) ^ r =
        (∑ u ∈ T, c' u * (α u) ^ r) + ∑ i ∈ Tᶜ, c i * (α i) ^ r := by
      rw [← Finset.sum_add_sum_compl T]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      rw [hc'_compl i hi]
    simp only [Λ, LinearMap.coe_mk, AddHom.coe_mk, Polynomial.eval_pow, Polynomial.eval_X, hsplit,
      hsumT, hrow]
    cases r with
    | zero => simp
    | succ r' => simp [zero_pow (Nat.succ_ne_zero _)]
  -- Step 2: Λ(P_T(X) * X^j) = 0 for all j ≤ k - 1 - t
  have hΛ_high : ∀ j : ℕ, j ≤ k - 1 - t → Λ (vanishingPoly α T * Polynomial.X ^ j) = 0 := by
    intro j hj
    have hsplit : ∑ i : Fin n, c' i * (vanishingPoly α T * Polynomial.X ^ j).eval (α i) =
        ∑ i ∈ Tᶜ, c i * (∏ u ∈ T, (α i - α u)) * (α i) ^ j := by
      rw [← Finset.sum_add_sum_compl T]
      have hT0 : ∑ u ∈ T, c' u * (vanishingPoly α T * Polynomial.X ^ j).eval (α u) = 0 := by
        apply Finset.sum_eq_zero
        intro u hu
        simp only [Polynomial.eval_mul, vanishingPoly_eval]
        have : ∏ v ∈ T, (α u - α v) = 0 := Finset.prod_eq_zero hu (sub_self _)
        rw [this, zero_mul, mul_zero]
      rw [hT0, zero_add]
      apply Finset.sum_congr rfl
      intro i hi
      rw [hc'_compl i hi]
      simp only [Polynomial.eval_mul, vanishingPoly_eval, Polynomial.eval_pow, Polynomial.eval_X]
      ring
    change c₀ * (vanishingPoly α T * Polynomial.X ^ j).eval 0 +
      ∑ i : Fin n, c' i * (vanishingPoly α T * Polynomial.X ^ j).eval (α i) = 0
    rw [hsplit]
    simp only [Polynomial.eval_mul, vanishingPoly_eval, Polynomial.eval_pow, Polynomial.eval_X]
    cases j with
    | zero =>
      simp only [pow_zero, mul_one, c₀, div_mul_cancel₀ _ hPT0, neg_add_cancel]
    | succ j' =>
      rw [zero_pow (Nat.succ_ne_zero _), mul_zero, mul_zero, zero_add]
      exact hca.2 (j' + 1) (Nat.succ_le_succ (Nat.zero_le _)) hj
  -- Step 3: By strong induction on r ≤ k - 1, Λ(X^r) = 0 for ALL r ≤ k - 1!
  have hΛ_all : ∀ r : ℕ, r ≤ k - 1 → Λ (Polynomial.X ^ r) = 0 := by
    intro r
    induction r using Nat.strongRecOn with
    | ind r ih =>
      intro hr
      by_cases hlt : r < t
      · exact hΛ_low r hlt
      · have hge : t ≤ r := Nat.le_of_not_lt hlt
        set j := r - t
        have hj : j ≤ k - 1 - t := by omega
        have hPT_monic : (vanishingPoly α T).Monic :=
          Polynomial.monic_prod_of_monic _ _ (fun u _ => Polynomial.monic_X_sub_C _)
        have hdeg : (vanishingPoly α T * Polynomial.X ^ j).natDegree = r := by
          rw [Polynomial.natDegree_mul (hPT_monic.ne_zero) (pow_ne_zero j Polynomial.X_ne_zero),
              vanishingPoly_natDegree, Polynomial.natDegree_X_pow]
          omega
        have hlead : (vanishingPoly α T * Polynomial.X ^ j).coeff r = 1 := by
          rw [← hdeg]
          exact (hPT_monic.mul (Polynomial.monic_X_pow j)).leadingCoeff
        -- Write g := P_T(X) * X^j = X^r + ∑_{m < r} coeff_m * X^m
        let g := vanishingPoly α T * Polynomial.X ^ j
        have hg_eq : g = Polynomial.X ^ r +
            ∑ m ∈ Finset.range r, Polynomial.C (g.coeff m) * Polynomial.X ^ m := by
          conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow g]
          rw [hdeg, Finset.sum_range_succ, hlead, map_one, one_mul, add_comm]
        have hΛg := hΛ_high j hj
        change Λ g = 0 at hΛg
        rw [hg_eq, map_add, map_sum] at hΛg
        have hlow0 : ∑ m ∈ Finset.range r, Λ (Polynomial.C (g.coeff m) * Polynomial.X ^ m) = 0 := by
          apply Finset.sum_eq_zero
          intro m hm
          have hmlt : m < r := Finset.mem_range.mp hm
          have hsmul : Polynomial.C (g.coeff m) * Polynomial.X ^ m =
              g.coeff m • (Polynomial.X ^ m : Polynomial F) := by
            rw [Polynomial.smul_eq_C_mul]
          rw [hsmul, map_smul, ih m hmlt (le_trans (Nat.le_of_lt hmlt) hr), smul_zero]
        rw [hlow0, add_zero] at hΛg
        exact hΛg
  -- Extract DualAttack α k c' from hΛ_all
  refine ⟨c', hc'_compl, ?_, ?_⟩
  · have h0 := hΛ_all 0 (Nat.zero_le _)
    simp only [Λ, LinearMap.coe_mk, AddHom.coe_mk, pow_zero, Polynomial.eval_one, mul_one] at h0
    intro hsum0
    rw [hsum0, add_zero] at h0
    exact hc₀_ne h0
  · intro j hj1 hjk
    have hj := hΛ_all j hjk
    simp only [Λ, LinearMap.coe_mk, AddHom.coe_mk, Polynomial.eval_pow, Polynomial.eval_X,
      zero_pow (Nat.pos_iff_ne_zero.mp hj1), mul_zero, zero_add] at hj
    exact hj

/-- **Theorem 3.4 (Translation Invariance of Collusion Weights):**
Under `α_i = γ_i + x₀`, the vanishing-polynomial weight `P_T(α_i)` is completely
independent of `x₀`. -/
theorem vanishingPoly_shift_invariant {F : Type*} [CommRing F] {n : ℕ}
    (γ : Fin n → F) (x₀ : F) (T : Finset (Fin n)) (i : Fin n) :
    (vanishingPoly (fun j => γ j + x₀) T).eval (γ i + x₀) =
      (vanishingPoly γ T).eval (γ i) := by
  simp only [vanishingPoly_eval]
  apply Finset.prod_congr rfl
  intro u _
  ring

/-- Under `α_i = γ_i + x₀`, any `CollusionAttack` at subset `T` (with `|T| ≤ k - 2`, `k ≥ 2`)
uniquely determines `x₀` from the `j = 1` weighted equation. -/
theorem collusion_shift_unique_root {F : Type*} [Field F] {n k : ℕ} (hk : 2 ≤ k)
    (γ c : Fin n → F) (x₀ : F) (T : Finset (Fin n)) (hT : T.card ≤ k - 2)
    (hca : CollusionAttack (fun i => γ i + x₀) k T c) :
    x₀ = -(∑ i ∈ Tᶜ, c i * (∏ u ∈ T, (γ i - γ u)) * γ i) /
          (∑ i ∈ Tᶜ, c i * (∏ u ∈ T, (γ i - γ u))) := by
  have hwt : ∀ i, ∏ u ∈ T, ((γ i + x₀) - (γ u + x₀)) = ∏ u ∈ T, (γ i - γ u) := by
    intro i; apply Finset.prod_congr rfl; intro u _; ring
  have hC0 : ∑ i ∈ Tᶜ, c i * ∏ u ∈ T, (γ i - γ u) ≠ 0 := by
    simpa only [hwt] using hca.1
  have h1 := hca.2 1 (le_refl 1) (by omega)
  simp only [pow_one, hwt] at h1
  have hexp : ∑ i ∈ Tᶜ, c i * (∏ u ∈ T, (γ i - γ u)) * (γ i + x₀) =
      (∑ i ∈ Tᶜ, c i * (∏ u ∈ T, (γ i - γ u))) * x₀ +
      ∑ i ∈ Tᶜ, c i * (∏ u ∈ T, (γ i - γ u)) * γ i := by
    calc ∑ i ∈ Tᶜ, c i * (∏ u ∈ T, (γ i - γ u)) * (γ i + x₀)
        = ∑ i ∈ Tᶜ, (c i * (∏ u ∈ T, (γ i - γ u)) * x₀ +
                     c i * (∏ u ∈ T, (γ i - γ u)) * γ i) := by
          congr 1; ext i; ring
      _ = (∑ i ∈ Tᶜ, c i * (∏ u ∈ T, (γ i - γ u)) * x₀) +
          ∑ i ∈ Tᶜ, c i * (∏ u ∈ T, (γ i - γ u)) * γ i := Finset.sum_add_distrib
      _ = _ := by rw [← Finset.sum_mul]
  rw [hexp] at h1
  rw [eq_div_iff hC0, mul_comm]
  exact eq_neg_of_add_eq_zero_left h1

/-- **Theorem 3.4 (Binomial Counting Bound for Simultaneous Collusion Resilience):**
Summing `(S.card ^ (n - |T|) - 1)` over all subsets `T ⊆ Fin n` of size `≤ k - 2`
is bounded above by `(S.card + 1)^n - 1`. -/
theorem collusion_binomial_bound (n k s : ℕ) :
    ∑ T ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun T => T.card ≤ k - 2),
      (s ^ (n - T.card) - 1) ≤ (s + 1) ^ n - 1 := by
  have hle : ∑ T ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun T => T.card ≤ k - 2),
      (s ^ (n - T.card) - 1) ≤
      ∑ T : Finset (Fin n), (s ^ (n - T.card) - 1) :=
    Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  have huniv : ∑ T : Finset (Fin n), (s ^ (n - T.card) - 1) ≤ (s + 1) ^ n - 1 := by
    have hsplit : ∑ T : Finset (Fin n), (s ^ (n - T.card) - 1) =
        ∑ T ∈ Finset.univ.erase (Finset.univ : Finset (Fin n)), (s ^ (n - T.card) - 1) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (Finset.univ : Finset (Fin n)))]
      simp
    have hsub : ∑ T ∈ Finset.univ.erase (Finset.univ : Finset (Fin n)), (s ^ (n - T.card) - 1)
        ≤ ∑ T ∈ Finset.univ.erase (Finset.univ : Finset (Fin n)), s ^ (n - T.card) :=
      Finset.sum_le_sum (fun _ _ => Nat.sub_le _ _)
    have hbinom : ∑ T : Finset (Fin n), s ^ (n - T.card) = (s + 1) ^ n := by
      have hpow : (s + 1) ^ n = ∑ r ∈ Finset.range (n + 1), s ^ r * Nat.choose n r := by
        simpa only [one_pow, mul_one, Nat.cast_id] using add_pow s 1 n
      have hcard_sum : ∑ T : Finset (Fin n), s ^ (n - T.card) =
          ∑ r ∈ Finset.range (n + 1), (Nat.choose n r) * s ^ (n - r) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (n + 1))
          (fun T _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (by
            simpa [Fintype.card_fin] using T.card_le_univ)))]
        apply Finset.sum_congr rfl
        intro r _
        have hfilt : Finset.univ.filter (fun T : Finset (Fin n) => T.card = r) =
            Finset.powersetCard r Finset.univ := by
          ext T; simp [Finset.mem_powersetCard]
        rw [hfilt]
        calc ∑ T ∈ Finset.powersetCard r (Finset.univ : Finset (Fin n)), s ^ (n - T.card)
            = ∑ _T ∈ Finset.powersetCard r (Finset.univ : Finset (Fin n)), s ^ (n - r) := by
              apply Finset.sum_congr rfl
              intro T hT
              rw [(Finset.mem_powersetCard.mp hT).2]
          _ = (Finset.powersetCard r (Finset.univ : Finset (Fin n))).card * s ^ (n - r) := by
              rw [Finset.sum_const, smul_eq_mul]
          _ = Nat.choose n r * s ^ (n - r) := by
              rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      rw [hcard_sum]
      have hrev : ∑ r ∈ Finset.range (n + 1), Nat.choose n r * s ^ (n - r) =
          ∑ r ∈ Finset.range (n + 1), s ^ r * Nat.choose n r := by
        rw [← Finset.sum_range_reflect (fun r => s ^ r * Nat.choose n r) (n + 1)]
        apply Finset.sum_congr rfl
        intro r hr
        have hle' : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        simp only [Nat.add_sub_cancel, Nat.choose_symm hle', mul_comm]
      rw [hrev, ← hpow]
    have htotal : (∑ T ∈ Finset.univ.erase (Finset.univ : Finset (Fin n)), s ^ (n - T.card)) + 1
        = (s + 1) ^ n := by
      have h := Finset.add_sum_erase (Finset.univ : Finset (Finset (Fin n)))
        (fun T => s ^ (n - T.card)) (Finset.mem_univ (Finset.univ : Finset (Fin n)))
      simp only [Finset.card_univ, Fintype.card_fin, Nat.sub_self, pow_zero] at h
      omega
    omega
  exact le_trans hle huniv

/-- Scaling a `CollusionAttack` vector by a non-zero field element preserves `CollusionAttack`. -/
lemma collusion_attack_smul {F : Type*} [Field F] {n k : ℕ}
    {α : Fin n → F} {T : Finset (Fin n)} {c : Fin n → F} {lam : F}
    (hlam : lam ≠ 0) (hca : CollusionAttack α k T c) :
    CollusionAttack α k T (fun i => lam * c i) := by
  refine ⟨?_, ?_⟩
  · have hmul : ∑ i ∈ Tᶜ, lam * c i * ∏ u ∈ T, (α i - α u) =
        lam * ∑ i ∈ Tᶜ, c i * ∏ u ∈ T, (α i - α u) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
    rw [hmul]
    exact mul_ne_zero hlam hca.1
  · intro j hj1 hjk
    have h := hca.2 j hj1 hjk
    calc ∑ i ∈ Tᶜ, lam * c i * (∏ u ∈ T, (α i - α u)) * α i ^ j
        = lam * ∑ i ∈ Tᶜ, c i * (∏ u ∈ T, (α i - α u)) * α i ^ j := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
      _ = 0 := by rw [h, mul_zero]

open Classical in
/-- **Theorem 3.4 (Simultaneous Collusion Bad-Set Cardinality Bound):**
Over a finite field `F` containing `Fp`, for any `Fp*`-scaling-closed probe set `S ⊆ F`
with `0 ∈ S`, the set `BadColl` of shifts `x₀ ∈ F` admitting a `CollusionAttack` for
*some* coalition `T` of size `≤ k - 2` and witness `c` with `c i ∈ S` on `Tᶜ` satisfies
`(|Fp| - 1) * |BadColl| ≤ ∑_{|T| ≤ k - 2} (|S|^{n - |T|} - 1) ≤ (|S| + 1)^n - 1`. -/
theorem collusion_bad_card_le {Fp F : Type*} [Field Fp] [Fintype Fp] [DecidableEq Fp]
    [Field F] [Fintype F] [DecidableEq F] [Algebra Fp F]
    {n k : ℕ} (hk : 2 ≤ k) (γ : Fin n → F) (S : Finset F)
    (hS_zero : (0 : F) ∈ S)
    (hS_scale : ∀ a : Fp, a ≠ 0 → ∀ x ∈ S, algebraMap Fp F a * x ∈ S) :
    (Fintype.card Fp - 1) *
      (Finset.univ.filter (fun x₀ : F =>
        ∃ T : Finset (Fin n), T.card ≤ k - 2 ∧
          ∃ c : Fin n → F, (∀ i ∈ Tᶜ, c i ∈ S) ∧
            CollusionAttack (fun i => γ i + x₀) k T c)).card
      ≤ (S.card + 1) ^ n - 1 := by
  set BadColl := Finset.univ.filter (fun x₀ : F =>
    ∃ T : Finset (Fin n), T.card ≤ k - 2 ∧
      ∃ c : Fin n → F, (∀ i ∈ Tᶜ, c i ∈ S) ∧
        CollusionAttack (fun i => γ i + x₀) k T c)
  set FpStar := Finset.univ.filter (fun a : Fp => a ≠ 0)
  set ValidT := (Finset.univ : Finset (Finset (Fin n))).filter (fun T => T.card ≤ k - 2)
  -- Zero-padded target vectors for a given T: c : Fin n → F supported on Tᶜ with c i ∈ S, c ≠ 0
  let sliceS : Finset (Fin n) → Finset (Fin n → F) := fun T =>
    (Fintype.piFinset (fun i : Fin n => if i ∈ Tᶜ then S else {0})).erase 0
  set Target : Finset (Finset (Fin n) × (Fin n → F)) :=
    ValidT.biUnion (fun T => (sliceS T).image (fun c => (T, c)))
  -- For each x₀ ∈ BadColl, pick a witness (T, c) zeroed on T
  let witT : (x₀ : F) → x₀ ∈ BadColl → Finset (Fin n) := fun x₀ hx =>
    Classical.choose (Finset.mem_filter.mp hx).2
  have hwitT_spec : ∀ (x₀ : F) (hx : x₀ ∈ BadColl),
      (witT x₀ hx).card ≤ k - 2 ∧
      ∃ c : Fin n → F, (∀ i ∈ (witT x₀ hx)ᶜ, c i ∈ S) ∧
        CollusionAttack (fun i => γ i + x₀) k (witT x₀ hx) c :=
    fun x₀ hx => Classical.choose_spec (Finset.mem_filter.mp hx).2
  let witC : (x₀ : F) → x₀ ∈ BadColl → (Fin n → F) := fun x₀ hx =>
    Classical.choose (hwitT_spec x₀ hx).2
  have hwitC_spec : ∀ (x₀ : F) (hx : x₀ ∈ BadColl),
      (∀ i ∈ (witT x₀ hx)ᶜ, witC x₀ hx i ∈ S) ∧
      CollusionAttack (fun i => γ i + x₀) k (witT x₀ hx) (witC x₀ hx) :=
    fun x₀ hx => Classical.choose_spec (hwitT_spec x₀ hx).2
  -- Map (x₀, a) ↦ (T(x₀), fun i => if i ∈ T(x₀)ᶜ then a * c(x₀) i else 0)
  let φ : (p : F × Fp) → p ∈ BadColl ×ˢ FpStar → Finset (Fin n) × (Fin n → F) := fun p hp =>
    let hx := (Finset.mem_product.mp hp).1
    let T := witT p.1 hx
    (T, fun i => if i ∈ Tᶜ then algebraMap Fp F p.2 * witC p.1 hx i else 0)
  have hφ_mem : ∀ p hp, φ p hp ∈ Target := by
    intro ⟨x₀, a⟩ hp
    have hx : x₀ ∈ BadColl := (Finset.mem_product.mp hp).1
    have ha : a ≠ 0 := (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).2
    have ha_ne : algebraMap Fp F a ≠ 0 :=
      (map_ne_zero_iff (algebraMap Fp F) (RingHom.injective _)).mpr ha
    set T := witT x₀ hx
    have hTmem : T ∈ ValidT := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hwitT_spec x₀ hx).1⟩
    refine Finset.mem_biUnion.mpr ⟨T, hTmem, Finset.mem_image.mpr ⟨_, ?_, rfl⟩⟩
    refine Finset.mem_erase.mpr ⟨?_, Fintype.mem_piFinset.mpr ?_⟩
    · intro hzero
      have hsum0 : ∑ i ∈ Tᶜ, (algebraMap Fp F a * witC x₀ hx i) *
          ∏ u ∈ T, ((γ i + x₀) - (γ u + x₀)) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        have hci := congr_fun hzero i
        simp only [T, if_pos hi, Pi.zero_apply] at hci
        rw [hci, zero_mul]
      have hatt := collusion_attack_smul ha_ne (hwitC_spec x₀ hx).2
      exact hatt.1 hsum0
    · intro i
      by_cases hi : i ∈ Tᶜ
      · simp only [T, if_pos hi]
        exact hS_scale a ha _ ((hwitC_spec x₀ hx).1 i hi)
      · simp only [T, if_neg hi, Finset.mem_singleton]
  have hφ_inj : ∀ p₁ hp₁ p₂ hp₂, φ p₁ hp₁ = φ p₂ hp₂ → p₁ = p₂ := by
    intro ⟨x₁, a₁⟩ hp₁ ⟨x₂, a₂⟩ hp₂ heq
    have hx₁ : x₁ ∈ BadColl := (Finset.mem_product.mp hp₁).1
    have hx₂ : x₂ ∈ BadColl := (Finset.mem_product.mp hp₂).1
    have ha₁ : a₁ ≠ 0 := (Finset.mem_filter.mp (Finset.mem_product.mp hp₁).2).2
    have ha₂ : a₂ ≠ 0 := (Finset.mem_filter.mp (Finset.mem_product.mp hp₂).2).2
    have hne₁ : algebraMap Fp F a₁ ≠ 0 :=
      (map_ne_zero_iff (algebraMap Fp F) (RingHom.injective _)).mpr ha₁
    have hne₂ : algebraMap Fp F a₂ ≠ 0 :=
      (map_ne_zero_iff (algebraMap Fp F) (RingHom.injective _)).mpr ha₂
    have hTeq : witT x₁ hx₁ = witT x₂ hx₂ := congr_arg Prod.fst heq
    have hfeq : (fun i => if i ∈ (witT x₁ hx₁)ᶜ then algebraMap Fp F a₁ * witC x₁ hx₁ i else 0) =
                (fun i => if i ∈ (witT x₂ hx₂)ᶜ then algebraMap Fp F a₂ * witC x₂ hx₂ i else 0) :=
      congr_arg Prod.snd heq
    have hci_eq : ∀ i ∈ (witT x₁ hx₁)ᶜ,
        algebraMap Fp F a₁ * witC x₁ hx₁ i = algebraMap Fp F a₂ * witC x₂ hx₂ i := by
      intro i hi
      have h := congr_fun hfeq i
      have hi2 : i ∈ (witT x₂ hx₂)ᶜ := hTeq ▸ hi
      simp only [if_pos hi, if_pos hi2] at h
      exact h
    have hatt₁ := collusion_attack_smul hne₁ (hwitC_spec x₁ hx₁).2
    have hatt₂ := collusion_attack_smul hne₂ (hwitC_spec x₂ hx₂).2
    have hx1_eq := collusion_shift_unique_root hk γ _ x₁ (witT x₁ hx₁) (hwitT_spec x₁ hx₁).1 hatt₁
    have hx2_eq := collusion_shift_unique_root hk γ _ x₂ (witT x₂ hx₂) (hwitT_spec x₂ hx₂).1 hatt₂
    have hxeq : x₁ = x₂ := by
      rw [hx1_eq, hx2_eq]
      rw [← hTeq]
      congr 1
      · congr 1
        apply Finset.sum_congr rfl
        intro i hi
        rw [hci_eq i hi]
      · apply Finset.sum_congr rfl
        intro i hi
        rw [hci_eq i hi]
    subst hxeq
    -- Now witT and witC coincide, so summing against translation-invariant weights gives a₁ = a₂
    set T := witT x₁ hx₁
    have hsum_eq : ∑ i ∈ Tᶜ, (algebraMap Fp F a₁ * witC x₁ hx₁ i) * ∏ u ∈ T, ((γ i + x₁) - (γ u + x₁)) =
                   ∑ i ∈ Tᶜ, (algebraMap Fp F a₂ * witC x₁ hx₁ i) * ∏ u ∈ T, ((γ i + x₁) - (γ u + x₁)) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hci_eq i hi]
    have hfac : ∀ a : Fp,
        ∑ i ∈ Tᶜ, (algebraMap Fp F a * witC x₁ hx₁ i) * ∏ u ∈ T, ((γ i + x₁) - (γ u + x₁)) =
        algebraMap Fp F a * ∑ i ∈ Tᶜ, witC x₁ hx₁ i * ∏ u ∈ T, ((γ i + x₁) - (γ u + x₁)) := by
      intro a; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
    rw [hfac a₁, hfac a₂] at hsum_eq
    have ha_map : algebraMap Fp F a₁ = algebraMap Fp F a₂ :=
      mul_right_cancel₀ (hwitC_spec x₁ hx₁).2.1 hsum_eq
    exact Prod.ext rfl (RingHom.injective (algebraMap Fp F) ha_map)
  -- Cardinality of BadColl × FpStar ≤ Target.card
  let ψ : F × Fp → Finset (Fin n) × (Fin n → F) :=
    fun p => if hp : p ∈ BadColl ×ˢ FpStar then φ p hp else (∅, 0)
  have hcard_le : (BadColl ×ˢ FpStar).card ≤ Target.card :=
    Finset.card_le_card_of_injOn ψ
      (fun p hp => by
        have hp' : p ∈ BadColl ×ˢ FpStar := Finset.mem_coe.mp hp
        dsimp only [ψ]; rw [dif_pos hp']; exact hφ_mem p hp')
      (fun p₁ hp₁ p₂ hp₂ heq => by
        have hp₁' : p₁ ∈ BadColl ×ˢ FpStar := Finset.mem_coe.mp hp₁
        have hp₂' : p₂ ∈ BadColl ×ˢ FpStar := Finset.mem_coe.mp hp₂
        dsimp only [ψ] at heq
        rw [dif_pos hp₁', dif_pos hp₂'] at heq
        exact hφ_inj p₁ hp₁' p₂ hp₂' heq)
  -- Bound Target.card ≤ ∑ T ∈ ValidT, (S.card ^ (n - T.card) - 1) ≤ (S.card + 1)^n - 1
  have hslice_card : ∀ T : Finset (Fin n), (sliceS T).card = S.card ^ (n - T.card) - 1 := by
    intro T
    have h0mem : (0 : Fin n → F) ∈ Fintype.piFinset (fun i : Fin n => if i ∈ Tᶜ then S else {0}) := by
      refine Fintype.mem_piFinset.mpr (fun i => ?_)
      by_cases hi : i ∈ Tᶜ
      · simp [hi, hS_zero]
      · simp [hi]
    rw [Finset.card_erase_of_mem h0mem, Fintype.card_piFinset]
    have hprod : ∏ i : Fin n, (if i ∈ Tᶜ then S else ({0} : Finset F)).card =
        S.card ^ (n - T.card) := by
      rw [← Finset.prod_mul_prod_compl Tᶜ]
      have h1 : ∏ i ∈ Tᶜ, (if i ∈ Tᶜ then S else ({0} : Finset F)).card = S.card ^ Tᶜ.card := by
        calc ∏ i ∈ Tᶜ, (if i ∈ Tᶜ then S else ({0} : Finset F)).card
            = ∏ _i ∈ Tᶜ, S.card := Finset.prod_congr rfl (fun i hi => by simp [hi])
          _ = S.card ^ Tᶜ.card := Finset.prod_const _
      have h2 : ∏ i ∈ Tᶜᶜ, (if i ∈ Tᶜ then S else ({0} : Finset F)).card = 1 := by
        refine Finset.prod_eq_one (fun i hi => ?_)
        have hni : i ∉ Tᶜ := Finset.mem_compl.mp hi
        simp [hni]
      rw [h1, h2, mul_one, Finset.card_compl, Fintype.card_fin]
    rw [hprod]
  have hTarget_le : Target.card ≤ ∑ T ∈ ValidT, (S.card ^ (n - T.card) - 1) := by
    calc Target.card
        ≤ ∑ T ∈ ValidT, ((sliceS T).image (fun c => (T, c))).card := Finset.card_biUnion_le
      _ ≤ ∑ T ∈ ValidT, (sliceS T).card := Finset.sum_le_sum (fun _ _ => Finset.card_image_le)
      _ = ∑ T ∈ ValidT, (S.card ^ (n - T.card) - 1) := Finset.sum_congr rfl (fun T _ => hslice_card T)
  have hFpStar : FpStar.card = Fintype.card Fp - 1 := by
    have : FpStar = Finset.univ.erase (0 : Fp) := by ext a; simp [FpStar]
    rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  rw [Finset.card_product, hFpStar, mul_comm] at hcard_le
  exact le_trans hcard_le (le_trans hTarget_le (collusion_binomial_bound n k S.card))

end LrssShamir
