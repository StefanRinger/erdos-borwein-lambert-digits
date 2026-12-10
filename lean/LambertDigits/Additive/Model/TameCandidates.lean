import LambertDigits.Additive.Model.TameParameters
import LambertDigits.Arithmetic.Model.ModelAssumptions

/-! # The candidate set of the tame array at the input to Lemma

The only enlarged fixed threshold is lambda >= K(C)+2. The cubic candidate
count, diameter, and all conditions on the modulus and prime window retain
their existing bounds. The scale threshold is chosen after the fixed C.
-/

noncomputable section
open Filter Finset
open scoped Topology

namespace LambertDigits.Additive.Model.TameParameters

open LambertDigits.Arithmetic.Model.PaperParameter

/-- At C = 1, the boundary condition is exactly the threshold 18. -/
theorem LPrime_add_one_le_two_lambda_sq (C : ℕ) {Y : ℝ}
    (hlam : (K C : ℝ) + 2 ≤ lambda Y) :
    (LPrime C Y : ℝ) + 1 ≤ 2 * lambda Y ^ 2 := by
  have hK0 : (0 : ℝ) ≤ K C := Nat.cast_nonneg _
  have hlam0 : 0 ≤ lambda Y := by linarith
  have hell : (ell Y : ℝ) ≤ lambda Y ^ 2 := Nat.floor_le (sq_nonneg _)
  have hx : (x0 C Y : ℝ) < (K C : ℝ) * lambda Y + 1 :=
    Nat.ceil_lt_add_one (mul_nonneg hK0 hlam0)
  simp only [LPrime, Nat.cast_add]
  nlinarith [mul_nonneg (sub_nonneg.mpr hlam) hlam0]

theorem eventually_candidates_bounds (C : ℕ) :
    ∀ᶠ Y : ℝ in atTop,
      ((candidates C Y).card : ℝ) ≤ lambda Y ^ 3 ∧
      ∀ t : ℕ, t ∈ candidates C Y → (t : ℝ) ≤ N Y := by
  filter_upwards [lambda_tendsto.eventually_ge_atTop ((K C : ℝ) + 2),
    nu_tendsto.eventually_ge_atTop 16, eventually_gt_atTop (0 : ℝ),
    lambda_sq_div_Y_tendsto.eventually
      (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
    with Y hlam hnu hY hratio
  have hK0 : (0 : ℝ) ≤ K C := Nat.cast_nonneg _
  have hlam2 : 2 ≤ lambda Y := by linarith
  have hlam0 : 0 < lambda Y := by linarith
  have hD := D_le_quarter_lambda hlam0 hnu
  have hL := LPrime_add_one_le_two_lambda_sq C hlam
  have hlam3 : (2 : ℝ) ≤ lambda Y ^ 3 := by
    calc
      2 ≤ (2 : ℝ) ^ 3 := by norm_num
      _ ≤ lambda Y ^ 3 := pow_le_pow_left₀ (by norm_num) hlam2 3
  have hproduct : (D Y : ℝ) * ((LPrime C Y : ℝ) + 1) ≤ lambda Y ^ 3 / 2 := by
    calc
      _ ≤ (lambda Y / 4) * (2 * lambda Y ^ 2) :=
        mul_le_mul hD hL (by positivity) (by positivity)
      _ = _ := by ring
  have hL_Y : (LPrime C Y : ℝ) + 1 ≤ Y := by
    have h := (div_le_iff₀ hY).mp hratio
    linarith
  constructor
  · rw [card_candidates]
    push_cast
    linarith
  · intro t ht
    have htN : t ≤ D Y * (LPrime C Y + 1) := by
      have h := mem_range.mp ht
      omega
    calc
      (t : ℝ) ≤ (D Y : ℝ) * ((LPrime C Y : ℝ) + 1) := by exact_mod_cast htN
      _ ≤ (D Y : ℝ) * Y := mul_le_mul_of_nonneg_left hL_Y (Nat.cast_nonneg _)
      _ = N Y := rfl

theorem candidates_threshold (C : ℕ) :
    ∃ Y0 : ℝ, ∀ Y : ℝ, Y0 ≤ Y →
      ((candidates C Y).card : ℝ) ≤ lambda Y ^ 3 ∧
      ∀ t : ℕ, t ∈ candidates C Y → (t : ℝ) ≤ N Y :=
  eventually_atTop.mp (eventually_candidates_bounds C)

theorem eventually_candidates_diameter (C : ℕ) :
    ∀ᶠ Y : ℝ in atTop, (D Y : ℝ) * (LPrime C Y + 1) < lambda Y ^ 12 := by
  filter_upwards [eventually_candidates_bounds C, lambda_tendsto.eventually_gt_atTop 1]
    with Y hbound hlam
  have hk := hbound.1
  rw [card_candidates] at hk
  push_cast at hk
  have h12 : lambda Y ^ 3 ≤ lambda Y ^ 12 :=
    pow_le_pow_right₀ hlam.le (by norm_num)
  linarith

theorem candidates_distance_le (C : ℕ) (Y : ℝ) {t u : ℕ}
    (ht : t ∈ candidates C Y) (hu : u ∈ candidates C Y) :
    |(t : ℝ) - u| ≤ (D Y : ℝ) * (LPrime C Y + 1) := by
  have htN : t ≤ D Y * (LPrime C Y + 1) := by
    have h := mem_range.mp ht
    omega
  have huN : u ≤ D Y * (LPrime C Y + 1) := by
    have h := mem_range.mp hu
    omega
  have htR : (t : ℝ) ≤ (D Y : ℝ) * (LPrime C Y + 1) := by exact_mod_cast htN
  have huR : (u : ℝ) ≤ (D Y : ℝ) * (LPrime C Y + 1) := by exact_mod_cast huN
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have hu0 : (0 : ℝ) ≤ u := Nat.cast_nonneg u
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- All hypotheses of the existing uniform model lemma;
the conditions on N, Q, and the prime window are retained unchanged. -/
theorem lemma26_parameter_threshold (C : ℕ) :
    ∃ Y0 : ℝ, 1 ≤ Y0 ∧ ∀ Y : ℝ, Y0 ≤ Y →
      1 < lambda Y ∧ 0 < Q Y ∧ (Q Y : ℝ) ≤ (N Y) ^ (1 / 8 : ℝ) ∧
      lambda Y ≤ 2 * Real.log (Real.log (N Y)) ∧
      ((candidates C Y).card : ℝ) ≤ lambda Y ^ 3 ∧
      (∀ t ∈ candidates C Y, ∀ u ∈ candidates C Y,
        |(t : ℝ) - u| < lambda Y ^ 12) ∧
      (∀ p ∈ meanPrimes Y, p.Prime ∧ lambda Y ^ 12 < (p : ℝ) ∧
        (p : ℝ) ≤ (N Y) ^ ((lambda Y ^ 4)⁻¹) ∧ p.Coprime (Q Y)) := by
  obtain ⟨YP, _hYP, hParam⟩ := LambertDigits.Arithmetic.Model.PaperParameter.lemma26_parameter_threshold
  have hready : ∀ᶠ Y : ℝ in atTop,
      1 < lambda Y ∧ 0 < Q Y ∧ (Q Y : ℝ) ≤ (N Y) ^ (1 / 8 : ℝ) ∧
      lambda Y ≤ 2 * Real.log (Real.log (N Y)) ∧
      ((candidates C Y).card : ℝ) ≤ lambda Y ^ 3 ∧
      (∀ t ∈ candidates C Y, ∀ u ∈ candidates C Y,
        |(t : ℝ) - u| < lambda Y ^ 12) ∧
      (∀ p ∈ meanPrimes Y, p.Prime ∧ lambda Y ^ 12 < (p : ℝ) ∧
        (p : ℝ) ≤ (N Y) ^ ((lambda Y ^ 4)⁻¹) ∧ p.Coprime (Q Y)) := by
    filter_upwards [eventually_ge_atTop YP, eventually_candidates_bounds C,
      eventually_candidates_diameter C] with Y hYP hT hdiam
    obtain ⟨hlam, hQ, hQN, hlog, _holdT, _holdDiam, hP⟩ := hParam Y hYP
    exact ⟨hlam, hQ, hQN, hlog, hT.1,
      fun _ ht _ hu => (candidates_distance_le C Y ht hu).trans_lt hdiam, hP⟩
  obtain ⟨Y1, hY1⟩ := eventually_atTop.mp hready
  exact ⟨max 1 Y1, le_max_left _ _, fun Y hY => hY1 Y ((le_max_right _ _).trans hY)⟩

#print axioms eventually_candidates_bounds
#print axioms eventually_candidates_diameter
#print axioms lemma26_parameter_threshold

end LambertDigits.Additive.Model.TameParameters
