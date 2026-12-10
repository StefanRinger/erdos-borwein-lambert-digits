

import LambertDigits.Foundations.Analytic.GeometricTailKernel

noncomputable section
open Finset Filter LambertDigits.Digits.Foundation.Resonant LambertDigits.Normality.Divergence
open scoped Classical BigOperators Topology

namespace LambertDigits.Foundations.Analytic

/-- Paper: transfer:geometric-tails (Lemma A.8), extension by zero at
nonpositive indices in the backward half of the sum. -/
def previousRealCoefficient (u : ℕ → ℝ) (m j : ℕ) : ℝ :=
  if j < m then u (m - j) else 0

/-- Paper: transfer:geometric-tails (Lemma A.8), the actual forward tail;
its summation threshold is strict and r,H are arbitrary real numbers. -/
def forwardGeometricTail (u : ℕ → ℝ) (b : ℝ) (m : ℕ) (r H : ℝ) : ℝ :=
  b ^ r * natTail (fun j : ℕ => |u (m + j)| / b ^ j) (⌊r + H⌋₊ + 1)

/-- Paper: transfer:geometric-tails (Lemma A.8), the actual backward
tail after extending u by zero at nonpositive indices. -/
def backwardGeometricTail (u : ℕ → ℝ) (ρ : ℝ) (m : ℕ) (H : ℝ) : ℝ :=
  natTail (fun j : ℕ => |previousRealCoefficient u m j| * ρ ^ j) (⌊H⌋₊ + 1)

/-- Paper: transfer:geometric-tails (Lemma A.8). The forward definition
is the displayed infinite sum with its literal b^(r-j) weights. -/
theorem forwardGeometricTail_eq_sum (u : ℕ → ℝ) {b r H : ℝ} (m : ℕ)
    (hb : 0 < b) (hrH : 0 ≤ r + H) :
    forwardGeometricTail u b m r H =
      ∑' j : ℕ, if r + H < (j : ℝ) then |u (m + j)| * b ^ (r - j) else 0 := by
  unfold forwardGeometricTail natTail
  rw [← tsum_mul_left]
  apply tsum_congr
  intro j
  have hcut : ⌊r + H⌋₊ + 1 ≤ j ↔ r + H < (j : ℝ) := by
    rw [Nat.add_one_le_iff, Nat.floor_lt hrH]
  by_cases hj : r + H < (j : ℝ)
  · simp only [if_pos hj, if_pos (hcut.mpr hj)]
    rw [Real.rpow_sub hb, Real.rpow_natCast]
    ring
  · simp [hj, hcut]

/-- Paper: transfer:geometric-tails (Lemma A.8), both natural directions
encode all integer shifts |j|≤N, without any restriction on their signs. -/
def localShiftMomentBound {Ω : Type*} (S : LambertDigits.Averages.Sample Ω)
    (u : ℕ → ℝ) (m : Ω → ℕ) (η A : ℝ) (N : ℕ) : Prop :=
  ∀ j : ℕ, j ≤ N →
    (∑ ω ∈ S.s, S.w ω * |u (m ω + j)| ^ η) ≤ A ∧
    (∑ ω ∈ S.s, S.w ω * |previousRealCoefficient u (m ω) j| ^ η) ≤ A

/-- Paper: transfer:geometric-tails (Lemma A.8), the entire forward
estimate for every law supported on 1≤m≤C₀N. No integer coefficient
restriction or stronger m≤N assumption occurs. -/
theorem forwardGeometricTailMoment {Ω : Type*} (S : LambertDigits.Averages.Sample Ω)
    (u : ℕ → ℝ) (m : Ω → ℕ) {b η C C₀ A r H : ℝ} (e N : ℕ)
    (hb : 1 < b) (hη : 0 < η) (hη1 : η ≤ 1) (hC : 0 ≤ C)
    (hC₀ : 0 ≤ C₀) (hA : 0 ≤ A) (hr : 0 ≤ r) (hH : 0 ≤ H)
    (hbound : ∀ n : ℕ, 0 < n → |u n| ≤ C * ((n : ℝ) + 1) ^ e)
    (hm : ∀ ω ∈ S.s, 1 ≤ m ω ∧ (m ω : ℝ) ≤ C₀ * N)
    (hmoment : localShiftMomentBound S u m η A N)
    (hrN : 2 * ⌈r⌉₊ ≤ N + 1) :
    (∑ ω ∈ S.s, S.w ω * (forwardGeometricTail u b (m ω) r H) ^ η) ≤
      A * (((b ^ η)⁻¹) ^ H / (1 - (b ^ η)⁻¹)) +
      ((C + 1) * (C₀ + 2) ^ e) *
        natTail (fun j : ℕ => ((j : ℝ) + 1) ^ e *
          (Real.sqrt ((b ^ η)⁻¹)) ^ j) (N + 1) := by
  have hb0 : 0 < b := by linarith
  have hγ : 1 < b ^ η := Real.one_lt_rpow hb hη
  have hγ0 : 0 < b ^ η := Real.rpow_pos_of_pos hb0 η
  have hq0 : 0 < (b ^ η)⁻¹ := inv_pos.mpr hγ0
  have hq1 : (b ^ η)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hγ
  let F : Ω → ℕ → ℝ := fun ω j => |u (m ω + j)| / b ^ j
  have hF0 : ∀ ω ∈ S.s, ∀ j, 0 ≤ F ω j := by
    intro ω _ j
    exact div_nonneg (abs_nonneg _) (pow_nonneg hb0.le _)
  have hform (ω : Ω) (j : ℕ) :
      (F ω j) ^ η = |u (m ω + j)| ^ η * ((b ^ η)⁻¹) ^ j := by
    dsimp [F]
    rw [div_nat_pow_rpow (abs_nonneg _) hb0.le j, div_eq_mul_inv, inv_pow]
  have hnear (j : ℕ) (hj : j < N + 1) :
      (∑ ω ∈ S.s, S.w ω * (F ω j) ^ η) ≤ A * ((b ^ η)⁻¹) ^ j := by
    simp_rw [hform, ← mul_assoc]
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (hmoment j (by omega)).1 (by positivity)
  have hfar : ∀ ω ∈ S.s, ∀ j : ℕ, N + 1 ≤ j →
      (F ω j) ^ η ≤ ((C + 1) * (C₀ + 2) ^ e) *
        ((j : ℝ) + 1) ^ e * ((b ^ η)⁻¹) ^ j := by
    intro ω hω j hj
    rw [hform]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact polynomialFarPositionBound u e hC hC₀ hη hη1 hbound
      (hm ω hω).2 (by omega) (by have := (hm ω hω).1; omega) le_rfl
  have hsplit := amplifiedWeightedNearFarTail S F e (N + 1) (⌊r + H⌋₊ + 1)
    hη hη1 hq0 hq1 hA (by positivity) hF0 hnear hfar
    (r := r) (H := H) (by
      have hh := Nat.lt_floor_add_one (r + H)
      exact_mod_cast hh.le) hrN
  have hexpand : (b ^ r) ^ η = (b ^ η) ^ r := by
    rw [← Real.rpow_mul hb0.le, ← Real.rpow_mul hb0.le]
    congr 1
    ring
  calc
    _ = (b ^ η) ^ r *
        (∑ ω ∈ S.s, S.w ω * (natTail (F ω) (⌊r + H⌋₊ + 1)) ^ η) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro ω hω
      unfold forwardGeometricTail
      rw [Real.mul_rpow (Real.rpow_nonneg hb0.le _) (natTail_nonneg (hF0 ω hω) _),
        hexpand]
      dsimp [F]
      ring
    _ ≤ _ := by simpa only [inv_inv] using hsplit

/-- Paper: transfer:geometric-tails (Lemma A.8), the entire backward
estimate. Terms beyond the moment window are controlled polynomially;
they are not dropped by an unsupported m≤N specialization. -/
theorem backwardGeometricTailMoment {Ω : Type*} (S : LambertDigits.Averages.Sample Ω)
    (u : ℕ → ℝ) (m : Ω → ℕ) {ρ η C C₀ A H : ℝ} (e N : ℕ)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hη : 0 < η) (hη1 : η ≤ 1)
    (hC : 0 ≤ C) (hC₀ : 0 ≤ C₀) (hA : 0 ≤ A) (hH : 0 ≤ H)
    (hbound : ∀ n : ℕ, 0 < n → |u n| ≤ C * ((n : ℝ) + 1) ^ e)
    (hm : ∀ ω ∈ S.s, 1 ≤ m ω ∧ (m ω : ℝ) ≤ C₀ * N)
    (hmoment : localShiftMomentBound S u m η A N) :
    (∑ ω ∈ S.s, S.w ω * (backwardGeometricTail u ρ (m ω) H) ^ η) ≤
      A * ((ρ ^ η) ^ H / (1 - ρ ^ η)) +
      ((C + 1) * (C₀ + 2) ^ e) *
        natTail (fun j : ℕ => ((j : ℝ) + 1) ^ e * (ρ ^ η) ^ j) (N + 1) := by
  have hq0 : 0 < ρ ^ η := Real.rpow_pos_of_pos hρ0 η
  have hq1 : ρ ^ η < 1 := Real.rpow_lt_one hρ0.le hρ1 hη
  let F : Ω → ℕ → ℝ := fun ω j => |previousRealCoefficient u (m ω) j| * ρ ^ j
  have hF0 : ∀ ω ∈ S.s, ∀ j, 0 ≤ F ω j := by
    intro ω _ j
    exact mul_nonneg (abs_nonneg _) (pow_nonneg hρ0.le _)
  have hform (ω : Ω) (j : ℕ) :
      (F ω j) ^ η = |previousRealCoefficient u (m ω) j| ^ η * (ρ ^ η) ^ j := by
    dsimp [F]
    rw [Real.mul_rpow (abs_nonneg _) (pow_nonneg hρ0.le _)]
    rw [← Real.rpow_natCast_mul hρ0.le j η, mul_comm (j : ℝ) η,
      Real.rpow_mul_natCast hρ0.le η j]
  have hnear (j : ℕ) (hj : j < N + 1) :
      (∑ ω ∈ S.s, S.w ω * (F ω j) ^ η) ≤ A * (ρ ^ η) ^ j := by
    simp_rw [hform, ← mul_assoc]
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (hmoment j (by omega)).2 (by positivity)
  have hfar : ∀ ω ∈ S.s, ∀ j : ℕ, N + 1 ≤ j →
      (F ω j) ^ η ≤ ((C + 1) * (C₀ + 2) ^ e) *
        ((j : ℝ) + 1) ^ e * (ρ ^ η) ^ j := by
    intro ω hω j hj
    rw [hform]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    by_cases hjm : j < m ω
    · rw [previousRealCoefficient, if_pos hjm]
      exact polynomialFarPositionBound u e hC hC₀ hη hη1 hbound
        (hm ω hω).2 (by omega) (Nat.sub_pos_of_lt hjm) (by omega)
    · simp only [previousRealCoefficient, if_neg hjm, abs_zero, Real.zero_rpow hη.ne']
      positivity
  have hsplit := weightedNearFarTail S F e (N + 1) (⌊H⌋₊ + 1)
    hη hη1 hq0 hq1 hA (by positivity) hF0 hnear hfar
  have hcut : H ≤ ((⌊H⌋₊ + 1 : ℕ) : ℝ) := by
    have hh := Nat.lt_floor_add_one H
    exact_mod_cast hh.le
  have hpow : (ρ ^ η) ^ (⌊H⌋₊ + 1) ≤ (ρ ^ η) ^ H := by
    simpa only [Real.rpow_natCast] using
      Real.rpow_le_rpow_of_exponent_ge hq0 hq1.le hcut
  exact hsplit.trans (add_le_add
    (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hpow (sub_nonneg.mpr hq1.le)) hA) le_rfl)

end LambertDigits.Foundations.Analytic

#check @LambertDigits.Foundations.Analytic.forwardGeometricTail_eq_sum
#print axioms LambertDigits.Foundations.Analytic.forwardGeometricTail_eq_sum
#check @LambertDigits.Foundations.Analytic.forwardGeometricTailMoment
#print axioms LambertDigits.Foundations.Analytic.forwardGeometricTailMoment
#check @LambertDigits.Foundations.Analytic.backwardGeometricTailMoment
#print axioms LambertDigits.Foundations.Analytic.backwardGeometricTailMoment
