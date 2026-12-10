module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! # The quantitative three-four-one kernel -/

public section

set_option autoImplicit false

noncomputable section
open Set Complex
open scoped Topology

namespace LambertDigits.Primes.SiegelWalfisz

/-- The quantitative derivative trick, already with denominators removed.
The input inequality `u^3 ≤ 8 M ‖F u‖^4` is three-four-one after the
elementary principal-character estimate. -/
theorem three_four_one_norm_lower_bound
    (F : ℝ → ℂ) {D M : ℝ} (hD : 1 ≤ D) (hM : 1 ≤ M)
    (hLip : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1,
      ‖F u - F v‖ ≤ D * |u - v|)
    (hProd : ∀ u : ℝ, 0 < u → u ≤ 1 →
      u ^ (3 : ℕ) ≤ 8 * M * ‖F u‖ ^ (4 : ℕ))
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    1 / (128 * D ^ (3 : ℕ) * M) ≤ ‖F u‖ := by
  have hDpos : 0 < D := zero_lt_one.trans_le hD
  have hMpos : 0 < M := zero_lt_one.trans_le hM
  let η : ℝ := 1 / (128 * D ^ (4 : ℕ) * M)
  have hηpos : 0 < η := by dsimp [η]; positivity
  have hDfour : (1 : ℝ) ≤ D ^ (4 : ℕ) := one_le_pow₀ hD
  have hηle : η ≤ 1 := by
    dsimp [η]
    apply (div_le_one (by positivity : 0 < 128 * D ^ (4 : ℕ) * M)).mpr
    have hmul : (1 : ℝ) ≤ D ^ (4 : ℕ) * M :=
      one_le_mul_of_one_le_of_one_le hDfour hM
    nlinarith
  have hηmem : η ∈ Set.Icc (0 : ℝ) 1 := ⟨hηpos.le, hηle⟩
  have hηid : 8 * M * (2 * D * η) ^ (4 : ℕ) = η ^ (3 : ℕ) := by
    dsimp [η]
    field_simp [hDpos.ne', hMpos.ne']
    <;> ring
  have hlarge : ∀ v : ℝ, v ∈ Set.Icc (0 : ℝ) 1 → η ≤ v →
      2 * D * η ≤ ‖F v‖ := by
    intro v hv hηv
    have hvpos : 0 < v := hηpos.trans_le hηv
    have hcube : η ^ (3 : ℕ) ≤ v ^ (3 : ℕ) :=
      pow_le_pow_left₀ hηpos.le hηv 3
    have hscaled : 8 * M * (2 * D * η) ^ (4 : ℕ) ≤
        8 * M * ‖F v‖ ^ (4 : ℕ) := by
      rw [hηid]
      exact hcube.trans (hProd v hvpos hv.2)
    have hfour : (2 * D * η) ^ (4 : ℕ) ≤ ‖F v‖ ^ (4 : ℕ) :=
      (mul_le_mul_iff_right₀ (by positivity : 0 < 8 * M)).mp hscaled
    by_contra hnot
    have hlt : ‖F v‖ < 2 * D * η := lt_of_not_ge hnot
    have hpowlt := pow_lt_pow_left₀ hlt (norm_nonneg (F v))
      (by decide : (4 : ℕ) ≠ 0)
    exact (not_lt_of_ge hfour) hpowlt
  have hlower : D * η ≤ ‖F u‖ := by
    rcases le_total η u with hηu | huη
    · have hh := hlarge u hu hηu
      have hnonneg : 0 ≤ D * η := by positivity
      linarith
    · have href := hlarge η hηmem le_rfl
      have hdiff := hLip u hu η hηmem
      rw [abs_of_nonpos (sub_nonpos.mpr huη)] at hdiff
      have htri : ‖F η‖ ≤ ‖F u‖ + ‖F u - F η‖ := by
        calc
          ‖F η‖ = ‖F u - (F u - F η)‖ := by congr 1; ring
          _ ≤ ‖F u‖ + ‖F u - F η‖ := norm_sub_le _ _
      have hDu : 0 ≤ D * u := mul_nonneg hDpos.le hu.1
      nlinarith
  have hηlower : D * η = 1 / (128 * D ^ (3 : ℕ) * M) := by
    dsimp [η]
    field_simp [hDpos.ne', hMpos.ne']
    <;> ring
  simpa only [hηlower] using hlower

/-- The quotient conclusion uses only the numerator upper bound. -/
theorem three_four_one_quotient_bound
    (F : ℝ → ℂ) {D M : ℝ} (hD : 1 ≤ D) (hM : 1 ≤ M)
    (hLip : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1,
      ‖F u - F v‖ ≤ D * |u - v|)
    (hProd : ∀ u : ℝ, 0 < u → u ≤ 1 →
      u ^ (3 : ℕ) ≤ 8 * M * ‖F u‖ ^ (4 : ℕ))
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) {z : ℂ} (hz : ‖z‖ ≤ D) :
    ‖z / F u‖ ≤ 128 * D ^ (4 : ℕ) * M := by
  have hDpos : 0 < D := zero_lt_one.trans_le hD
  have hMpos : 0 < M := zero_lt_one.trans_le hM
  have hlo := three_four_one_norm_lower_bound F hD hM hLip hProd hu
  have hlopos : 0 < 1 / (128 * D ^ (3 : ℕ) * M) := by positivity
  rw [Complex.norm_div]
  calc
    ‖z‖ / ‖F u‖ ≤ D / ‖F u‖ :=
      div_le_div_of_nonneg_right hz (norm_nonneg _)
    _ ≤ D / (1 / (128 * D ^ (3 : ℕ) * M)) :=
      div_le_div_of_nonneg_left hDpos.le hlopos hlo
    _ = 128 * D ^ (4 : ℕ) * M := by
      field_simp [hDpos.ne', hMpos.ne']
      <;> ring

end LambertDigits.Primes.SiegelWalfisz

#print axioms LambertDigits.Primes.SiegelWalfisz.three_four_one_norm_lower_bound
#print axioms LambertDigits.Primes.SiegelWalfisz.three_four_one_quotient_bound
