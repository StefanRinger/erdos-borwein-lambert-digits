import LambertDigits.Rates.Parry.MatrixMixing
import LambertDigits.Rates.Parry.GibbsPaths

/-! # Gibbs and mixing constants from a positive matrix power -/

noncomputable section
open Finset Matrix
open scoped Classical
namespace LambertDigits.Pisot.Rates.Effective
open LambertDigits.Rates.Parry

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {P : Matrix ι ι ℝ} {π len : ι → ℝ} {m : ℕ} {v l d : ℝ}

/-- Taking the stationary convex combination preserves the entry bound. -/
theorem state_mass_ge (hπ : ∀ i, 0 < π i) (hs : ∑ i, π i = 1)
    (hstat : π ᵥ* P = π) (hentry : ∀ i j, 1 / v ≤ (P ^ m) i j) (j : ι) :
    1 / v ≤ π j := by
  have he : (∑ i, π i * (P ^ m) i j) = π j := congrFun (stationary_pow hstat m) j
  calc
    _ = ∑ i, π i * (1 / v) := by rw [← sum_mul, hs, one_mul]
    _ ≤ _ := (sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (hentry i j) (hπ i).le).trans_eq he

variable [Nonempty ι]

omit [DecidableEq ι] in
theorem gibbs_ge (hv : 0 < v) (hl : 0 < l) (hπ : ∀ i, 1 / v ≤ π i)
    (hlow : ∀ i, 1 / l ≤ len i) (hhigh : ∀ i, len i ≤ 1) :
    1 / (v * l) ≤ pathGibbsCoefficient π len := by
  have hden : 1 / v ≤ stationaryMinimum (fun i => π i / len i) := by
    apply (Finset.le_inf'_iff _ _).mpr
    intro i _
    apply (le_div_iff₀ ((one_div_pos.mpr hl).trans_le (hlow i))).mpr
    exact (mul_le_of_le_one_right (by positivity) (hhigh i)).trans (hπ i)
  have hlen : 1 / l ≤ stationaryMinimum len :=
    (Finset.le_inf'_iff _ _).mpr fun i _ => hlow i
  rw [← one_div_mul_one_div]
  exact mul_le_mul hden hlen (by positivity) (le_trans (by positivity) hden)

theorem minorization_ge (hv : 0 < v) (hπ : ∀ i, 0 < π i) (hs : ∑ i, π i = 1)
    (hentry : ∀ i j, 1 / v ≤ (P ^ m) i j) :
    1 / (2 * v) ≤ minorizationConstant P π m := by
  unfold minorizationConstant
  rw [show 1 / (2 * v) = 1 / v / 2 by ring]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply (Finset.le_inf'_iff _ _).mpr
  intro ij _
  have hu : π ij.2 ≤ 1 := by
    rw [← hs]
    exact single_le_sum (fun i _ => (hπ i).le) (mem_univ _)
  apply (le_div_iff₀ (hπ ij.2)).mpr
  exact (mul_le_of_le_one_right (by positivity) hu).trans (hentry _ _)

theorem mixing_constant_le (hP : P ∈ rowStochastic ℝ ι) (hv : 0 < v)
    (hπ : ∀ i, 0 < π i) (hs : ∑ i, π i = 1) (hmass : ∀ i, 1 / v ≤ π i) (m : ℕ) :
    mixingConstant P π m ≤ 2 * v := by
  have hmin : 1 / v ≤ stationaryMinimum π :=
    (Finset.le_inf'_iff _ _).mpr fun i _ => hmass i
  have hq : 1 / 2 ≤ 1 - minorizationConstant P π m := by
    linarith [minorizationConstant_le_half hP hπ hs m]
  calc
    _ ≤ 1 / (1 / 2 * (1 / v)) := one_div_le_one_div_of_le (by positivity)
      (mul_le_mul hq hmin (by positivity) (le_trans (by norm_num) hq))
    _ = _ := by field_simp

theorem rate_range (hd : 1 ≤ d) (hv : 1 ≤ v) :
    0 < 1 - 1 / (2 * d * v) ∧ 1 - 1 / (2 * d * v) < 1 := by
  have h : 1 < 2 * d * v := by nlinarith
  have hp := zero_lt_one.trans h
  exact ⟨sub_pos.mpr ((div_lt_iff₀ hp).mpr (by simpa using h)), sub_lt_self _ (one_div_pos.mpr hp)⟩

/-- Bernoulli's inequality removes the real root in the rate. -/
theorem mixing_rate_le (hP : P ∈ rowStochastic ℝ ι) (hv : 1 ≤ v)
    (hπ : ∀ i, 0 < π i) (hs : ∑ i, π i = 1)
    (hm : 1 ≤ m) (hd : (m : ℝ) ≤ d) (hentry : ∀ i j, 1 / v ≤ (P ^ m) i j) :
    mixingRate P π m ≤ 1 - 1 / (2 * d * v) := by
  have hm1 : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have hθ := (rate_range (hm1.trans hd) hv).1
  have hv0 := zero_lt_one.trans_le hv
  have hd0 := zero_lt_one.trans_le (hm1.trans hd)
  have hm0 := zero_lt_one.trans_le hm1
  have hq : 0 ≤ 1 - minorizationConstant P π m := by
    linarith [minorizationConstant_le_half hP hπ hs m]
  have hδ : (m : ℝ) * (1 / (2 * d * v)) ≤ 1 / (2 * v) := by
    calc
      _ ≤ d * (1 / (2 * d * v)) := mul_le_mul_of_nonneg_right hd (by positivity)
      _ = _ := by field_simp
  apply le_of_pow_le_pow_left₀ (show m ≠ 0 by omega) hθ.le
  rw [mixingRate, root_rate_pow hq, div_self hm0.ne', Real.rpow_one]
  have h := one_add_mul_le_pow (show -2 ≤ -(1 / (2 * d * v)) by linarith) m
  rw [← sub_eq_add_neg] at h
  linarith [minorization_ge hv0 hπ hs hentry]

end LambertDigits.Pisot.Rates.Effective
