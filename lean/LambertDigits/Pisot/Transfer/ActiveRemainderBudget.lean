import LambertDigits.Pisot.Transfer.ActiveRemainderScale

/-! # The actual active remainder moment with all scale conditions -/

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology

namespace LambertDigits.Pisot.Transfer
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport

def activeRemainderBudget (f : ℕ → ℤ) (C Y : ℝ) : ℝ :=
  C * (16 * activeNu f Y + 3 * LambertDigits.Foundations.Entropy.Remainder.mertensRemainderConstant + 2)

theorem active_nu_nonneg (f : ℕ → ℤ) (Y : ℝ) : 0 ≤ activeNu f Y :=
  Real.log_nonneg (by linarith [active_mass_ge_two f Y])

theorem active_remainder_budget_nonneg (f : ℕ → ℤ) {C Y : ℝ} (hC : 0 ≤ C) :
    0 ≤ activeRemainderBudget f C Y := by
  have hnu := active_nu_nonneg f Y
  have hB := LambertDigits.Foundations.Entropy.Remainder.mertens_remainder_constant_ge_one
  unfold activeRemainderBudget
  positivity

/-- The actual signed omitted-prime sum has a uniform O_C(1+ν) mean
on every original residue class and every bilateral read offset. -/
theorem eventually_active_remainder_mean {f : ℕ → ℤ} {C c : ℝ}
    (hC : 0 ≤ C) (hc : 0 < c)
    (hbound : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C)
    (hdiv : LambertDigits.Pisot.Geometry.ActivePrimeDivergence f) :
    ∀ᶠ Y : ℝ in atTop, ∀ s : Fin (LambertDigits.Foundations.Entropy.frameworkModulus (activeD f Y)),
      ∀ t ∈ activeShifts f c Y,
        classesMean (activeN f Y) (LambertDigits.Foundations.Entropy.frameworkModulus (activeD f Y)) s.val
          (fun n => |(activeRemainderSum f (activeD f Y) (activeFullWindow f Y)
            ((n : ℤ) + t) : ℝ)|) ≤ activeRemainderBudget f C Y := by
  filter_upwards [eventually_active_remainder_arguments hc hdiv,
    eventually_active_modulus_sqrt hdiv, eventually_four_active_modulus_le hdiv,
    (active_n_tendsto hdiv).eventually_ge_atTop 4,
    (active_window_upper_tendsto hdiv).eventually_ge_atTop 2,
    (active_nu_tendsto hdiv).eventually_ge_atTop 1]
    with Y hargs hQroot hQfour hN4 hcut2 hnu1 s t ht
  have hN0 : 0 < activeN f Y := by linarith
  have hQ : 0 < LambertDigits.Foundations.Entropy.frameworkModulus (activeD f Y) := LambertDigits.Foundations.Entropy.framework_modulus_pos _
  have hQ0 : (0 : ℝ) ≤ LambertDigits.Foundations.Entropy.frameworkModulus (activeD f Y) := Nat.cast_nonneg _
  have hQN : (LambertDigits.Foundations.Entropy.frameworkModulus (activeD f Y) : ℝ) ≤ activeN f Y := by linarith
  have hA1 : 1 ≤ activeMass f Y := by linarith [active_mass_ge_two f Y]
  have hA0 : 0 < activeMass f Y := by linarith
  have hL2 : 2 ≤ activeWindowLower f Y := by
    have hp := pow_le_pow_right₀ hA1 (by decide : 1 ≤ 12)
    exact (active_mass_ge_two f Y).trans (by
      simpa only [activeWindowLower, pow_one] using hp)
  have hu : 1 ≤ activeMass f Y ^ (4 : ℕ) := one_le_pow₀ hA1
  have hcut : 2 ≤ activeN f Y ^ (1 / (activeMass f Y ^ (4 : ℕ))) := by
    simpa only [activeWindowUpper, one_div] using hcut2
  have hwindow : ∀ p : ℕ, p.Prime → p ≤ activeRemainderX f Y →
      activeWindowLower f Y < (p : ℝ) →
      (p : ℝ) ≤ activeN f Y ^ (1 / (activeMass f Y ^ (4 : ℕ))) →
      p ∈ activeFullWindow f Y := by
    intro p hp _hpX hpL hpU
    exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨Nat.le_floor (by
      simpa only [activeWindowUpper, one_div] using hpU), hp⟩, hpL⟩
  have hmass := remainder_reciprocal_mass_without_cut_order (activeD f Y) (activeRemainderX f Y)
    (activeFullWindow f Y) (by linarith : 1 < activeN f Y) hu hL2 hcut
    (sqrt_ceil_three_le_self hN4) hwindow
  have hmean := real_signed_rest_mean_le hC hbound hQ hQN s t (activeFullWindow f Y)
    (fun p hp hpD _ _ => prime_coprime_framework_modulus hp hpD)
    (fun n hn => (hargs s t ht n hn).1) (fun n hn => (hargs s t ht n hn).2)
  have herr := real_probe_sqrt_error_le_one (by linarith : 1 ≤ activeN f Y) hQ hQroot s
  have hloglower : Real.log (Real.log (activeWindowLower f Y)) ≤ 12 * activeNu f Y := by
    rw [activeWindowLower, Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    exact Real.log_le_self (by change 0 ≤ 12 * activeNu f Y; positivity)
  have hlogu : Real.log (activeMass f Y ^ (4 : ℕ)) = 4 * activeNu f Y := by
    rw [Real.log_pow]
    rfl
  rw [hlogu] at hmass
  apply hmean.trans
  apply mul_le_mul_of_nonneg_left _ hC
  change _ ≤ 16 * activeNu f Y + 3 * LambertDigits.Foundations.Entropy.Remainder.mertensRemainderConstant + 2
  change 2 * (Nat.sqrt (activeRemainderX f Y) : ℝ) /
    (probe (activeN f Y) (LambertDigits.Foundations.Entropy.frameworkModulus (activeD f Y)) s).card ≤ 1 at herr
  linarith

/-- Uniform finite source sample; its mean is the original AP mean. -/
def activeAPSample (N : ℝ) (Q : ℕ) (s : Fin Q)
    (hS : (probe N Q s).Nonempty) : LambertDigits.Averages.Sample ℕ :=
  LambertDigits.Averages.Sample.uniformOn (probe N Q s) hS

theorem active_ap_sample_mean (N : ℝ) (Q : ℕ) (s : Fin Q)
    (hS : (probe N Q s).Nonempty) (g : ℕ → ℝ) :
    (activeAPSample N Q s hS).mean g = classesMean N Q s.val g := by
  unfold activeAPSample LambertDigits.Averages.Sample.mean LambertDigits.Averages.Sample.uniformOn classesMean
  rw [← mul_sum]
  change (1 / ((probe N Q s).card : ℝ)) * _ = _ / ((probe N Q s).card : ℝ)
  change (1 / ((probe N Q s).card : ℝ)) * (∑ n ∈ probe N Q s, g n) =
    (∑ n ∈ probe N Q s, g n) / ((probe N Q s).card : ℝ)
  ring

theorem active_remainder_coordinate_entropy {f : ℕ → ℤ} {C N : ℝ} {Q D : ℕ}
    (s : Fin Q) (inside : Finset ℕ) (t : ℤ) (hS : (probe N Q s).Nonempty)
    (hmean : classesMean N Q s.val
      (fun n => |(activeRemainderSum f D inside ((n : ℤ) + t) : ℝ)|) ≤ C) :
    (activeAPSample N Q s hS).H
      (fun n => activeRemainderSum f D inside ((n : ℤ) + t)) ≤ Real.logb 2 (1 + C) + 3 := by
  apply LambertDigits.Foundations.Entropy.entropy_E1_finite _ _ 0
  simpa only [Int.cast_zero, sub_zero, active_ap_sample_mean] using hmean

#print axioms eventually_active_remainder_mean
#print axioms active_remainder_coordinate_entropy

end LambertDigits.Pisot.Transfer
