import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.SmallHeightMaximal
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Vanishing of the actual maximal height error at the quarter-power threshold

An arbitrary polynomial-sized shift window is allowed. The residue modulus,
small-prime cutoff and caps may all vary with the external parameter.
-/

namespace LambertDigits.Digits.Foundation.Resonant

open Finset Filter
open scoped Topology Classical

noncomputable section

theorem polynomial_quarter_height_decay (k : ℕ) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun x : ℝ => x ^ k * Real.exp (9 - s * x ^ (1 / 4 : ℝ)))
      atTop (𝓝 0) := by
  have hbase := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (4 * (k : ℝ)) s hs
  have hquarter := tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)
  have hh := (hbase.comp hquarter).const_mul (Real.exp 9)
  simp only [mul_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  have hp : (x ^ (1 / 4 : ℝ)) ^ (4 * (k : ℝ)) = x ^ k := by
    rw [← Real.rpow_mul hx, show (1 / 4 : ℝ) * (4 * (k : ℝ)) = (k : ℝ) by ring,
      Real.rpow_natCast]
  simp only [Function.comp_apply]
  rw [hp, Real.exp_sub, neg_mul, Real.exp_neg]
  ring

theorem cappedSmallHeight_maximal_mass_tendsto_zero (G : ℕ → ℕ) (c K : ℕ)
    (hc : 1 ≤ c) (hG : ∀ v, 2 ≤ v → G v ≤ c ^ (K * v))
    {s : ℝ} (hs : 0 < s) (hsmall : Real.exp (s * K) ≤ 3 / 2)
    (T Q : ℕ → ℕ) (e : ℕ → ℕ → ℕ) (J : ℕ → Finset ℕ) (lam : ℕ → ℝ)
    (hlam : Tendsto lam atTop atTop)
    (hQpos : ∀ n, 0 < Q n) (hQ : ∀ n, SmallPrimeModulus (T n) (e n) (Q n))
    (C : ℝ) (k : ℕ) (hsize : ∀ᶠ n in atTop, ((J n).card : ℝ) ≤ C * (lam n) ^ k) :
    Tendsto (fun n => (1 / (Q n : ℝ)) *
      (((range (Q n)).filter (fun a => ∃ j ∈ J n,
        (lam n) ^ (1 / 4 : ℝ) <
          (cappedSmallHeight G c (T n) (e n) (a + j) : ℝ))).card : ℝ)) atTop (𝓝 0) := by
  have hlim := ((polynomial_quarter_height_decay k hs).comp hlam).const_mul C
  simp only [mul_zero] at hlim
  apply squeeze_zero' (Eventually.of_forall (fun n => by positivity)) _ hlim
  filter_upwards [hsize] with n hn
  have hm := cappedSmallHeight_maximal_bad_le_exp G c K hc hG hs hsmall
    (hQpos n) (hQ n) (J n) ((lam n) ^ (1 / 4 : ℝ))
  calc
    _ ≤ ((J n).card : ℝ) * Real.exp (9 - s * (lam n) ^ (1 / 4 : ℝ)) := hm
    _ ≤ (C * (lam n) ^ k) * Real.exp (9 - s * (lam n) ^ (1 / 4 : ℝ)) :=
      mul_le_mul_of_nonneg_right hn (Real.exp_pos _).le
    _ = _ := by simp only [Function.comp_apply]; ring

end
end LambertDigits.Digits.Foundation.Resonant
