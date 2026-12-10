import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.ProfileFarTail
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# An explicit logarithmic cutoff for the actual general-profile far tail

The cutoff is ceil((3/log(B^eta))*log(1+log(2N+1))). Its exceptional
dyadic proportion tends to zero for every fixed positive threshold. The
fractional profile mean is instantiated internally by `ProfileFarTail`.
-/

namespace LambertDigits.Digits.Foundation.Resonant

open Finset Filter
open scoped Topology Classical

noncomputable section

def farTailLogScale (N : ℕ) : ℝ := Real.log (1 + Real.log ((2 * N + 1 : ℕ) : ℝ))

def logarithmicTailCutoff (b : ℝ) (N : ℕ) : ℕ :=
  ⌈(3 / Real.log b) * farTailLogScale N⌉₊

theorem farTailLogScale_nonneg (N : ℕ) : 0 ≤ farTailLogScale N := by
  apply Real.log_nonneg
  have harg : (1 : ℝ) ≤ ((2 * N + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * N + 1)
  have hl := Real.log_nonneg harg
  linarith

theorem exp_farTailLogScale (N : ℕ) :
    Real.exp (farTailLogScale N) = 1 + Real.log ((2 * N + 1 : ℕ) : ℝ) := by
  apply Real.exp_log
  have harg : (1 : ℝ) ≤ ((2 * N + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * N + 1)
  have hl := Real.log_nonneg harg
  linarith

theorem farTailLogScale_tendsto_atTop : Tendsto farTailLogScale atTop atTop := by
  have harg : Tendsto (fun N : ℕ => ((2 * N + 1 : ℕ) : ℝ)) atTop atTop := by
    apply tendsto_atTop_mono (f := fun N : ℕ => (N : ℝ)) _ tendsto_natCast_atTop_atTop
    intro N
    exact_mod_cast (by omega : N ≤ 2 * N + 1)
  have hlog := Real.tendsto_log_atTop.comp harg
  have hplus : Tendsto (fun N : ℕ => 1 + Real.log ((2 * N + 1 : ℕ) : ℝ)) atTop atTop := by
    apply tendsto_atTop_mono (f := fun N : ℕ => Real.log ((2 * N + 1 : ℕ) : ℝ)) _ hlog
    intro N
    linarith
  exact Real.tendsto_log_atTop.comp hplus

theorem ceil_cutoff_exponential_bound {b x : ℝ} (hb : 1 < b) (hx : 1 ≤ x) :
    Real.exp x * (((⌈(3 / Real.log b) * x⌉₊ + 2 : ℕ) : ℝ) ^ 2) /
      b ^ ⌈(3 / Real.log b) * x⌉₊ ≤
        (3 / Real.log b + 3) ^ 2 * (x ^ 2 * Real.exp (-2 * x)) := by
  let K := 3 / Real.log b
  let J : ℕ := ⌈K * x⌉₊
  have hlog : 0 < Real.log b := Real.log_pos hb
  have hK : 0 < K := div_pos (by norm_num) hlog
  have hceil := Nat.ceil_lt_add_one (show 0 ≤ K * x by positivity)
  have htop : ((J + 2 : ℕ) : ℝ) ≤ (K + 3) * x := by
    dsimp [J]
    push_cast
    nlinarith
  have hsq : (((J + 2 : ℕ) : ℝ) ^ 2) ≤ (K + 3) ^ 2 * x ^ 2 := by
    have hh := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ ((J + 2 : ℕ) : ℝ)) htop 2
    simpa only [mul_pow] using hh
  have hlower : 3 * x ≤ Real.log b * (J : ℝ) := by
    have hh := mul_le_mul_of_nonneg_left (Nat.le_ceil (K * x)) hlog.le
    have hKlog : Real.log b * K = 3 := by dsimp [K]; field_simp
    simpa only [← mul_assoc, hKlog] using hh
  have hden : Real.exp (3 * x) ≤ b ^ J := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith : 0 < b)]
    exact Real.exp_le_exp.mpr hlower
  change Real.exp x * (((J + 2 : ℕ) : ℝ) ^ 2) / b ^ J ≤
    (K + 3) ^ 2 * (x ^ 2 * Real.exp (-2 * x))
  calc
    _ ≤ (Real.exp x * ((K + 3) ^ 2 * x ^ 2)) / b ^ J :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (Real.exp_pos _).le)
        (pow_nonneg (by linarith) _)
    _ ≤ (Real.exp x * ((K + 3) ^ 2 * x ^ 2)) / Real.exp (3 * x) :=
      div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _) hden
    _ = ((K + 3) ^ 2 * x ^ 2) * (Real.exp x / Real.exp (3 * x)) := by ring
    _ = (K + 3) ^ 2 * (x ^ 2 * Real.exp (-2 * x)) := by
      rw [← Real.exp_sub, show x - 3 * x = -2 * x by ring]
      ring

def logarithmicTailFactor (b : ℝ) (N : ℕ) : ℝ :=
  (1 + Real.log ((2 * N + 1 : ℕ) : ℝ)) *
    (((logarithmicTailCutoff b N + 2 : ℕ) : ℝ) ^ 2) /
      b ^ logarithmicTailCutoff b N

theorem logarithmicTailFactor_nonneg {b : ℝ} (hb : 0 ≤ b) (N : ℕ) :
    0 ≤ logarithmicTailFactor b N := by
  unfold logarithmicTailFactor
  rw [← exp_farTailLogScale]
  positivity

theorem logarithmicTailFactor_tendsto_zero {b : ℝ} (hb : 1 < b) :
    Tendsto (logarithmicTailFactor b) atTop (𝓝 0) := by
  have hp : Tendsto (fun x : ℝ => x ^ (2 : ℕ) * Real.exp (-2 * x)) atTop (𝓝 0) := by
    simpa only [Real.rpow_natCast] using
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((2 : ℕ) : ℝ) 2 (by norm_num)
  have hlim := (hp.comp farTailLogScale_tendsto_atTop).const_mul ((3 / Real.log b + 3) ^ 2)
  simp only [mul_zero] at hlim
  apply squeeze_zero' (Eventually.of_forall (fun N => logarithmicTailFactor_nonneg (by linarith) N)) _ hlim
  filter_upwards [farTailLogScale_tendsto_atTop.eventually_ge_atTop 1] with N hN
  simpa only [logarithmicTailFactor, logarithmicTailCutoff, Function.comp_apply,
    exp_farTailLogScale] using ceil_cutoff_exponential_bound hb hN

theorem profile_farTail_exception_logarithmic_tendsto_zero (G : ℕ → ℕ) (hG0 : G 0 = 1)
    {η C A δ : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hG1 : (G 1 : ℝ) ^ η ≤ 2) (hsmallA : A ^ η ≤ 3 / 2)
    (hgrowth : ∀ v, 2 ≤ v → (G v : ℝ) ≤ C * A ^ v)
    {B : ℕ} (hB : 2 ≤ B) (hδ : 0 < δ) :
    Tendsto (fun N : ℕ => (((Ioc N (2 * N)).filter (fun n =>
      δ < aSeriesFarTail (profileProduct G) B n
        (logarithmicTailCutoff ((B : ℝ) ^ η) N))).card : ℝ) / N) atTop (𝓝 0) := by
  have hb : (1 : ℝ) < (B : ℝ) ^ η := Real.one_lt_rpow
    (by exact_mod_cast (by omega : 1 < B)) hη
  let K := 3 * Real.exp (9 * C ^ η) * polynomialGeometricConstant ((B : ℝ) ^ η) 2 / δ ^ η
  have hlim := (logarithmicTailFactor_tendsto_zero hb).const_mul K
  simp only [mul_zero] at hlim
  apply squeeze_zero' (Eventually.of_forall (fun N => by positivity)) _ hlim
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  have hh := profile_farTail_exception_fraction_le G hG0 hη hη1 hC hA hG1 hsmallA
    hgrowth hB hN hδ (logarithmicTailCutoff ((B : ℝ) ^ η) N)
  apply hh.trans_eq
  dsimp [K, logarithmicTailFactor]
  ring

end
end LambertDigits.Digits.Foundation.Resonant
