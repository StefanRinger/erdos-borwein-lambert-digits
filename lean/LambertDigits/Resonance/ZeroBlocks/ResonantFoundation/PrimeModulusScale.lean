import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.SmallHeightWeights
import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.FarTailCutoff
import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.AHeightScale

/-!
# An actual cubic-cutoff CRT modulus is subpolynomial

The small primes and their exponent cap are explicitly chosen.  The
product defining Q is bounded directly; Q=N^o(1) is a conclusion, not an
analytic input.  The deliberately coarse polynomial logarithmic bound
avoids any prime number theorem or Chebyshev estimate.
-/

open Finset Filter
open scoped Topology Classical

namespace LambertDigits.Digits.Foundation.Resonant

noncomputable section

def cubicSmallCutoff (N : ℕ) : ℕ := ⌈(farTailLogScale N) ^ 3⌉₊

def linearSmallCap (N : ℕ) : ℕ := ⌈farTailLogScale N⌉₊ + 3

def cubicPrimeModulus (N : ℕ) : ℕ :=
  smallHeightModulus (cubicSmallCutoff N) (linearSmallCap N)

theorem smallHeightModulus_pos (T E : ℕ) : 0 < smallHeightModulus T E := by
  exact prod_pos fun p hp => pow_pos (mem_smallPrimeWindow.mp hp).1.pos _

theorem cubicPrimeModulus_pos (N : ℕ) : 0 < cubicPrimeModulus N :=
  smallHeightModulus_pos _ _

theorem cubicPrimeModulus_spec (N : ℕ) :
    SmallPrimeModulus (cubicSmallCutoff N) (fun _ => linearSmallCap N) (cubicPrimeModulus N) :=
  smallHeightModulus_spec _ (by unfold linearSmallCap; omega)

theorem smallHeightModulus_le (T E : ℕ) :
    smallHeightModulus T E ≤ (max 2 T) ^ (E * T) := by
  unfold smallHeightModulus
  calc
    _ ≤ ∏ _p ∈ smallPrimeWindow T, (max 2 T) ^ E :=
      prod_le_prod' fun p hp => Nat.pow_le_pow_left
        ((mem_smallPrimeWindow.mp hp).2.trans (le_max_right _ _)) _
    _ = (max 2 T) ^ (E * (smallPrimeWindow T).card) := by rw [prod_const, ← pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right (by omega)
      (Nat.mul_le_mul_left E (smallPrimeWindow_card_le T))

theorem log_smallHeightModulus_le (T E : ℕ) :
    Real.log (smallHeightModulus T E : ℝ) ≤
      (E : ℝ) * T * (max 2 T : ℕ) := by
  have hQ : (0 : ℝ) < smallHeightModulus T E := by exact_mod_cast smallHeightModulus_pos T E
  have hbase : (0 : ℝ) < (max 2 T : ℕ) := by exact_mod_cast (show 0 < max 2 T by omega)
  have hbound : (smallHeightModulus T E : ℝ) ≤ ((max 2 T : ℕ) : ℝ) ^ (E * T) := by
    exact_mod_cast smallHeightModulus_le T E
  calc
    _ ≤ Real.log (((max 2 T : ℕ) : ℝ) ^ (E * T)) := Real.log_le_log hQ hbound
    _ = (E : ℝ) * T * Real.log ((max 2 T : ℕ) : ℝ) := by rw [Real.log_pow]; push_cast; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.log_le_self hbase.le) (by positivity)

theorem cubic_cutoff_scale_bounds {x : ℝ} (hx : 1 ≤ x) :
    (⌈x ^ 3⌉₊ : ℝ) ≤ 2 * x ^ 3 ∧
    ((⌈x⌉₊ + 3 : ℕ) : ℝ) ≤ 5 * x ∧
    ((max 2 ⌈x ^ 3⌉₊ : ℕ) : ℝ) ≤ 2 * x ^ 3 := by
  have hx0 : 0 ≤ x := by linarith
  have hx3 : 1 ≤ x ^ 3 := one_le_pow₀ hx
  have ht := (Nat.ceil_lt_add_one (pow_nonneg hx0 3)).le
  have he := (Nat.ceil_lt_add_one hx0).le
  have hT : (⌈x ^ 3⌉₊ : ℝ) ≤ 2 * x ^ 3 := by linarith
  refine ⟨hT, ?_, ?_⟩
  · push_cast
    linarith
  · rw [Nat.cast_max]
    exact max_le (by norm_num; linarith) hT

theorem log_cubicPrimeModulus_le {N : ℕ} (hN : 1 ≤ farTailLogScale N) :
    Real.log (cubicPrimeModulus N : ℝ) ≤ 20 * (farTailLogScale N) ^ 7 := by
  have hb := log_smallHeightModulus_le (cubicSmallCutoff N) (linearSmallCap N)
  obtain ⟨hT, hE, hbase⟩ := cubic_cutoff_scale_bounds hN
  change Real.log (cubicPrimeModulus N : ℝ) ≤ _ at hb
  calc
    _ ≤ (linearSmallCap N : ℝ) * cubicSmallCutoff N * (max 2 (cubicSmallCutoff N) : ℕ) := hb
    _ ≤ (5 * farTailLogScale N) * (2 * (farTailLogScale N) ^ 3) *
        (2 * (farTailLogScale N) ^ 3) :=
      mul_le_mul (mul_le_mul hE hT (Nat.cast_nonneg _) (by positivity)) hbase
        (Nat.cast_nonneg _) (by positivity)
    _ = _ := by ring

theorem exp_farTailLogScale_le {N : ℕ} (hN : 0 < N) :
    Real.exp (farTailLogScale N) ≤ 1 + Real.log 3 + Real.log (N : ℝ) := by
  rw [exp_farTailLogScale]
  have harg : ((2 * N + 1 : ℕ) : ℝ) ≤ 3 * (N : ℝ) := by exact_mod_cast (by omega : 2 * N + 1 ≤ 3 * N)
  have hp : (0 : ℝ) < ((2 * N + 1 : ℕ) : ℝ) := by positivity
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hl := Real.log_le_log hp harg
  rw [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) hNr.ne'] at hl
  linarith

theorem exp_farTailLogScale_le_two_log_eventually :
    ∀ᶠ N : ℕ in atTop, Real.exp (farTailLogScale N) ≤ 2 * Real.log (N : ℝ) := by
  have hl : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hl.eventually_ge_atTop (1 + Real.log 3), eventually_ge_atTop 1] with N hlog hN
  have hh := exp_farTailLogScale_le (show 0 < N by omega)
  linarith

theorem log_cubicPrimeModulus_div_log_tendsto_zero :
    Tendsto (fun N : ℕ => Real.log (cubicPrimeModulus N : ℝ) / Real.log (N : ℝ))
      atTop (𝓝 0) := by
  have hp : Tendsto (fun x : ℝ => x ^ (7 : ℕ) * Real.exp (-x)) atTop (𝓝 0) := by
    simpa only [Real.rpow_natCast, neg_one_mul] using
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((7 : ℕ) : ℝ) 1 (by norm_num)
  have hlim := (hp.comp farTailLogScale_tendsto_atTop).const_mul 40
  simp only [mul_zero, Function.comp_apply] at hlim
  apply squeeze_zero' (Eventually.of_forall (fun N =>
    div_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _))) _ hlim
  filter_upwards [farTailLogScale_tendsto_atTop.eventually_ge_atTop 1,
    exp_farTailLogScale_le_two_log_eventually] with N hscale hexp
  have hlog : 0 < Real.log (N : ℝ) := by linarith [Real.exp_pos (farTailLogScale N)]
  have hq := log_cubicPrimeModulus_le hscale
  calc
    _ ≤ (20 * (farTailLogScale N) ^ 7) / Real.log (N : ℝ) :=
      div_le_div_of_nonneg_right hq hlog.le
    _ ≤ (20 * (farTailLogScale N) ^ 7) / (Real.exp (farTailLogScale N) / 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    _ = 40 * ((farTailLogScale N) ^ 7 * Real.exp (-farTailLogScale N)) := by
      rw [Real.exp_neg]
      ring

theorem cubicPrimeModulus_le_rpow_eventually {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (cubicPrimeModulus N : ℝ) ≤ (N : ℝ) ^ ε := by
  have hsmall := log_cubicPrimeModulus_div_log_tendsto_zero.eventually
    (gt_mem_nhds hε)
  filter_upwards [hsmall, eventually_ge_atTop 2] with N hn hN
  have hNr : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hlog := Real.log_pos hNr
  have hb := (div_lt_iff₀ hlog).mp hn
  have hQ : (0 : ℝ) < cubicPrimeModulus N := by exact_mod_cast cubicPrimeModulus_pos N
  calc
    _ = Real.exp (Real.log (cubicPrimeModulus N : ℝ)) := (Real.exp_log hQ).symm
    _ ≤ Real.exp (ε * Real.log (N : ℝ)) := Real.exp_le_exp.mpr hb.le
    _ = _ := by rw [Real.rpow_def_of_pos (by linarith : (0 : ℝ) < N)]; congr 1; ring

theorem cubicPrimeModulus_div_rpow_tendsto_zero {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N : ℕ => (cubicPrimeModulus N : ℝ) / (N : ℝ) ^ ε) atTop (𝓝 0) := by
  have hlim := (tendsto_rpow_neg_atTop (by linarith : (0 : ℝ) < ε / 2)).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop)
  apply squeeze_zero' (Eventually.of_forall (fun N => by positivity)) _ hlim
  filter_upwards [cubicPrimeModulus_le_rpow_eventually (by linarith : 0 < ε / 2),
    eventually_ge_atTop 1] with N hQ hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  calc
    _ ≤ (N : ℝ) ^ (ε / 2) / (N : ℝ) ^ ε :=
      div_le_div_of_nonneg_right hQ (Real.rpow_nonneg hNr.le _)
    _ = (N : ℝ) ^ (-(ε / 2)) := by rw [← Real.rpow_sub hNr]; congr 1; ring

end
end LambertDigits.Digits.Foundation.Resonant
