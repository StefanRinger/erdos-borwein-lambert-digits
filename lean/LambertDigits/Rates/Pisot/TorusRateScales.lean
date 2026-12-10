import LambertDigits.Rates.Pisot.ShortWindowTV
import LambertDigits.Rates.Pisot.CutoffTail

/-! # The literal past and future windows for the optimized torus rate -/
noncomputable section
open Filter Real LambertDigits.Rates.Arithmetic
open scoped Classical Topology
namespace LambertDigits.Rates.Pisot
variable {a : ℕ}

/-- One logarithmic constant controls both the expanding and stable tails. -/
theorem exists_torus_cutoff_constant {β ρ : ℝ} (hβ : 1<β)
    (hρ : 0<ρ) (hρ1 : ρ<1) :
    ∃ K : ℝ,0<K ∧ 1≤K*log β ∧ 1≤K*log (1/ρ) := by
  have hlβ:=log_pos hβ
  have hlρ : 0<log (1/ρ) := by
    rw [one_div,log_inv]
    linarith [log_neg hρ hρ1]
  refine ⟨1+1/log β+1/log (1/ρ),by positivity,?_,?_⟩
  · apply (div_le_iff₀ hlβ).mp
    have hh : 0≤1/log (1/ρ) := by positivity
    linarith
  · apply (div_le_iff₀ hlρ).mp
    have hh : 0≤1/log β := by positivity
    linarith

/-- At the literal ceiling window, both geometric tails are at most `1/ν`. -/
theorem torus_cutoff_tails {β ρ K ν : ℝ} (hβ : 1<β)
    (hρ : 0<ρ) (hρ1 : ρ<1) (hKβ : 1≤K*log β)
    (hKρ : 1≤K*log (1/ρ)) (hν : 1≤ν) :
    ρ^(pisotWordCutoff K ν)≤1/ν ∧ 1/β^(pisotWordCutoff K ν)≤1/ν := by
  refine ⟨?_,pisotWordCutoff_power_bound hβ hKβ hν⟩
  have hi : 1<1/ρ := (one_lt_div hρ).mpr hρ1
  have hh:=pisotWordCutoff_power_bound hi hKρ hν
  simpa only [one_div,inv_pow,inv_inv] using hh

/-- The two-sided window fits in one slightly larger logarithmic cutoff. -/
theorem torus_double_cutoff_le {K ν : ℝ} (hK : 0<K) (hν : exp 1≤ν) :
    pisotWordCutoff K ν+pisotWordCutoff K ν≤pisotWordCutoff (2*K+2) ν := by
  have hh:=(pisotWordCutoff_bounds hK hν).2
  have hc:=Nat.le_ceil ((2*K+2)*log ν)
  have hs : ((pisotWordCutoff K ν+pisotWordCutoff K ν:ℕ):ℝ)≤
      (pisotWordCutoff (2*K+2) ν:ℝ) := by
    change _≤(⌈(2*K+2)*log ν⌉₊:ℝ)
    push_cast
    nlinarith only [hh,hc]
  exact_mod_cast hs

/-- The true logarithmic window is shorter than the retained arithmetic name. -/
theorem torus_cutoff_le_ell_eventually (d : LambertDigits.Normality.Divergence.MStarDataDiv a)
    {K : ℝ} (hK : 0<K) :
    ∀ᶠ Y in atTop,pisotWordCutoff K (nu d Y)≤ell d Y := by
  filter_upwards [pisot_balance_scales_eventually d (C:=1) (θ:=1/2) (C₀:=2)
    (by norm_num) (by norm_num) (by norm_num) hK (by norm_num)] with Y hY
  have hfit:=hY.2.2.2.2.1
  omega

end LambertDigits.Rates.Pisot
#print axioms LambertDigits.Rates.Pisot.torus_cutoff_tails
