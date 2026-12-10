import LambertDigits.Foundations.Analytic.RealZeroSieveRemainder
import LambertDigits.Normality.Divergence.ZeroWindowGeometry

noncomputable section
open Filter Finset
open scoped BigOperators Topology Classical
namespace LambertDigits.Foundations.Analytic
open LambertDigits.Normality.Divergence LambertDigits.Resonance.ZeroBlocks LambertDigits.Resonance.Geometry
set_option backward.isDefEq.respectTransparency false

/-- Paper: app:zero-blocks (Appendix F.4), the original real-dependent prime and core window.
-/
def realPaperWindow {a:ℕ} (d:MStarDataDiv a) (c r t:ℕ) (ε η:ℝ)
    (L:ℕ) (N:ℝ) : ZeroWindow where
  L:=L
  L₀:=Parameter.padding (c^t) ε
  Δ:=Parameter.buffer ε t r L
  w:=realZeroSmallCutoff d.P₀ N
  z:=⌊N^((Parameter.level L:ℝ)⁻¹)⌋₊
  S:=realZeroSiteCount d.P₀ (c^t) η N
  cut:=N^Parameter.theta L

/-- Paper: app:zero-blocks (Appendix F.4), agreement only at natural arguments, with no rounding of a real window.
-/
theorem realPaperWindowNatEq {a:ℕ} (d:MStarDataDiv a) (c r t:ℕ) (ε η:ℝ) (L N:ℕ) :
    realPaperWindow d c r t ε η L (N:ℝ)=paperWindow d c r t ε η L N := rfl

/-- Paper: lem:zero:laws (Lemma F.23), the actual small-prime modulus is negligible on the real source.
-/
theorem realZeroModulusRatioTendsto (P:Set ℕ) :
    Tendsto (fun N:ℝ=>(realZeroSupportModulus P N:ℝ)/N) atTop (𝓝 0) := by
  have hlim : Tendsto (fun N:ℝ=>N^(-1/2:ℝ)) atTop (𝓝 0) := by
    simpa only [pow_zero,one_mul,neg_div] using
      realLogPowerNegativeRpowTendsto 0 (by norm_num : (0:ℝ)<1/2)
  apply squeeze_zero' ?_ ?_ hlim
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with N hN
    positivity
  · filter_upwards [realZeroModulusSubpower P (by norm_num : (0:ℝ)<1/2),
      eventually_ge_atTop (1:ℝ)] with N hQ hN
    have hNp : 0<N := zero_lt_one.trans_le hN
    calc
      _ ≤ N^(1/2:ℝ)/N := div_le_div_of_nonneg_right hQ hNp.le
      _ = N^(-1/2:ℝ) := by
        calc
          _ = N^(1/2:ℝ)/N^(1:ℝ) := by rw [Real.rpow_one]
          _ = N^((1/2:ℝ)-1) := (Real.rpow_sub hNp _ _).symm
          _ = _ := by norm_num

/-- Paper: lem:zero:laws (Lemma F.23), every tested offset is below the actual cutoff on real scales.
-/
theorem realZeroSiteCountBelowCutoff {P:Set ℕ} (hdiv:ActivePrimeDivergence P)
    {B:ℕ} (hB:2≤B) {η:ℝ} (hη:0<η) :
    ∀ᶠN:ℝ in atTop,realZeroSiteCount P B η N<realZeroSmallCutoff P N := by
  have hh := (realZeroSitePowerDivCutoffTendsto hdiv hB hη 1).eventually
    (gt_mem_nhds (by norm_num : (0:ℝ)<1))
  filter_upwards [hh] with N hN
  rw [pow_one] at hN
  have hw : (0:ℝ)<realZeroSmallCutoff P N := by exact_mod_cast realZeroSmallCutoffPositive P N
  have h := (div_lt_iff₀ hw).mp hN
  exact_mod_cast (show (realZeroSiteCount P B η N:ℝ)<realZeroSmallCutoff P N by linarith)

/-- Paper: lem:zero:laws (Lemma F.23), all finite sieve hypotheses are discharged for the unrounded real window.
-/
theorem realPaperWindowSieveSetup {a c r t L:ℕ} (d:MStarDataDiv a)
    {ε η:ℝ} (hc:2≤c) (ht:1≤t) (hη:0<η) (hL:22≤L) :
    ∀ᶠN:ℝ in atTop,(realPaperWindow d c r t ε η L N).SieveSetup N
      (Parameter.order L) (Parameter.level L) := by
  have hB : 2≤c^t := hc.trans (Nat.le_pow (by omega))
  have hlevel : (0:ℝ)<Parameter.level L := by
    unfold Parameter.level Parameter.order
    positivity
  have hwlim : Tendsto (fun N:ℝ=>(realZeroSmallCutoff d.P₀ N:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (realZeroSmallCutoffTendsto d.active_divergence)
  have hzlim : Tendsto (fun N:ℝ=>⌊N^((Parameter.level L:ℝ)⁻¹)⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_rpow_atTop (inv_pos.mpr hlevel))
  filter_upwards [eventually_ge_atTop (Real.exp 6),
    (realZeroModulusRatioTendsto d.P₀).eventually
      (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)),
    hzlim.eventually_ge_atTop 1,
    hwlim.eventually_ge_atTop (max (4*(Parameter.order L:ℝ)) LambertDigits.Sieve.RelativeSieve.sieveThreshold),
    realZeroSiteCountBelowCutoff d.active_divergence hB hη,
    eventually_ge_atTop (1:ℝ)] with N hN hQ hz hw hS hN1
  refine ⟨?_,Parameter.squared_sieve_level hL,hN,?_,hz,?_,hw,hS,rfl⟩
  · unfold Parameter.order
    nlinarith
  · have hNp : 0<N := zero_lt_one.trans_le hN1
    have h := (div_lt_iff₀ hNp).mp hQ
    change 2*(realZeroSupportModulus d.P₀ N:ℝ)≤N
    linarith
  · exact Nat.floor_le (Real.rpow_nonneg (zero_le_one.trans hN1) _)

/-- Paper: zero:local, both endpoints of the real active prime window agree exactly with the model.
-/
theorem realPaperWindowPrimeWindow {a:ℕ} (d:MStarDataDiv a)
    (c r t:ℕ) (ε η:ℝ) (L:ℕ) (N:ℝ) :
    (realPaperWindow d c r t ε η L N).primeWindow d =
      realZeroActiveWindow d.P₀ (Parameter.level L:ℝ) N := by
  simp only [ZeroWindow.primeWindow,realPaperWindow,realZeroActiveWindow,one_div]

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.realPaperWindowNatEq
#print axioms LambertDigits.Foundations.Analytic.realZeroModulusRatioTendsto
#print axioms LambertDigits.Foundations.Analytic.realZeroSiteCountBelowCutoff
#print axioms LambertDigits.Foundations.Analytic.realPaperWindowSieveSetup
#print axioms LambertDigits.Foundations.Analytic.realPaperWindowPrimeWindow
