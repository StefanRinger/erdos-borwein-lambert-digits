import LambertDigits.Additive.PowerPoissonAtoms
import LambertDigits.Additive.SinglePoissonConcentration

/-! # Uniform nonlinear reference atoms with the actual bounded rest shift -/
noncomputable section
open Filter Finset Real LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.PaperParameter
open scoped Classical Topology BigOperators
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the true
Poisson tail beyond the bounded shifted exponent range is controlled by
the already proved variance; no new tail analysis is required. -/
theorem shiftedPoissonTailLeVariance {mu lambda : ℝ} (hmu : 0 ≤ mu)
    (hlambda : 0 < lambda) (hmuUpper : mu ≤ 2*lambda) (K r : ℕ)
    (hrK : r ≤ K) (hr : (r : ℝ) ≤ lambda) (hK : 4*lambda ≤ (K : ℝ)) :
    (∑' k : ℕ, if K-r < k then poissonMass mu k else 0) ≤ mu/lambda^2 := by
  have hcut : 3*lambda ≤ ((K-r : ℕ) : ℝ) := by
    rw [Nat.cast_sub hrK]
    linarith
  have hs : Summable (fun k : ℕ => if K-r < k then poissonMass mu k else 0) := by
    apply ((poisson_mass_has_sum mu).summable.indicator {k : ℕ | K-r < k}).congr
    intro k
    by_cases hk : K-r < k <;> simp only [Set.indicator,Set.mem_setOf_eq,hk,ite_true,ite_false]
  have hp (k : ℕ) : (if K-r < k then poissonMass mu k else 0) ≤
      (if lambda < |(k : ℝ)-mu| then poissonMass mu k else 0) := by
    by_cases hk : K-r < k
    · have hkR : ((K-r : ℕ) : ℝ) < k := by exact_mod_cast hk
      have hlarge : lambda < |(k : ℝ)-mu| :=
        (show lambda < (k : ℝ)-mu by linarith).trans_le (le_abs_self _)
      simp only [hk,hlarge,ite_true,le_refl]
    · simp only [hk,ite_false]
      split_ifs
      · exact poisson_mass_nonneg hmu k
      · exact le_rfl
  exact (hs.tsum_le_tsum hp (singlePoissonCenteredTailSummable mu lambda)).trans
    (singlePoissonCenteredTailLe hmu hlambda)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), an explicit
vanishing reference-atom envelope for the true floor-power landing. -/
def powerPoissonAtomEnvelope (alpha lambda : ℝ) : ℝ :=
  4*powerFiberEnvelope alpha (5*lambda)/sqrt lambda+2/lambda

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the genuine
envelope is nonnegative at the positive scales used by the construction. -/
theorem powerPoissonAtomEnvelopeNonneg {alpha lambda : ℝ}
    (ha : 0 < alpha) (hlambda : 0 ≤ lambda) :
    0 ≤ powerPoissonAtomEnvelope alpha lambda := by
  unfold powerPoissonAtomEnvelope powerFiberEnvelope
  positivity

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), every actual
Poisson landing atom obeys the same envelope when the original rest shift
is at most lambda; this restriction is essential for concave powers. -/
theorem powerPoissonAtomAtScale {alpha mu lambda : ℝ} (ha : 0 < alpha)
    (hlambda : 4 ≤ lambda) (hmuLower : lambda/2 ≤ mu) (hmuUpper : mu ≤ 2*lambda)
    (r b : ℕ) (hr : (r : ℝ) ≤ lambda) :
    powerPoissonAtom alpha mu r b ≤ powerPoissonAtomEnvelope alpha lambda := by
  let K := ⌈4*lambda⌉₊
  have hlpos : 0 < lambda := by linarith
  have hmu2 : 2 ≤ mu := by linarith
  have hmupos : 0 < mu := by linarith
  have hKlower : 4*lambda ≤ (K : ℝ) := Nat.le_ceil _
  have hKupper : (K : ℝ) ≤ 5*lambda := by
    have hceil := Nat.ceil_lt_add_one (show 0 ≤ 4*lambda by positivity)
    dsimp only [K]
    linarith
  have hrK : r ≤ K := by
    have h : (r : ℝ) ≤ K := by linarith
    exact_mod_cast h
  have hfinite := powerPoissonAtomLeFiberAndTail ha (show 1 ≤ 5*lambda by linarith)
    hmu2 K r b hrK hKupper
  have htail := shiftedPoissonTailLeVariance hmupos.le hlpos hmuUpper K r hrK hr hKlower
  have htailRate : mu/lambda^2 ≤ 2/lambda := by
    calc
      _ ≤ (2*lambda)/lambda^2 := div_le_div_of_nonneg_right hmuUpper (sq_nonneg _)
      _ = _ := by field_simp
  have hsqrt : sqrt lambda ≤ 2*sqrt mu := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · nlinarith [Real.sq_sqrt hmupos.le]
  have hcap : 2/sqrt mu ≤ 4/sqrt lambda := by
    apply (div_le_div_iff₀ (Real.sqrt_pos.mpr hmupos) (Real.sqrt_pos.mpr hlpos)).mpr
    linarith
  have hB : 0 ≤ powerFiberEnvelope alpha (5*lambda) := by
    unfold powerFiberEnvelope
    positivity
  calc
    _ ≤ powerFiberEnvelope alpha (5*lambda)*(2/sqrt mu)+mu/lambda^2 :=
      hfinite.trans (add_le_add le_rfl htail)
    _ ≤ powerFiberEnvelope alpha (5*lambda)*(4/sqrt lambda)+2/lambda :=
      add_le_add (mul_le_mul_of_nonneg_left hcap hB) htailRate
    _ = _ := by unfold powerPoissonAtomEnvelope; ring

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the explicit
actual nonlinear atom envelope vanishes throughout alpha>1/2. -/
theorem powerPoissonAtomEnvelopeTendsto {alpha : ℝ} (ha : 1/2 < alpha) :
    Tendsto (powerPoissonAtomEnvelope alpha) atTop (𝓝 0) := by
  have hfirst := (powerFiberEnvelopeOverSqrtTendsto (A := 5) ha (by norm_num)).const_mul 4
  have hsecond : Tendsto (fun lambda : ℝ => 2/lambda) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h := hfirst.add hsecond
  simp only [mul_zero,add_zero] at h
  apply h.congr
  intro lambda
  unfold powerPoissonAtomEnvelope
  ring

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the true
reference-atom threshold is uniform in the Poisson mean, bounded original
rest shift and every landing value, at all large real scales. -/
theorem powerPoissonAtomUniform {alpha : ℝ} (ha : 1/2 < alpha) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ lambda : ℝ in atTop, ∀ mu : ℝ, lambda/2 ≤ mu → mu ≤ 2*lambda →
      ∀ r : ℕ, (r : ℝ) ≤ lambda → ∀ b : ℕ, powerPoissonAtom alpha mu r b ≤ ε := by
  filter_upwards [(powerPoissonAtomEnvelopeTendsto ha).eventually (ge_mem_nhds hε),
    eventually_ge_atTop (4 : ℝ)] with lambda hsmall hlambda
  intro mu hlo hhi r hr b
  exact (powerPoissonAtomAtScale (by linarith : 0 < alpha) hlambda hlo hhi r b hr).trans hsmall

end LambertDigits.Additive

#print axioms LambertDigits.Additive.powerPoissonAtomAtScale
#print axioms LambertDigits.Additive.powerPoissonAtomEnvelopeTendsto
#print axioms LambertDigits.Additive.powerPoissonAtomUniform
