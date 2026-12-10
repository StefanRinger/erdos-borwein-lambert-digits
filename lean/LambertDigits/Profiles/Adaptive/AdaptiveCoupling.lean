import LambertDigits.Profiles.Adaptive.AdaptiveField
import LambertDigits.Profiles.Adaptive.AdaptiveModulus
import LambertDigits.Profiles.Adaptive.ArithmeticCoupling

/-! # The actual arithmetic source at the new adaptive scale

The uniform sieve is instantiated after the literal D has been chosen.
The source marginal and dependent remainders are retained; only the full
count vector is coupled to the independent Poisson model.
-/

noncomputable section
open Filter Real Finset
open scoped Classical Topology BigOperators
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Profiles.Adaptive.Adaptive
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport LambertDigits.Foundations.Entropy
open LambertDigits.Arithmetic.Model.PaperParameter (lambda_tendsto)

/-- Paper: prop:positive (Proposition F.32), all literal uniform-sieve
conditions hold jointly after the new dilation choice.
-/
theorem sieveParametersEventually
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s)
    {B : ℕ} (hB : 2 ≤ B) :
    ∀ᶠ Y : ℝ in atTop,
      (frameworkModulus (dilation s Y) : ℝ) ≤ (sampleScale s Y)^(1/8 : ℝ) ∧
      lambda Y ≤ 2*log (log (sampleScale s Y)) ∧
      ((offsets B s Y).card : ℝ) ≤ lambda Y^3 ∧
      (∀ t ∈ offsets B s Y, ∀ u ∈ offsets B s Y,
        |(t : ℝ)-u| < lambda Y^12) ∧
      (∀ p ∈ primeWindow s Y, p.Prime ∧ lambda Y^12 < (p : ℝ) ∧
        (p : ℝ) ≤ (sampleScale s Y)^((lambda Y^4)⁻¹) ∧
        p.Coprime (frameworkModulus (dilation s Y))) := by
  filter_upwards [frameModulusPowerBound hK hs (1/8) (by norm_num),
    logLogSampleBounds hK hs,offsetsAdmissibleEventually hK hs hB,
    primeWindowAboveDilation hK hs,lambda_tendsto.eventually_ge_atTop 0,
    eventually_gt_atTop (0 : ℝ)] with Y hQ hlog hT hP hlam hY
  refine ⟨hQ,by linarith [hlog.1],hT.1,hT.2,?_⟩
  intro p hp
  obtain ⟨hpup,hplow⟩ := mem_filter.mp hp
  obtain ⟨hpn,hprime⟩ := Nat.mem_primesLE.mp hpup
  have hup : (p : ℝ) ≤ primeUpper s Y :=
    (by exact_mod_cast hpn : (p : ℝ) ≤ (⌊primeUpper s Y⌋₊ : ℝ)).trans
      (Nat.floor_le (Real.exp_pos _).le)
  rw [primeUpperEqRpow s hY] at hup
  exact ⟨hprime,hplow,hup,primeCoprimeFrameModulus hprime (hP p hp)⟩

/-- Paper: prop:positive (Proposition F.32), the actual full arithmetic
source and independent Poisson count vector have coupling error ≤4/lambda⁴
at every sufficiently large real scale, uniformly in the source residue.
-/
theorem couplingEventually
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s)
    {B : ℕ} (hB : 2 ≤ B) :
    ∀ᶠ Y : ℝ in atTop, ∀ a : Fin (frameworkModulus (dilation s Y)),
      Nonempty (ArithmeticCoupling (sampleScale s Y) (lambda Y)
        (frameworkModulus (dilation s Y)) (offsets B s Y) (primeWindow s Y) a) := by
  obtain ⟨N₀,ξ₀,_hN₀,_hξ₀,hmodel⟩ :=
    LambertDigits.Sieve.model_lemma26_uniform_of_small_atoms LambertDigits.Sieve.small_atoms_uniform
  filter_upwards [(sampleScaleTendsto hK hs).eventually_ge_atTop N₀,
    (sampleScaleTendsto hK hs).eventually_ge_atTop 4,
    lambda_tendsto.eventually_ge_atTop ξ₀,sieveParametersEventually hK hs hB]
    with Y hN hN4 hlam hparam
  intro a
  obtain ⟨C⟩ := hmodel (sampleScale s Y) (lambda Y) hN hlam hparam.2.1
    (frameworkModulus (dilation s Y)) (framework_modulus_pos _) hparam.1
    (offsets B s Y) (primeWindow s Y) hparam.2.2.1 hparam.2.2.2.1 hparam.2.2.2.2 a
  have hS : (probe (sampleScale s Y) (frameworkModulus (dilation s Y)) a).Nonempty :=
    LambertDigits.Arithmetic.Model.initial_class_nonempty (framework_modulus_pos _)
      (LambertDigits.Arithmetic.Model.two_mul_modulus_le_of_eighth hN4 hparam.1)
  exact ⟨arithmeticCouplingOfCounters _ _ _ _ _ _ hS C⟩

end LambertDigits.Profiles.Adaptive.Adaptive

#print axioms LambertDigits.Profiles.Adaptive.Adaptive.sieveParametersEventually
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.couplingEventually
