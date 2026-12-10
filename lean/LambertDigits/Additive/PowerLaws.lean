import LambertDigits.Additive.PowerWindows
import LambertDigits.Resonance.Natural.HittingLaws
import LambertDigits.Additive.Model.TameWindowPositions

/-! # Natural nonlinear count laws and all finite sets of target offsets -/

noncomputable section
open Filter Finset LambertDigits.Additive.Model LambertDigits.Additive.Model.TameModel
open scoped BigOperators Classical Topology
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the unshifted scalar
characteristic function at every real scale. -/
theorem powerSingleCharacteristic (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    {alpha : ℝ} (ha : 1/2 < alpha) (ha3 : alpha < 3) (theta : ℝ) :
    Tendsto (LambertDigits.Digits.Laws.scaleMean (fun m => LambertDigits.Digits.Laws.expI (theta * H (powerOmegaShift alpha) m))) atTop
      (𝓝 (Complex.exp (LambertDigits.Digits.Laws.expI theta - 1))) := by
  have h := powerWindows hAS ha ha3 1 (by decide) (fun _ => theta)
  change Tendsto (LambertDigits.Digits.Laws.scaleMean (test_f (powerOmegaShift alpha) 1 (fun _ => theta)))
    (atTop ⊓ 𝓟 Set.univ)
    (𝓝 (LambertDigits.Digits.Laws.poissonMinus 1 (fun _ => theta))) at h
  have htest : test_f (powerOmegaShift alpha) 1 (fun _ => theta) =
      (fun m => LambertDigits.Digits.Laws.expI (theta * H (powerOmegaShift alpha) (m + 1))) := funext (test_f_one (powerOmegaShift alpha) theta)
  rw [htest] at h
  have hshift : Tendsto
      (LambertDigits.Digits.Laws.scaleMean (fun m => LambertDigits.Digits.Laws.expI (theta * H (powerOmegaShift alpha) (m + 1)))) atTop
      (𝓝 (Complex.exp (LambertDigits.Digits.Laws.expI theta - 1))) := by
    simpa only [Filter.principal_univ, inf_top_eq, LambertDigits.Digits.Laws.poissonMinus,
      Fin.prod_univ_one] using h
  exact LambertDigits.Poisson.Hits.scales_limit_of_shift
    (fun m => LambertDigits.Digits.Laws.expI (theta * H (powerOmegaShift alpha) m))
    (fun _ => (LambertDigits.Digits.Laws.norm_expI _).le) le_rfl 1 _ hshift

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the actual atom probability
on every real dyadic scale. -/
theorem powerDyadicAtom (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    {alpha : ℝ} (ha : 1/2 < alpha) (ha3 : alpha < 3) (k : ℕ) :
    Tendsto (LambertDigits.Digits.Laws.realScaleMean (fun m => if H (powerOmegaShift alpha) m = k then 1 else 0)) atTop
      (𝓝 (Real.exp (-1) / (Nat.factorial k : ℝ))) :=
  LambertDigits.Poisson.Hits.poisson_point_mass_scales (H (powerOmegaShift alpha)) le_rfl
    (powerSingleCharacteristic hAS ha ha3) k

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the actual atom probability
under natural sampling of the positive prefix. -/
theorem powerNaturalAtom (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    {alpha : ℝ} (ha : 1/2 < alpha) (ha3 : alpha < 3) (k : ℕ) :
    Tendsto (LambertDigits.Correlation.Natural.natFrequencyReal (fun m => H (powerOmegaShift alpha) m = k)) atTop
      (𝓝 (Real.exp (-1) / (Nat.factorial k : ℝ))) :=
  by
    apply LambertDigits.Resonance.Natural.naturalFrequency_of_indicator_scales (fun m => H (powerOmegaShift alpha) m = k)
      (Real.exp (-1) / (Nat.factorial k : ℝ))
    apply (powerDyadicAtom hAS ha ha3 k).congr'
    filter_upwards [] with X
    unfold LambertDigits.Digits.Laws.realScaleMean
    congr 1
    apply Finset.sum_congr rfl
    intro m hm
    by_cases hk : H (powerOmegaShift alpha) m = k <;> simp [hk]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), independent Poisson(1)
vectors for any fixed distinct integer offsets in both sampling schemes. -/
theorem powerJointLaws (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    {alpha : ℝ} (ha : 1/2 < alpha) (ha3 : alpha < 3)
    {r : ℕ} (rho : Fin r → ℤ) (hrho : Function.Injective rho) :
    Tendsto (LambertDigits.Poisson.Hits.scalesVectorDistribution
      (LambertDigits.Poisson.Hits.countAtShift (H (powerOmegaShift alpha)) rho)) atTop
      (𝓝 (LambertDigits.Probability.poissonVectorDistribution (fun _ : Fin r => 1))) ∧
    Tendsto (LambertDigits.Resonance.Natural.prefixVectorDistribution
      (LambertDigits.Poisson.Hits.countAtShift (H (powerOmegaShift alpha)) rho)) atTop
      (𝓝 (LambertDigits.Probability.poissonVectorDistribution (fun _ : Fin r => 1))) ∧
    ∀ v : Fin r → ℕ,
      Tendsto (LambertDigits.Correlation.Natural.natFrequencyReal (fun m =>
        LambertDigits.Poisson.Hits.countAtShift (H (powerOmegaShift alpha)) rho m = v)) atTop
        (𝓝 (∏ i, Real.exp (-1) / (Nat.factorial (v i) : ℝ))) :=
  LambertDigits.Resonance.Natural.unmarkedHitting_laws (powerWindows hAS ha ha3) rho hrho

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), every joint point mass
also holds on every real dyadic scale. -/
theorem powerDyadicVectorAtoms (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    {alpha : ℝ} (ha : 1/2 < alpha) (ha3 : alpha < 3)
    {r : ℕ} (rho : Fin r → ℤ) (hrho : Function.Injective rho) (v : Fin r → ℕ) :
    Tendsto (LambertDigits.Digits.Laws.realScaleMean
      (fun m => if LambertDigits.Poisson.Hits.countAtShift (H (powerOmegaShift alpha)) rho m = v then 1 else 0)) atTop
      (𝓝 (∏ i, Real.exp (-1) / (Nat.factorial (v i) : ℝ))) := by
  simpa only [Filter.principal_univ, inf_top_eq] using
    LambertDigits.Poisson.Hits.patterns_poisson_point_mass (powerWindows hAS ha ha3) rho hrho v

end LambertDigits.Additive

#check @LambertDigits.Additive.powerDyadicAtom
#check @LambertDigits.Additive.powerNaturalAtom
#check @LambertDigits.Additive.powerJointLaws
#check @LambertDigits.Additive.powerDyadicVectorAtoms
#print axioms LambertDigits.Additive.powerSingleCharacteristic
#print axioms LambertDigits.Additive.powerDyadicAtom
#print axioms LambertDigits.Additive.powerNaturalAtom
#print axioms LambertDigits.Additive.powerJointLaws
#print axioms LambertDigits.Additive.powerDyadicVectorAtoms
