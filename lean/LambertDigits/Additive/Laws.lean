import LambertDigits.Additive.NaturalWindows
import LambertDigits.Resonance.Natural.HittingLaws

/-! # Natural additive count laws and all finite sets of target offsets -/

noncomputable section
open Filter Finset LambertDigits.Additive.Model LambertDigits.Additive.Model.TameModel
open scoped BigOperators Classical Topology
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Additive

/-- Paper: thm:additive-shift (Theorem 4.1(ii)), the unshifted scalar
characteristic function at every real scale. -/
theorem additiveSingleCharacteristic (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    {w : ℕ → ℕ} (hw : Class w) (theta : ℝ) :
    Tendsto (LambertDigits.Digits.Laws.scaleMean (fun m => LambertDigits.Digits.Laws.expI (theta * H w m))) atTop
      (𝓝 (Complex.exp (LambertDigits.Digits.Laws.expI theta - 1))) := by
  have h := additiveWindows hAS hw 1 (by decide) (fun _ => theta)
  change Tendsto (LambertDigits.Digits.Laws.scaleMean (test_f w 1 (fun _ => theta)))
    (atTop ⊓ 𝓟 Set.univ)
    (𝓝 (LambertDigits.Digits.Laws.poissonMinus 1 (fun _ => theta))) at h
  have htest : test_f w 1 (fun _ => theta) =
      (fun m => LambertDigits.Digits.Laws.expI (theta * H w (m + 1))) := funext (test_f_one w theta)
  rw [htest] at h
  have hshift : Tendsto
      (LambertDigits.Digits.Laws.scaleMean (fun m => LambertDigits.Digits.Laws.expI (theta * H w (m + 1)))) atTop
      (𝓝 (Complex.exp (LambertDigits.Digits.Laws.expI theta - 1))) := by
    simpa only [Filter.principal_univ, inf_top_eq, LambertDigits.Digits.Laws.poissonMinus,
      Fin.prod_univ_one] using h
  exact LambertDigits.Poisson.Hits.scales_limit_of_shift
    (fun m => LambertDigits.Digits.Laws.expI (theta * H w m))
    (fun _ => (LambertDigits.Digits.Laws.norm_expI _).le) le_rfl 1 _ hshift

/-- Paper: thm:additive-shift (Theorem 4.1(ii)), the actual atom probability
on every real dyadic scale. -/
theorem additiveDyadicAtom (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    {w : ℕ → ℕ} (hw : Class w) (k : ℕ) :
    Tendsto (LambertDigits.Digits.Laws.realScaleMean (fun m => if H w m = k then 1 else 0)) atTop
      (𝓝 (Real.exp (-1) / (Nat.factorial k : ℝ))) :=
  LambertDigits.Poisson.Hits.poisson_point_mass_scales (H w) le_rfl
    (additiveSingleCharacteristic hAS hw) k

/-- Paper: thm:additive-shift (Theorem 4.1(ii)), the actual atom probability
under natural sampling of the positive prefix. -/
theorem additiveNaturalAtom (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    {w : ℕ → ℕ} (hw : Class w) (k : ℕ) :
    Tendsto (LambertDigits.Correlation.Natural.natFrequencyReal (fun m => H w m = k)) atTop
      (𝓝 (Real.exp (-1) / (Nat.factorial k : ℝ))) :=
  by
    apply LambertDigits.Resonance.Natural.naturalFrequency_of_indicator_scales (fun m => H w m = k)
      (Real.exp (-1) / (Nat.factorial k : ℝ))
    apply (additiveDyadicAtom hAS hw k).congr'
    filter_upwards [] with X
    unfold LambertDigits.Digits.Laws.realScaleMean
    congr 1
    apply Finset.sum_congr rfl
    intro m hm
    by_cases hk : H w m = k <;> simp [hk]

/-- Paper: thm:additive-shift (Theorem 4.1(ii)), independent Poisson(1)
vectors for any fixed distinct integer offsets in both sampling schemes. -/
theorem additiveJointLaws (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    {w : ℕ → ℕ} (hw : Class w)
    {r : ℕ} (rho : Fin r → ℤ) (hrho : Function.Injective rho) :
    Tendsto (LambertDigits.Poisson.Hits.scalesVectorDistribution
      (LambertDigits.Poisson.Hits.countAtShift (H w) rho)) atTop
      (𝓝 (LambertDigits.Probability.poissonVectorDistribution (fun _ : Fin r => 1))) ∧
    Tendsto (LambertDigits.Resonance.Natural.prefixVectorDistribution
      (LambertDigits.Poisson.Hits.countAtShift (H w) rho)) atTop
      (𝓝 (LambertDigits.Probability.poissonVectorDistribution (fun _ : Fin r => 1))) ∧
    ∀ v : Fin r → ℕ,
      Tendsto (LambertDigits.Correlation.Natural.natFrequencyReal (fun m =>
        LambertDigits.Poisson.Hits.countAtShift (H w) rho m = v)) atTop
        (𝓝 (∏ i, Real.exp (-1) / (Nat.factorial (v i) : ℝ))) :=
  LambertDigits.Resonance.Natural.unmarkedHitting_laws (additiveWindows hAS hw) rho hrho

/-- Paper: thm:additive-shift (Theorem 4.1(ii)), every joint point mass
also holds on every real dyadic scale. -/
theorem additiveDyadicVectorAtoms (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    {w : ℕ → ℕ} (hw : Class w)
    {r : ℕ} (rho : Fin r → ℤ) (hrho : Function.Injective rho) (v : Fin r → ℕ) :
    Tendsto (LambertDigits.Digits.Laws.realScaleMean
      (fun m => if LambertDigits.Poisson.Hits.countAtShift (H w) rho m = v then 1 else 0)) atTop
      (𝓝 (∏ i, Real.exp (-1) / (Nat.factorial (v i) : ℝ))) := by
  simpa only [Filter.principal_univ, inf_top_eq] using
    LambertDigits.Poisson.Hits.patterns_poisson_point_mass (additiveWindows hAS hw) rho hrho v

end LambertDigits.Additive

#check @LambertDigits.Additive.additiveDyadicAtom
#check @LambertDigits.Additive.additiveNaturalAtom
#check @LambertDigits.Additive.additiveJointLaws
#check @LambertDigits.Additive.additiveDyadicVectorAtoms
#print axioms LambertDigits.Additive.additiveSingleCharacteristic
#print axioms LambertDigits.Additive.additiveDyadicAtom
#print axioms LambertDigits.Additive.additiveNaturalAtom
#print axioms LambertDigits.Additive.additiveJointLaws
#print axioms LambertDigits.Additive.additiveDyadicVectorAtoms
