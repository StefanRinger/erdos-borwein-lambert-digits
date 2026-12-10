import LambertDigits.Additive.UniformLaws
import LambertDigits.Additive.Densities
import LambertDigits.Additive.LowerBounds

/-! # The complete additive shift theorem and main theorem B -/

noncomputable section
open Filter Finset LambertDigits.Additive.Model
open scoped BigOperators Classical Topology
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Additive

/-- Paper: thm:main-missing (Theorem B), both parts in full, with
one threshold for all multiplicities in both sampling schemes. The proof
of part (i) is separately available without any AS parameter. -/
theorem mainMissing (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    {w : ℕ → ℕ} (hw : Class w) :
    ((∀ ε : ℝ, 0 < ε → ∃ Y₀ : ℝ, 1 ≤ Y₀ ∧
      ∀ Y : ℝ, Y₀ ≤ Y → (Real.exp (-1) - ε) * Y ≤ (Vdyadic w Y : ℝ)) ∧
    Real.exp (-1) ≤
      LambertDigits.Arithmetic.Model.lowerNaturalDensity (LambertDigits.Arithmetic.Model.positiveImage (shift w))ᶜ ∧
    (∃ c : ℝ, 0 < c ∧ ∃ x₀ : ℝ, 1 ≤ x₀ ∧
      ∀ x : ℝ, x₀ ≤ x → c * x ≤ (Mtwo w x : ℝ))) ∧
    (∀ k : ℕ,
      Tendsto (LambertDigits.Correlation.Natural.natFrequencyReal (fun m => H w m = k)) atTop
        (𝓝 (Real.exp (-1) / (Nat.factorial k : ℝ))) ∧
      Tendsto (LambertDigits.Digits.Laws.realScaleMean (fun m => if H w m = k then 1 else 0)) atTop
        (𝓝 (Real.exp (-1) / (Nat.factorial k : ℝ)))) ∧
    (∀ ε : ℝ, 0 < ε → ∃ X₀ : ℝ, 1 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X → ∀ k : ℕ,
      |LambertDigits.Correlation.Natural.natFrequencyReal (fun m => H w m = k) X -
        Real.exp (-1) / (Nat.factorial k : ℝ)| < ε ∧
      |LambertDigits.Digits.Laws.realScaleMean (fun m => if H w m = k then 1 else 0) X -
        Real.exp (-1) / (Nat.factorial k : ℝ)| < ε) ∧
    (Tendsto (LambertDigits.Correlation.Natural.natFrequencyReal (fun m => H w m = 0)) atTop
      (𝓝 (Real.exp (-1))) ∧
    Tendsto (LambertDigits.Correlation.Natural.natFrequencyReal (fun m => H w m = 1)) atTop
      (𝓝 (Real.exp (-1))) ∧
    Tendsto (LambertDigits.Correlation.Natural.natFrequencyReal (fun m => 2 ≤ H w m)) atTop
      (𝓝 (1 - 2 * Real.exp (-1)))) := by
  have hd := additiveRepresentationDensities hAS hw
  exact ⟨additiveLowerBounds w hw,
    fun k => ⟨additiveNaturalAtom hAS hw k, additiveDyadicAtom hAS hw k⟩,
    fun ε hε => additiveAtomsCommonThreshold hAS hw ε hε,
    hd.1, hd.2.1, hd.2.2.1⟩

/-- Paper: thm:additive-shift (Theorem 4.1), with the aliases
thm:omega-unconditional and cor:omega-densities: both parts, represented
heights, and the complete fixed-offset joint laws in both samples. -/
theorem additiveShift (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    {w : ℕ → ℕ} (hw : Class w) :
    (((∀ ε : ℝ, 0 < ε → ∃ Y₀ : ℝ, 1 ≤ Y₀ ∧
      ∀ Y : ℝ, Y₀ ≤ Y → (Real.exp (-1) - ε) * Y ≤ (Vdyadic w Y : ℝ)) ∧
    Real.exp (-1) ≤
      LambertDigits.Arithmetic.Model.lowerNaturalDensity (LambertDigits.Arithmetic.Model.positiveImage (shift w))ᶜ ∧
    (∃ c : ℝ, 0 < c ∧ ∃ x₀ : ℝ, 1 ≤ x₀ ∧
      ∀ x : ℝ, x₀ ≤ x → c * x ≤ (Mtwo w x : ℝ))) ∧
    (∀ k : ℕ,
      Tendsto (LambertDigits.Correlation.Natural.natFrequencyReal (fun m => H w m = k)) atTop
        (𝓝 (Real.exp (-1) / (Nat.factorial k : ℝ))) ∧
      Tendsto (LambertDigits.Digits.Laws.realScaleMean (fun m => if H w m = k then 1 else 0)) atTop
        (𝓝 (Real.exp (-1) / (Nat.factorial k : ℝ)))) ∧
    (∀ ε : ℝ, 0 < ε → ∃ X₀ : ℝ, 1 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X → ∀ k : ℕ,
      |LambertDigits.Correlation.Natural.natFrequencyReal (fun m => H w m = k) X -
        Real.exp (-1) / (Nat.factorial k : ℝ)| < ε ∧
      |LambertDigits.Digits.Laws.realScaleMean (fun m => if H w m = k then 1 else 0) X -
        Real.exp (-1) / (Nat.factorial k : ℝ)| < ε) ∧
    (Tendsto (LambertDigits.Correlation.Natural.natFrequencyReal (fun m => H w m = 0)) atTop
      (𝓝 (Real.exp (-1))) ∧
    Tendsto (LambertDigits.Correlation.Natural.natFrequencyReal (fun m => H w m = 1)) atTop
      (𝓝 (Real.exp (-1))) ∧
    Tendsto (LambertDigits.Correlation.Natural.natFrequencyReal (fun m => 2 ≤ H w m)) atTop
      (𝓝 (1 - 2 * Real.exp (-1))))) ∧
    Tendsto (LambertDigits.Correlation.Natural.natFrequencyReal
      (fun m => m ∈ LambertDigits.Arithmetic.Model.positiveImage (shift w))) atTop
      (𝓝 (1 - Real.exp (-1))) ∧
    ∀ {r : ℕ} (rho : Fin r → ℤ), Function.Injective rho →
      Tendsto (LambertDigits.Poisson.Hits.scalesVectorDistribution
        (LambertDigits.Poisson.Hits.countAtShift (H w) rho)) atTop
        (𝓝 (LambertDigits.Probability.poissonVectorDistribution (fun _ : Fin r => 1))) ∧
      Tendsto (LambertDigits.Resonance.Natural.prefixVectorDistribution
        (LambertDigits.Poisson.Hits.countAtShift (H w) rho)) atTop
        (𝓝 (LambertDigits.Probability.poissonVectorDistribution (fun _ : Fin r => 1))) ∧
      ∀ v : Fin r → ℕ,
        Tendsto (LambertDigits.Correlation.Natural.natFrequencyReal (fun m =>
          LambertDigits.Poisson.Hits.countAtShift (H w) rho m = v)) atTop
          (𝓝 (∏ i, Real.exp (-1) / (Nat.factorial (v i) : ℝ))) ∧
        Tendsto (LambertDigits.Digits.Laws.realScaleMean
          (fun m => if LambertDigits.Poisson.Hits.countAtShift (H w) rho m = v then 1 else 0)) atTop
          (𝓝 (∏ i, Real.exp (-1) / (Nat.factorial (v i) : ℝ))) := by
  refine ⟨mainMissing hAS hw, additiveImageDensity hAS hw, ?_⟩
  intro r rho hrho
  have h := additiveJointLaws hAS hw rho hrho
  refine ⟨h.1, h.2.1, ?_⟩
  intro v
  exact ⟨h.2.2 v, additiveDyadicVectorAtoms hAS hw rho hrho v⟩

end LambertDigits.Additive

#print axioms LambertDigits.Additive.mainMissing
#print axioms LambertDigits.Additive.additiveShift
