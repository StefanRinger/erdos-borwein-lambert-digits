import LambertDigits.Distribution.FullyActive
import LambertDigits.Additive.MainTheorems
import LambertDigits.Additive.NonvaluePatterns

/-! # Unconditional additive representation laws from the additive-shift estimates

Only the fully active additive-shift argument is used. No logarithmic or literature endpoint enters this module.
-/

noncomputable section
open Filter Finset LambertDigits.Additive.Model
open scoped BigOperators Classical Topology
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Distribution

/-- Paper: thm:main-missing (Theorem B). Source: LambertDigits.Additive.mainMissing;
the original correlation-free part is LambertDigits.Additive.Model.thm_3_39_i.
-/
theorem mainMissing {w : ℕ → ℕ} (hw : Class w) :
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
      (𝓝 (1 - 2 * Real.exp (-1)))) :=
  LambertDigits.Additive.mainMissing theoremAS_fullyActive hw

/-- Paper: thm:additive-shift (Theorem 4.1), also
thm:omega-unconditional and cor:omega-densities.
-/
theorem additiveShift {w : ℕ → ℕ} (hw : Class w) :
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
          (𝓝 (∏ i, Real.exp (-1) / (Nat.factorial (v i) : ℝ))) :=
  LambertDigits.Additive.additiveShift theoremAS_fullyActive hw

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), the
exact finite nonvalue-pattern laws. Source: LambertDigits.Additive.nonvaluePatternLaws.
-/
theorem nonvaluePatternLaws {w : ℕ → ℕ} (hw : Class w)
    (F : Finset ℕ) (hF : F.Nonempty) :
    Tendsto (LambertDigits.Correlation.Natural.natFrequencyReal (fun m => ∀ f ∈ F, H w (m + f) = 0))
      atTop (𝓝 (Real.exp (-(F.card : ℝ)))) ∧
    Tendsto (LambertDigits.Digits.Laws.realScaleMean
      (fun m => if ∀ f ∈ F, H w (m + f) = 0 then 1 else 0))
      atTop (𝓝 (Real.exp (-(F.card : ℝ)))) :=
  LambertDigits.Additive.nonvaluePatternLaws theoremAS_fullyActive hw F hF

end LambertDigits.Distribution

#print axioms LambertDigits.Distribution.mainMissing
#print axioms LambertDigits.Distribution.additiveShift
#print axioms LambertDigits.Distribution.nonvaluePatternLaws
