import LambertDigits.Pairs.Arithmetic.UnmarkedCounts

/-! # Both unmarked natural word laws from their own genuine excess -/

noncomputable section
open Filter Finset
open scoped Topology BigOperators Classical

namespace LambertDigits.Pairs.Arithmetic

/-- Paper: cor:res-natural-conditional (Corollary 3.10). The complete
joint law at every fixed injective integer pattern, including both real
dyadic sampling and natural prefixes and their actual point probabilities.
-/
def UnmarkedNaturalWordLaws (H : ℕ → ℕ) : Prop :=
  ∀ (r : ℕ) (rho : Fin r → ℤ), Function.Injective rho →
    Tendsto (LambertDigits.Poisson.Hits.scalesVectorDistribution (LambertDigits.Poisson.Hits.countAtShift H rho))
      atTop (𝓝 (LambertDigits.Probability.poissonVectorDistribution (fun _ : Fin r => 1))) ∧
    Tendsto (LambertDigits.Resonance.Natural.prefixVectorDistribution (LambertDigits.Poisson.Hits.countAtShift H rho))
      atTop (𝓝 (LambertDigits.Probability.poissonVectorDistribution (fun _ : Fin r => 1))) ∧
    ∀ v : Fin r → ℕ,
      Tendsto (LambertDigits.Digits.Laws.realScaleMean
        (fun m => if LambertDigits.Poisson.Hits.countAtShift H rho m = v then 1 else 0))
        atTop (𝓝 (∏ i, Real.exp (-1)/(Nat.factorial (v i) : ℝ))) ∧
      Tendsto (LambertDigits.Correlation.Natural.natFrequencyReal
        (fun m => LambertDigits.Poisson.Hits.countAtShift H rho m = v))
        atTop (𝓝 (∏ i, Real.exp (-1)/(Nat.factorial (v i) : ℝ)))

/-- Paper: cor:res-natural-conditional (Corollary 3.10). The existing
all-scale window-to-prefix transport preserves the entire actual count law.
-/
theorem naturalWordsOfWindows {H : ℕ → ℕ}
    (h : LambertDigits.Poisson.Hits.windowPoissonOn H Set.univ) : UnmarkedNaturalWordLaws H := by
  intro r rho hrho
  obtain ⟨hdy,hprefix,hatom⟩ := LambertDigits.Resonance.Natural.unmarkedHitting_laws h rho hrho
  refine ⟨hdy,hprefix,fun v => ⟨?_,hatom v⟩⟩
  simpa only [Filter.principal_univ, inf_top_eq] using
    LambertDigits.Poisson.Hits.patterns_poisson_point_mass h rho hrho v

/-- Paper: cor:res-natural-conditional (Corollary 3.10). The plus
window follows directly from its own all-scale excess, without correlation.
-/
theorem omegaPlusWindowsOfExcess
    (hEx : Tendsto LambertDigits.Sieve.Shared.excessPlus atTop (𝓝 0)) :
    LambertDigits.Poisson.Hits.windowPoissonOn omegaPlusCount Set.univ := by
  have hEx' : Tendsto LambertDigits.Sieve.Shared.excessPlus
      (atTop ⊓ 𝓟 (Set.univ : Set ℝ)) (𝓝 0) := by simpa using hEx
  have h : LambertDigits.Poisson.Hits.hitsPlusOn Set.univ := by
    intro R hR theta
    exact LambertDigits.Poisson.Hits.undilation_on _
      (fun m => (LambertDigits.Poisson.Hits.norm_testPlus R theta m).le) Set.univ _
      (LambertDigits.Poisson.Hits.plus_dilation_error_tendsto LambertDigits.Sieve.model_lemma26
        LambertDigits.Probability.Coupling.core_budget_contract LambertDigits.Probability.Coupling.core_projection_contract
        inf_le_left hEx' R (by omega) theta)
  exact LambertDigits.Poisson.Hits.plus_window_poisson_from_hits_on h

/-- Paper: cor:res-natural-conditional (Corollary 3.10). The minus
window consumes the separate genuine minus excess and complete source fibers.
-/
theorem omegaMinusWindowsOfExcess
    (hEx : Tendsto LambertDigits.Sieve.Shared.excessMinus atTop (𝓝 0)) :
    LambertDigits.Poisson.Hits.windowPoissonOn omegaMinusCount Set.univ := by
  have h : LambertDigits.Poisson.Hits.hitsMinusOn Set.univ := by
    intro R hR theta
    simpa only [Filter.principal_univ, inf_top_eq] using
      LambertDigits.Correlation.Natural.hits_minus_nat_from_excess hEx R hR theta
  have he : omegaMinusCount = fun m => (LambertDigits.Digits.Laws.sourcesMinus m).card :=
    funext omegaMinusCountSources
  rw [he]
  exact LambertDigits.Poisson.Hits.minus_window_poisson_from_hits_on h

/-- Paper: cor:res-natural-conditional (Corollary 3.10). Every plus
preimage-count word has its actual natural and dyadic Poisson frequency.
-/
theorem omegaPlusNaturalWords
    (hEx : Tendsto LambertDigits.Sieve.Shared.excessPlus atTop (𝓝 0)) :
    UnmarkedNaturalWordLaws omegaPlusCount :=
  naturalWordsOfWindows (omegaPlusWindowsOfExcess hEx)

/-- Paper: cor:res-natural-conditional (Corollary 3.10). Every minus
preimage-count word has its actual natural and dyadic Poisson frequency.
This asserts no joint independence between the two different maps.
-/
theorem omegaMinusNaturalWords
    (hEx : Tendsto LambertDigits.Sieve.Shared.excessMinus atTop (𝓝 0)) :
    UnmarkedNaturalWordLaws omegaMinusCount :=
  naturalWordsOfWindows (omegaMinusWindowsOfExcess hEx)

end LambertDigits.Pairs.Arithmetic

#print axioms LambertDigits.Pairs.Arithmetic.omegaPlusNaturalWords
#print axioms LambertDigits.Pairs.Arithmetic.omegaMinusNaturalWords
