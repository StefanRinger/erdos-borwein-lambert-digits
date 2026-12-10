import LambertDigits.Pisot.Transfer.AlphabetScale
import LambertDigits.Pisot.Transfer.CompanionMatrixSpectrum

/-!
# The torus itinerary alphabet satisfies the frame's M2 requirements

The alphabet remains exactly the natural coding of nonempty itinerary
atoms. Only its cardinality majorant is enlarged to a natural number.
-/

noncomputable section
open Filter
open scoped Topology

namespace LambertDigits.Pisot.Transfer

theorem cubeTorusWords_eq_cubeItineraryAlphabet {q : ℕ}
    (A : Matrix (Fin q) (Fin q) ℤ) (J : ℕ) (hJ : 0 < J)
    (θ : Fin q → ℝ) (r : ℕ) :
    cubeTorusWords A J hJ θ r = LambertDigits.Pisot.Geometry.cubeItineraryAlphabet A J hJ θ r := rfl

theorem cubeFrameAlphabet_card_le_bound {q : ℕ}
    (A : Matrix (Fin q) (Fin q) ℤ) (J : ℕ) (hJ : 0 < J)
    {C β : ℝ} (hC : 0 ≤ C) (hβ : 0 ≤ β)
    (hgrowth : ∀ r : ℕ, ∀ θ : Fin q → ℝ,
      ((cubeTorusWords A J hJ θ r).card : ℝ) ≤
        C * ((q : ℝ) * r + 1) ^ q * β ^ r)
    (r : ℕ) (θ : LambertDigits.Pisot.Geometry.CubeTheta q J) :
    (LambertDigits.Pisot.Geometry.cubeFrameAlphabet A J hJ r θ).card ≤ cubeAlphabetBound C q β r := by
  rw [LambertDigits.Pisot.Geometry.card_cubeFrameAlphabet, ← cubeTorusWords_eq_cubeItineraryAlphabet]
  exact_mod_cast (hgrowth r θ.val).trans (cubeAlphabetBound_majorizes hC hβ q r)

theorem exists_frame_alphabet_of_stableSplit {q : ℕ}
    (A : Matrix (Fin q) (Fin q) ℤ) (β : ℝ) (hβ : 1 < β)
    (D : StableEigenlinesDecomposition A β) (J : ℕ) (hJ : 0 < J) :
    ∃ K : ℕ → ℕ,
      (∀ r, 1 ≤ K r) ∧
      (∀ r θ, (LambertDigits.Pisot.Geometry.cubeFrameAlphabet A J hJ r θ).card ≤ K r) ∧
      Tendsto (fun r : ℕ => Real.logb 2 (K r : ℝ) / (r : ℝ))
        atTop (𝓝 (Real.logb 2 β)) := by
  obtain ⟨C, hC, hgrowth⟩ := cubeTorusWords_growth_of_stableSplit A β hβ D J hJ
  refine ⟨cubeAlphabetBound C q β, ?_, ?_, cubeAlphabetBound_rate hC hβ q⟩
  · intro r
    exact cubeAlphabetBound_pos hC hβ q r
  · exact cubeFrameAlphabet_card_le_bound A J hJ hC.le (zero_lt_one.trans hβ).le hgrowth

/-- Complete M2 data for every Pisot companion, without an unproved
spectral or alphabet hypothesis. -/
theorem pisot_frame_alphabet {β : ℝ} (hβ : LambertDigits.Pisot.Geometry.IsPisot β)
    (J : ℕ) (hJ : 0 < J) :
    ∃ K : ℕ → ℕ,
      (∀ r, 1 ≤ K r) ∧
      (∀ r θ,
        (LambertDigits.Pisot.Geometry.cubeFrameAlphabet (LambertDigits.Pisot.Geometry.companionMatrix (minpoly ℤ β)) J hJ r θ).card ≤ K r) ∧
      Tendsto (fun r : ℕ => Real.logb 2 (K r : ℝ) / (r : ℝ))
        atTop (𝓝 (Real.logb 2 β)) := by
  obtain ⟨D⟩ := pisot_companion_stableSplit hβ
  exact exists_frame_alphabet_of_stableSplit _ β hβ.1 D J hJ

end LambertDigits.Pisot.Transfer

#print axioms LambertDigits.Pisot.Transfer.cubeFrameAlphabet_card_le_bound
#print axioms LambertDigits.Pisot.Transfer.pisot_frame_alphabet
