import LambertDigits.Pisot.Transfer.GeneralSpectrum
import LambertDigits.Pisot.Transfer.FrameworkAlphabet

/-! # The actual M2 alphabet bound for every matrix of Theorem
-/

noncomputable section
open Filter
open scoped Topology
namespace LambertDigits.Pisot.Transfer

theorem matrix_frame_alphabet {q : ℕ}
    {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ} (hA : IsPisotMatrix A β)
    (J : ℕ) (hJ : 0 < J) :
    ∃ K : ℕ → ℕ,
      (∀ r, 1 ≤ K r) ∧
      (∀ r θ, (LambertDigits.Pisot.Geometry.cubeFrameAlphabet A J hJ r θ).card ≤ K r) ∧
      Tendsto (fun r : ℕ => Real.logb 2 (K r : ℝ) / (r : ℝ))
        atTop (𝓝 (Real.logb 2 β)) := by
  obtain ⟨D⟩ := hA.exists_spectralData
  exact exists_frame_alphabet_of_stableSplit A β hA.1
    D.toStableEigenlinesDecomposition J hJ

end LambertDigits.Pisot.Transfer

#print axioms LambertDigits.Pisot.Transfer.matrix_frame_alphabet
