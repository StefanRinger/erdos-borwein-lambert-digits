import LambertDigits.Foundations.Analytic.ComplexMatrixSpectralTail
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.PaperGraphMoment

noncomputable section
open Finset Filter LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations LambertDigits.Correlation.Construction LambertDigits.Correlation.Construction.ComplexGraph
open scoped Classical
namespace LambertDigits.Foundations.Analytic

/-- Paper: as:norm, the actual complex nonbacktracking matrix obeys the printed spectral exceptional-origin estimate, with the absolute constant and interval exponent preceding W and all origins.
-/
theorem paperGraphSpectralTail :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∃ A₀ : ℕ, 1000 ≤ A₀ ∧
      ∀ (W : ℝ) (hW : 1 ≤ W), ∀ᶠ L : ℝ in atTop,
      ∀ (h l b : ℕ) (hh : 0 < h) (hl : 0 < l)
        (hshift : (h : ℝ) ≤ L ^ (1 / 100 : ℝ))
        (hlsmall : (l : ℝ) ≤ L ^ (1 / 100 : ℝ)) (hL : 1 ≤ L)
        (η : ℝ), 0 < η → η ≤ 1 →
      ∀ (j : ℤ) (ξ : ℕ → ℕ → ℂ), (∀ d q, ‖ξ d q‖ ≤ 1) →
      ∀ (a : ℤ) (N : ℕ), Real.exp (L ^ A₀ / 2) ≤ (N : ℝ) →
        uniformAverage (fun x : Fin N =>
          if Real.exp 1 * (Real.exp (4 * primeSupplyCount W L) *
              (C₂ * Real.sqrt W) ^ primeSupplyCount W L) <
            complexMatrixSpectralRadius
              (graphMatrix h l b W L η j hh hL hW hshift ξ
                (a + (x.val : ℤ)) (a + (x.val : ℤ)))
          then (1:ℝ) else 0) ≤ Real.exp (-(2 * ⌊L⌋₊ : ℕ)) := by
  obtain ⟨C₂,hC₂,A₀,hA₀,hall⟩ := LambertDigits.Correlation.Construction.paperGraphMoment
  refine ⟨C₂,hC₂,A₀,hA₀,?_⟩
  intro W hW
  filter_upwards [hall W hW] with L hmoment
  intro h l b hh hl hshift hlsmall hL η hη hηone j ξ hξ a N hN
  have hk : 0 < ⌊L⌋₊ := (by omega : 0 < (1:ℕ)).trans_le ((Nat.one_le_floor_iff L).mpr hL)
  have hNpos : 0 < N := by
    have hn : (0:ℝ)<N := (Real.exp_pos _).trans_le hN
    exact_mod_cast hn
  letI : Nonempty (Fin N) := ⟨⟨0,hNpos⟩⟩
  have hm := (hmoment h l b hh hl hshift hlsmall hL η hη hηone j ξ hξ).2 a N hN
  have hWpos : 0 < W := zero_lt_one.trans_le hW
  have hB : 0 < Real.exp (4 * primeSupplyCount W L) *
      (C₂ * Real.sqrt W) ^ primeSupplyCount W L := by positivity
  have ht := finiteLawComplexMatrixSpectralTail (FiniteLaw.uniform (Fin N))
    (fun x : Fin N => graphMatrix h l b W L η j hh hL hW hshift ξ
      (a+(x.val:ℤ)) (a+(x.val:ℤ))) ⌊L⌋₊ hk _ hB (by
        simpa only [FiniteLaw.uniform_average, graphIntegerMoment] using hm)
  simpa only [FiniteLaw.probability, FiniteLaw.uniform_average] using ht

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.paperGraphSpectralTail
