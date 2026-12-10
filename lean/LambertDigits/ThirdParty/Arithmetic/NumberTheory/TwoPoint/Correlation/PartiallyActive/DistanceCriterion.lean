/- Module paths and namespaces were relocated; see PROVENANCE.md. -/

import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.Assumptions
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.Normalization
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.ScaleGeometry
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.RandomCompletion
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.TopPrefix

/-! # Assembly of the free distance criterion

The proof adapts the prefix assembly in `Correlation/TopPrefix.lean`. Both factors
are independently completed; the good factor is selected by its distance
bound. No prime-value or density prescription is imposed here.
-/

namespace LambertDigits.Correlation.Construction

open LambertDigits.Correlation.Interface
open LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations

noncomputable section

/-- Paper: prop:AS-distance (Proposition E.12). Assembly from the explicitly
named short-interval contract and the existing free-scale Proposition P. -/
theorem distanceCriterion_of_si (hsi : DistanceSIInput) (hP : PropP) :
    DistanceCriterion := by
  obtain ⟨B₀, Lsi, hB₀, hLsi, hSI⟩ := hsi
  obtain ⟨A₀, τ, Cₚ, Lₚ, hA₀, hτ, hτsmall, hCₚ, hLₚ, hPbound⟩ := hP
  obtain ⟨Lg, hLg, hgeom⟩ := freeScaleGeometry A₀ hA₀
  let C : ℝ := Cₚ * (1 + B₀) + 16
  have hBone : 0 < 1 + B₀ := by linarith
  have hC : 0 < C := by dsimp [C]; nlinarith [mul_pos hCₚ hBone]
  refine ⟨A₀, τ, C, max Lsi (max Lg Lₚ), hA₀, hτ, hτsmall, hC,
    hLsi.trans (le_max_left _ _), ?_⟩
  intro L hL X hX hscale x hxlo hxhi gMinus gPlus hgMinus hgPlus hdist
    h ℓ b hh hhmax hℓ hℓmax
  have hLsi' : Lsi ≤ L := (le_max_left _ _).trans hL
  have hLgp : max Lg Lₚ ≤ L := (le_max_right _ _).trans hL
  have hLg' : Lg ≤ L := (le_max_left _ _).trans hLgp
  have hLp' : Lₚ ≤ L := (le_max_right _ _).trans hLgp
  have hLtwo : 2 ≤ L := hLsi.trans hLsi'
  have hLone : 1 ≤ L := by linarith
  have hLpos : 0 < L := by linarith
  obtain ⟨houter, hprefix, hgap⟩ := hgeom L X hLg' hX hscale
  have hxpos : 0 < x := (div_pos (Real.sqrt_pos.mpr hX) (by norm_num)).trans_le hxlo
  have hright : 0 ≤ C * L ^ (-τ) := by positivity
  rcases positiveMultiplicative_one_cases hgMinus with hmzero | hmone
  · rw [progressionSum_zero_left gPlus (fun n hn => positiveMultiplicative_zero hgMinus hmzero hn),
      norm_zero, zero_div]
    exact hright
  rcases positiveMultiplicative_one_cases hgPlus with hpzero | hpone
  · rw [progressionSum_zero_right gMinus (fun n hn => positiveMultiplicative_zero hgPlus hpzero hn),
      norm_zero, zero_div]
    exact hright
  let fMinus := zeroNormalize gMinus
  let fPlus := zeroNormalize gPlus
  have hfMinus : UnitBoundedMultiplicative fMinus :=
    zeroNormalize_multiplicative hgMinus hmone
  have hfPlus : UnitBoundedMultiplicative fPlus :=
    zeroNormalize_multiplicative hgPlus hpone
  have hdist' : DistanceLowerBound fMinus (X ^ (2 : ℕ))
      ((2 * L) ^ (5 : ℕ)) (24 * Real.log L) ∨
      DistanceLowerBound fPlus (X ^ (2 : ℕ))
      ((2 * L) ^ (5 : ℕ)) (24 * Real.log L) :=
    hdist.imp distanceLowerBound_zeroNormalize distanceLowerBound_zeroNormalize
  have hmain : ‖pPrefix fMinus fPlus h ℓ b x‖ ≤
      Cₚ * (1 + B₀) * x * L ^ (-τ) +
        4 * ((⌊x⌋₊ + h : ℕ) : ℝ) / (⌊L⌋₊ : ℝ) := by
    apply prefix_independent_completion_transfer fMinus fPlus hfMinus hfPlus
      L x hLone h ℓ b (Cₚ * (1 + B₀) * x * L ^ (-τ))
    intro ω₁ ω₂
    have hrMinus := randomCompletion_unitBoundedMultiplicative fMinus hfMinus
      (completionPrimes L) ω₁
    have hrPlus := randomCompletion_unitBoundedMultiplicative fPlus hfPlus
      (completionPrimes L) ω₂
    apply hPbound L hLp' x (hprefix.trans hxlo) h ℓ b hh hhmax hℓ hℓmax
      _ _ hrMinus hrPlus
      (randomCompletion_powerOnReserveInterval fMinus hfMinus.2.1 L ω₁)
      (randomCompletion_powerOnReserveInterval fPlus hfPlus.2.1 L ω₂) B₀ hB₀
    intro η hηlo hηhi
    rcases hdist' with hm | hp
    · exact Or.inl (hSI L hLsi' X houter fMinus _ hfMinus hrMinus
        (fun p hp hP => randomCompletion_prime_outside fMinus (completionPrimes L) ω₁ hp hP)
        hm x hxlo hxhi η hηlo hηhi)
    · exact Or.inr (hSI L hLsi' X houter fPlus _ hfPlus hrPlus
        (fun p hp hP => randomCompletion_prime_outside fPlus (completionPrimes L) ω₂ hp hP)
        hp x hxlo hxhi η hηlo hηhi)
  have herr := topPrefix_completion_error hLtwo hxpos.le (hhmax.trans (hgap.trans hxlo))
  have hinv := topPrefix_inverse_le_saving hLone (show τ ≤ 1 by linarith)
  have herr' : 16 * x / L ≤ 16 * x * L ^ (-τ) := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hinv (by positivity)
  have hfull : ‖pPrefix fMinus fPlus h ℓ b x‖ ≤ C * x * L ^ (-τ) := by
    calc
      _ ≤ Cₚ * (1 + B₀) * x * L ^ (-τ) +
          4 * ((⌊x⌋₊ + h : ℕ) : ℝ) / (⌊L⌋₊ : ℝ) := hmain
      _ ≤ Cₚ * (1 + B₀) * x * L ^ (-τ) + 16 * x / L := add_le_add (le_refl _) herr
      _ ≤ Cₚ * (1 + B₀) * x * L ^ (-τ) + 16 * x * L ^ (-τ) := add_le_add (le_refl _) herr'
      _ = C * x * L ^ (-τ) := by dsimp [C]; ring
  have heq : pPrefix fMinus fPlus h ℓ b x =
      progressionCorrelationSum gMinus gPlus 0 (h : ℤ) b ℓ 0 ⌊x⌋₊ :=
    progressionSum_zeroNormalize gMinus gPlus 0 (h : ℤ) b ℓ 0 ⌊x⌋₊
  rw [heq] at hfull
  apply (div_le_iff₀ hxpos).mpr
  calc
    _ ≤ C * x * L ^ (-τ) := hfull
    _ = _ := by ring

#check @distanceCriterion_of_si
#print axioms distanceCriterion_of_si

end
end LambertDigits.Correlation.Construction
