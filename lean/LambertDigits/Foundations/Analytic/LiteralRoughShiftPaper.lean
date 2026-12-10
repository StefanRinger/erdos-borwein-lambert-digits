import LambertDigits.Foundations.Analytic.LiteralRoughShiftKernel
import LambertDigits.Foundations.Analytic.LiteralRoughShiftPrefix

/-! the literal weighted rough-shift estimate of  Lemma.
-/

noncomputable section
namespace LambertDigits.Foundations.Analytic
open LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations Finset Filter
open scoped Classical BigOperators

open LambertDigits.Correlation.Construction

/-- Paper: as:rough, with the printed A₀, J, eta, real Y,
closed roughness threshold and the actual progression-restricted finite sum.
Only the short-sum estimate at the used pair (D,Y) is required, so the printed
permission to impose SI only on nonempty consumed pieces is retained.
The upper-good residue hypothesis is retained in the type but is not consumed
by the stronger symmetric finite estimate.
-/
theorem literalWeightedRoughShiftsPaperScale :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (A₀ : ℕ), 1000 ≤ A₀ → ∀ (W : ℝ), 10 ≤ W →
      let J := primeSupplyCount W L
      let η := Real.exp (-(J : ℝ))
      ∀ (x B₀ Y : ℝ), Real.exp (L ^ A₀) ≤ x → 1 ≤ B₀ →
      ∀ (f g : ℕ → ℂ), OneBounded f → OneBounded g →
      ∀ (Z : Finset ℕ) (c : ℕ → ℂ) (D h ℓ : ℕ) (b₀ : ℤ),
      1 ≤ h → (h : ℝ) ≤ L ^ (1 / 100 : ℝ) →
      1 ≤ ℓ → (ℓ : ℝ) ≤ L ^ (1 / 100 : ℝ) →
      Real.exp (L ^ (199 / 200 : ℝ)) / 2 ≤ (D : ℝ) →
      (D : ℝ) ≤ Real.exp (2 * L) →
      x * Real.exp (-η) ≤ Y → Y ≤ x * Real.exp (2 * L) →
      (∀ z ∈ Z, D ≤ z ∧ z < 2 * D ∧
        ∀ p : ℕ, p.Prime → (p : ℝ) ≤ Real.exp (L ^ (99 / 100 : ℝ)) → ¬p ∣ z) →
      (∀ z ∈ Z, ‖c z‖ ≤ 1) →
      ((∀ α : ℝ, originalShortIntervalSum f D Y α ≤
          B₀ * Y * (D : ℝ) * L ^ (-4 / 5 : ℝ)) ∨
        ((∀ α : ℝ, originalShortIntervalSum g D Y α ≤
            B₀ * Y * (D : ℝ) * L ^ (-4 / 5 : ℝ)) ∧
          ∀ z ∈ Z, ∀ z' ∈ Z, (z : ZMod ℓ) = (z' : ZMod ℓ))) →
      ‖(∑ v ∈ (Icc 1 ⌊Y⌋₊).filter (fun v : ℕ => (v : ZMod ℓ) = (b₀ : ZMod ℓ)),
        ∑ z ∈ Z, (c z / (z : ℂ)) * (f v * g (v + h * z))) / (Y : ℂ)‖ ≤
        C * (1 + B₀) * (1 + (h : ℝ)) * L ^ (-21 / 20 : ℝ) := by
  obtain ⟨C, hC, hrough⟩ := literalWeightedRoughShifts
  refine ⟨C, hC, ?_⟩
  filter_upwards [hrough, eventually_ge_atTop (1 : ℝ)] with L hrough hL
  intro A₀ hA₀ W _hW
  dsimp only
  intro x B₀ Y hx hB₀ f g hf hg Z c D h ℓ b₀ hhpos hh hℓpos _hℓ hDlo hDhi hYlo hYhi hZ hc hsi
  letI : NeZero ℓ := ⟨by omega⟩
  have hx1000 : Real.exp (L ^ (1000 : ℝ)) ≤ x := by
    have hp : L ^ (1000 : ℝ) ≤ L ^ A₀ := by
      rw [Real.rpow_ofNat]
      exact pow_le_pow_right₀ hL hA₀
    exact (Real.exp_le_exp.mpr hp).trans hx
  have hη : Real.exp (-(primeSupplyCount W L : ℝ)) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (neg_nonpos.mpr (Nat.cast_nonneg _))
  have hZ' : ∀ z ∈ Z, D ≤ z ∧ z < D + D ∧
      HasNoPrimeFactorBelow (Real.exp (L ^ (99 / 100 : ℝ))) z := by
    intro z hz
    refine ⟨(hZ z hz).1, by simpa only [two_mul] using (hZ z hz).2.1, ?_⟩
    intro p hp hsmall
    exact (hZ z hz).2.2 p hp hsmall.le
  have hsi' :
      (∀ α : ℝ, originalShortIntervalSum f D Y α ≤ B₀ * Y * (D : ℝ) * L ^ (-4 / 5 : ℝ)) ∨
      (∀ α : ℝ, originalShortIntervalSum g D Y α ≤ B₀ * Y * (D : ℝ) * L ^ (-4 / 5 : ℝ)) := by
    rcases hsi with hleft | hright
    · exact Or.inl hleft
    · exact Or.inr hright.1
  have hb := hrough f g hf hg Z c D h ℓ (b₀ : ZMod ℓ) Y B₀ x
    (Real.exp (-(primeSupplyCount W L : ℝ))) (by omega) hh (by linarith)
    hη hx1000 hDlo hDhi hYlo hYhi hZ' hc hsi'
  have he := roughProgressionPrefixEq f g Z c h ℓ b₀ Y
  simpa only [he] using hb

/-- Paper: as:rough, the same literal progression-restricted
sum under the displayed scale L^A₀≤log x, on its positive real domain.
-/
theorem literalWeightedRoughShiftsLogScale :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (A₀ : ℕ), 1000 ≤ A₀ → ∀ (W : ℝ), 10 ≤ W →
      let J := primeSupplyCount W L
      let η := Real.exp (-(J : ℝ))
      ∀ (x B₀ Y : ℝ), 0 < x → L ^ A₀ ≤ Real.log x → 1 ≤ B₀ →
      ∀ (f g : ℕ → ℂ), OneBounded f → OneBounded g →
      ∀ (Z : Finset ℕ) (c : ℕ → ℂ) (D h ℓ : ℕ) (b₀ : ℤ),
      1 ≤ h → (h : ℝ) ≤ L ^ (1 / 100 : ℝ) →
      1 ≤ ℓ → (ℓ : ℝ) ≤ L ^ (1 / 100 : ℝ) →
      Real.exp (L ^ (199 / 200 : ℝ)) / 2 ≤ (D : ℝ) →
      (D : ℝ) ≤ Real.exp (2 * L) →
      x * Real.exp (-η) ≤ Y → Y ≤ x * Real.exp (2 * L) →
      (∀ z ∈ Z, D ≤ z ∧ z < 2 * D ∧
        ∀ p : ℕ, p.Prime → (p : ℝ) ≤ Real.exp (L ^ (99 / 100 : ℝ)) → ¬p ∣ z) →
      (∀ z ∈ Z, ‖c z‖ ≤ 1) →
      ((∀ α : ℝ, originalShortIntervalSum f D Y α ≤
          B₀ * Y * (D : ℝ) * L ^ (-4 / 5 : ℝ)) ∨
        ((∀ α : ℝ, originalShortIntervalSum g D Y α ≤
            B₀ * Y * (D : ℝ) * L ^ (-4 / 5 : ℝ)) ∧
          ∀ z ∈ Z, ∀ z' ∈ Z, (z : ZMod ℓ) = (z' : ZMod ℓ))) →
      ‖(∑ v ∈ (Icc 1 ⌊Y⌋₊).filter (fun v : ℕ => (v : ZMod ℓ) = (b₀ : ZMod ℓ)),
        ∑ z ∈ Z, (c z / (z : ℂ)) * (f v * g (v + h * z))) / (Y : ℂ)‖ ≤
        C * (1 + B₀) * (1 + (h : ℝ)) * L ^ (-21 / 20 : ℝ) := by
  obtain ⟨C, hC, hrough⟩ := literalWeightedRoughShiftsPaperScale
  refine ⟨C, hC, ?_⟩
  filter_upwards [hrough] with L hrough
  intro A₀ hA₀ W hW
  dsimp only
  intro x B₀ Y hxpos hxlog hB₀ f g hf hg Z c D h ℓ b₀ hhpos hh hℓpos hℓ
    hDlo hDhi hYlo hYhi hZ hc hsi
  have hx : Real.exp (L ^ A₀) ≤ x := by
    simpa only [Real.exp_log hxpos] using Real.exp_le_exp.mpr hxlog
  exact hrough A₀ hA₀ W hW x B₀ Y hx hB₀ f g hf hg Z c D h ℓ b₀
    hhpos hh hℓpos hℓ hDlo hDhi hYlo hYhi hZ hc hsi

#print axioms literalWeightedRoughShiftsPaperScale
#print axioms literalWeightedRoughShiftsLogScale
end LambertDigits.Foundations.Analytic
