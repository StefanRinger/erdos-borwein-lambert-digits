import LambertDigits.Additive.ActiveColoredWildLowerIntensity
import LambertDigits.Additive.ActiveColoredUpperIntensity

/-! # The real unfiltered phase intensity after both fixed cuts are removed -/

noncomputable section
open Filter Finset Real LambertDigits.Arithmetic.Model LambertDigits.Additive.Model LambertDigits.Arithmetic.Model.ModelImport LambertDigits.Sieve.PrimeClasses
open scoped BigOperators Classical Topology
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The fixed incidence filter can only lower the actual first intensity;
it changes neither the source law nor the phase-cell denominator. -/
theorem coloredWildPhaseIntensityLe (w : ℕ → ℕ) (P₁ k₁ C cap : ℕ) (upper : ℝ)
    (ds T primes : Finset ℕ) (hC : ∀ p ∈ primes, w p ≤ C) (x₀ ell L Q : ℕ)
    (hQ : 0 < Q) {g : ℕ} (hg : 0 < g) (hx : x₀ ≤ ell) (hphase : g ∣ ell - x₀)
    (b : Fin g) {N ξ : ℝ}
    (K : ∀ a : Fin Q, ColorModelCoupling N ξ Q T primes (valueColor w C primes hC) a)
    (read : Fin Q → ℕ → Prop) :
    (coloredWildPhaseField w P₁ k₁ C cap upper ds T primes hC x₀ ell L Q hQ hg hx hphase b K read).b ≤
      (coloredPhaseField w C cap upper ds T primes hC x₀ ell L Q hQ hg hx hphase b K read).b := by
  rw [coloredWildPhaseIntensityEq, coloredPhaseIntensityEq]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply sum_le_sum
  intro a ha
  let f := fun nz : ℕ × (Offset T × Fin (C + 1) → ℕ) =>
    ((∑ t : Offset T,
      (coloredWildModelPhaseTargets w P₁ k₁ C cap upper ds T x₀ ell L Q a.val g b (read a) nz t).card : ℕ) : ℝ)
  let F := fun nz : ℕ × (Offset T × Fin (C + 1) → ℕ) =>
    ((∑ t : Offset T,
      (coloredModelPhaseTargets w C cap upper ds T x₀ ell L Q a.val g b (read a) nz t).card : ℕ) : ℝ)
  have hpoint (nz) : f nz ≤ F nz := by
    dsimp only [f, F]
    exact_mod_cast sum_le_sum (s := (univ : Finset (Offset T)))
      (fun t _ => card_filter_le
        (coloredModelPhaseTargets w C cap upper ds T x₀ ell L Q a.val g b (read a) nz t) _)
  have hbound (nz) : F nz ≤ (T.card : ℝ) * (phaseCells ds x₀ ell a.val g b).card := by
    dsimp only [F]
    calc
      _ ≤ ((∑ _t : Offset T, (phaseCells ds x₀ ell a.val g b).card : ℕ) : ℝ) := by
        exact_mod_cast sum_le_sum (s := (univ : Finset (Offset T))) (fun t _ =>
          card_le_card (coloredPhaseTargetsSubset w ds x₀ ell L Q a.val g b (read a) t.val _))
      _ = _ := by simp
  simp_rw [← Nat.cast_sum]
  apply (K a).law.mean_le_mean f F
  · exact (K a).law.mean_summable_bounded _ _ (fun _ => Nat.cast_nonneg _)
      (fun nz => (hpoint nz).trans (hbound nz))
  · exact (K a).law.mean_summable_bounded _ _ (fun _ => Nat.cast_nonneg _) hbound
  · exact hpoint

namespace Active

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The actual unfiltered lower intensity has no fixed wild-error remainder:
that cutoff is chosen before the real scale, then discarded by monotonicity. -/
theorem coloredFieldLowerIntensityEventually {w : ℕ → ℕ} (hw : additive w)
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w)) (C Csmall : ℕ)
    (hC : ∀ p : ℕ, p.Prime → w p ≤ C) (hCpos : 0 < C) (hCC : C ≤ Csmall)
    (hpow : ∀ p v : ℕ, p.Prime → 1 ≤ v → w (p ^ v) ≤ Csmall * v)
    {g : ℕ} (hg : 0 < g) (hs : Summable (primeResidueErrorWeight w g))
    {η : ℝ} (hη : 0 < η) (hηhalf : η ≤ 1 / 2) (b : Fin g) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ Y : ℝ in atTop, ∀ K : ColoredFieldCouplings w C Csmall g hC Y,
      (g : ℝ) * shiftResidueDensity w g b - ε ≤
        (coloredField w C Csmall hC hg η Y K
          (fun a => ¬smallSaturationFailure w Csmall g Y a.val) b).b := by
  have htail := LambertDigits.Binary.badTypeError_diagonal_tendsto_zero.const_mul (12 * (g : ℝ))
  simp only [mul_zero] at htail
  obtain ⟨P₁, hP₁⟩ := (htail.eventually_lt_const (by linarith : (0 : ℝ) < ε / 2)).exists
  filter_upwards [coloredWildFieldLowerIntensityEventually hw hdiv C Csmall hC hCpos hCC hpow
    hg hs hη hηhalf P₁ (2 * P₁) b (by linarith : 0 < ε / 2)] with Y hY K
  have h := hY K
  have hmono := coloredWildPhaseIntensityLe w P₁ (2 * P₁) C (cap w Y) (windowUpper w Y)
    (phaseWordSet w η Y) (offsets w Csmall g Y) (primeWindow w Y) (activeWindowColorBound hC Y)
    (margin w Csmall Y) (wordLength w Csmall g Y) (phaseReadLength w Csmall g Y)
    (modulus w Y) (modulusPos w Y) hg (by unfold wordLength; omega)
    (phaseLengthDivisible w Csmall g Y) b K
    (phaseReadMask w Csmall g η Y (fun a => ¬smallSaturationFailure w Csmall g Y a.val))
  change (coloredWildField w P₁ (2 * P₁) C Csmall hC hg η Y K
    (fun a => ¬smallSaturationFailure w Csmall g Y a.val) b).b ≤
      (coloredField w C Csmall hC hg η Y K
        (fun a => ¬smallSaturationFailure w Csmall g Y a.val) b).b at hmono
  linarith

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The actual unfiltered lower intensity is simultaneous over all finitely
many phases and genuine coupling families at every large real scale. -/
theorem coloredFieldLowerIntensityUniform {w : ℕ → ℕ} (hw : additive w)
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w)) (C Csmall : ℕ)
    (hC : ∀ p : ℕ, p.Prime → w p ≤ C) (hCpos : 0 < C) (hCC : C ≤ Csmall)
    (hpow : ∀ p v : ℕ, p.Prime → 1 ≤ v → w (p ^ v) ≤ Csmall * v)
    {g : ℕ} (hg : 0 < g) (hs : Summable (primeResidueErrorWeight w g))
    {η : ℝ} (hη : 0 < η) (hηhalf : η ≤ 1 / 2) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ Y : ℝ in atTop, ∀ K : ColoredFieldCouplings w C Csmall g hC Y, ∀ b : Fin g,
      (g : ℝ) * shiftResidueDensity w g b - ε ≤
        (coloredField w C Csmall hC hg η Y K
          (fun a => ¬smallSaturationFailure w Csmall g Y a.val) b).b := by
  have h : ∀ᶠ Y : ℝ in atTop, ∀ b : Fin g, ∀ K : ColoredFieldCouplings w C Csmall g hC Y,
      (g : ℝ) * shiftResidueDensity w g b - ε ≤
        (coloredField w C Csmall hC hg η Y K
          (fun a => ¬smallSaturationFailure w Csmall g Y a.val) b).b :=
    Filter.eventually_all.mpr (fun b => coloredFieldLowerIntensityEventually hw hdiv
      C Csmall hC hCpos hCC hpow hg hs hη hηhalf b hε)
  filter_upwards [h] with Y hY K b
  exact hY b K

end Active
end LambertDigits.Additive
