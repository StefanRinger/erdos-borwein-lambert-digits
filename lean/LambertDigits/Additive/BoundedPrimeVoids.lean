import LambertDigits.Additive.TruncatedPhaseVoid
import LambertDigits.Additive.PhaseCountSummation

/-! # Closed nonvalue bounds for bounded prime values

The fixed truncation is removed only after its actual arithmetic dyadic
bound has been proved.  All limits run through real scales.
-/
noncomputable section
open Filter Finset Real LambertDigits.Arithmetic.Model LambertDigits.Additive.Model
open scoped Classical BigOperators Topology
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), removal
of the genuine prime-preserving truncation gives the original arithmetic
phase nonvalue bound on every real dyadic scale. -/
theorem phaseVoidDyadicLower {w : ℕ → ℕ} (hw : additive w) (C : ℕ)
    (hC : ∀ p : ℕ, p.Prime → w p ≤ C) (hCpos : 0 < C)
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (Active.primeSet w))
    {g : ℕ} (hg : 0 < g) (hs : Summable (primeResidueErrorWeight w g))
    (b : Fin g) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ Y : ℝ in atTop,
      Real.exp (-(g : ℝ)*shiftResidueDensity w g b)/(g : ℝ)-ε ≤
        (phaseDyadicVoidCount w g b Y : ℝ)/Y := by
  have hr := (Real.continuous_exp.tendsto _ |>.comp
    ((truncationResidueDensityTendsto hw hg hs b).const_mul (-(g : ℝ)))).div_const (g : ℝ)
  have he := hr.sub (LambertDigits.Binary.badTypeError_diagonal_tendsto_zero.const_mul 2)
  simp only [mul_zero,sub_zero] at he
  have hlarge := he.eventually_const_lt (by linarith :
    Real.exp (-(g : ℝ)*shiftResidueDensity w g b)/(g : ℝ)-ε/2 <
      Real.exp (-(g : ℝ)*shiftResidueDensity w g b)/(g : ℝ))
  obtain ⟨P,hP,hPone⟩ := (hlarge.and (eventually_ge_atTop (1 : ℕ))).exists
  filter_upwards [Active.truncatedPhaseVoidDyadicLower w C P (2*P) hC hCpos
      (by omega) hdiv hg hs b (ε/2) (by positivity),
    eventually_ge_atTop (1 : ℝ)] with Y htrunc hY
  have hYpos : 0 < Y := by linarith
  have ht := primePreservingPhaseVoidTransfer hw P (2*P) g b hY
  have hd := div_le_div_of_nonneg_right ht hYpos.le
  have heq : ((phaseDyadicVoidCount (primePreservingTruncation w P (2*P)) g b Y : ℝ)-
      2*Y*Delta P (2*P))/Y =
      (phaseDyadicVoidCount (primePreservingTruncation w P (2*P)) g b Y : ℝ)/Y-
      2*Delta P (2*P) := by field_simp
  rw [heq] at hd
  simp only [Function.comp_apply,neg_mul] at hP ⊢
  linarith only [hP,htrunc,hd]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the
paper's normalization g/Y, simultaneously for every actual residue. -/
theorem phaseVoidDyadicLowerUniform {w : ℕ → ℕ} (hw : additive w) (C : ℕ)
    (hC : ∀ p : ℕ, p.Prime → w p ≤ C) (hCpos : 0 < C)
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (Active.primeSet w))
    {g : ℕ} (hg : 0 < g) (hs : Summable (primeResidueErrorWeight w g))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ Y : ℝ in atTop, ∀ b : Fin g,
      Real.exp (-(g : ℝ)*shiftResidueDensity w g b)-ε ≤
        (g : ℝ)/Y*(phaseDyadicVoidCount w g b Y : ℝ) := by
  have hgR : (0 : ℝ) < g := by exact_mod_cast hg
  have hall := Filter.eventually_all.mpr (fun b : Fin g =>
    phaseVoidDyadicLower hw C hC hCpos hdiv hg hs b (ε/(g : ℝ)) (by positivity))
  filter_upwards [hall] with Y hY b
  have h := mul_le_mul_of_nonneg_left (hY b) hgR.le
  convert h using 1 <;> field_simp <;> ring

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the
arithmetic gcd of divergent prime colours gives all claimed nonvalue
lower bounds, with the explicit constant and its e^{-1} lower bound. -/
theorem boundedPrimeVoidBounds {w : ℕ → ℕ} (hw : additive w) (C : ℕ)
    (hCpos : 1 ≤ C) (hC : ∀ p : ℕ, p.Prime → w p ≤ C)
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (Active.primeSet w)) :
    let g := activePrimeGcd w C
    (∀ ε : ℝ, 0 < ε → ∀ᶠ Y : ℝ in atTop, ∀ b : Fin g,
      Real.exp (-(g : ℝ)*shiftResidueDensity w g b)-ε ≤
        (g : ℝ)/Y*(phaseDyadicVoidCount w g b Y : ℝ)) ∧
    dyadicLowerBound w (phaseVoidConstant w g) ∧
    globalLowerBound w (phaseVoidConstant w g) ∧
    Real.exp (-1) ≤ phaseVoidConstant w g := by
  let g := activePrimeGcd w C
  have hg : 0 < g := (activePrimeGcdPosLe w C hC (activePrimeWeightNotSummable w hdiv)).1
  have hs : Summable (primeResidueErrorWeight w g) := exceptionalPrimeReciprocalsSummable w C hC
  have hphase := phaseVoidDyadicLowerUniform hw C hC hCpos hdiv hg hs
  have hdyad := phaseVoidDyadicLowerFromPhases w hg hphase
  exact ⟨hphase,hdyad,voidPrefixLowerOfDyadic w _ hdyad,phaseVoidConstantLower hw hg hs⟩

end LambertDigits.Additive
#print axioms LambertDigits.Additive.phaseVoidDyadicLower
#print axioms LambertDigits.Additive.boundedPrimeVoidBounds
