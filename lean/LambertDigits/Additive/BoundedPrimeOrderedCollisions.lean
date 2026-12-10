import LambertDigits.Additive.ActiveFilteredCollisions
import LambertDigits.Additive.TruncationResidueDensity
import LambertDigits.Additive.PhaseConstants

/-! # Closed original ordered-collision bounds for bounded prime values -/
noncomputable section
open Filter Finset Real LambertDigits.Arithmetic.Model LambertDigits.Additive.Model
open scoped Classical Topology BigOperators
namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), removal of the fixed genuine truncation and its incidence-wise wild filter recovers the exact original ordered-collision constant. -/
theorem truncatedFilteredCollisionConstantTendsto {w : ℕ → ℕ} (hw : additive w)
    {g : ℕ} (hg : 0 < g) (hs : Summable (primeResidueErrorWeight w g)) :
    Tendsto (fun P : ℕ => Active.filteredCollisionConstant
      (primePreservingTruncation w P (2*P)) P (2*P) g)
      atTop (𝓝 (phaseCollisionConstant w g)) := by
  have hr (b : Fin g) : Tendsto (fun P : ℕ => Active.filteredPhaseRate
      (primePreservingTruncation w P (2*P)) P (2*P) g b) atTop
      (𝓝 ((g : ℝ)*shiftResidueDensity w g b)) := by
    have h := ((truncationResidueDensityTendsto hw hg hs b).const_mul (g : ℝ)).sub
      (LambertDigits.Binary.badTypeError_diagonal_tendsto_zero.const_mul (12*(g : ℝ)))
    have hmax := (tendsto_const_nhds (x := (0 : ℝ))).max h
    have hnonneg : 0 ≤ (g : ℝ)*shiftResidueDensity w g b :=
      mul_nonneg (Nat.cast_nonneg _) (shiftResidueDensityBounds hw hg hs b).1
    simpa only [Active.filteredPhaseRate,mul_zero,sub_zero,max_eq_right hnonneg] using hmax
  have h := (tendsto_finsetSum (univ : Finset (Fin g)) (fun b _ => (hr b).pow 2)).div_const (g : ℝ)
  have he : (∑ b : Fin g, ((g : ℝ)*shiftResidueDensity w g b)^2)/(g : ℝ) =
      phaseCollisionConstant w g := by
    have hgR : (g : ℝ) ≠ 0 := by exact_mod_cast hg.ne'
    simp_rw [mul_pow]
    rw [←mul_sum]
    unfold phaseCollisionConstant
    field_simp
  simpa only [he,Active.filteredCollisionConstant] using h

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), each fixed actual prime-preserving truncation gives a genuine original-w cumulative ordered-pair lower bound. -/
theorem truncatedOriginalOrderedCollisionLower {w : ℕ → ℕ} (hw : additive w)
    (C P k : ℕ) (hC : ∀ p : ℕ, p.Prime → w p ≤ C) (hCpos : 0 < C) (hk : 1 ≤ k)
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (Active.primeSet w))
    {g : ℕ} (hg : 0 < g) (hs : Summable (primeResidueErrorWeight w g))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop,
      (Active.filteredCollisionConstant (primePreservingTruncation w P k) P k g-ε)*X ≤
        cumulativeOrderedPairs w X := by
  let f := primePreservingTruncation w P k
  let Csmall := primePreservingBound w C P k
  have hprime : ∀ p : ℕ, p.Prime → f p=w p :=
    fun p hp => primePreservingTruncationPrime w P hk hp
  have hfC : ∀ p : ℕ, p.Prime → f p ≤ C := fun p hp => by rw [hprime p hp]; exact hC p hp
  have hsf : Summable (primeResidueErrorWeight f g) := by
    rw [primePreservingResidueError hprime g]
    exact hs
  exact Active.filteredCollisionCumulativeLower (primePreservingTruncationAdditive w P k)
    P k C Csmall hfC hCpos (primePreservingBoundLower w C P k).1 (primePreservingBoundLower w C P k).2
    (primePreservingTruncationLinearBound w C P k hC)
    (fun n hn hgood => primePreservingTruncationAgrees hw P k hn.ne' hgood)
    (primePreservingDivergence hprime hdiv) hg hsf ε hε

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the exact ordered-collision constant holds for the original function at every sufficiently large real prefix endpoint. -/
theorem orderedCollisionPrefixLower {w : ℕ → ℕ} (hw : additive w)
    (C : ℕ) (hC : ∀ p : ℕ, p.Prime → w p ≤ C) (hCpos : 0 < C)
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (Active.primeSet w))
    {g : ℕ} (hg : 0 < g) (hs : Summable (primeResidueErrorWeight w g))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, (phaseCollisionConstant w g-ε)*X ≤ cumulativeOrderedPairs w X := by
  have hclose := (truncatedFilteredCollisionConstantTendsto hw hg hs).eventually_const_lt
    (by linarith : phaseCollisionConstant w g-ε/2 < phaseCollisionConstant w g)
  obtain ⟨P,hP,hPone⟩ := (hclose.and (eventually_ge_atTop (1 : ℕ))).exists
  filter_upwards [truncatedOriginalOrderedCollisionLower hw C P (2*P) hC hCpos (by omega)
    hdiv hg hs (ε/2) (by positivity),eventually_ge_atTop (0 : ℝ)] with X hcut hX
  exact (mul_le_mul_of_nonneg_right (by linarith : phaseCollisionConstant w g-ε ≤
    Active.filteredCollisionConstant (primePreservingTruncation w P (2*P)) P (2*P) g-ε/2) hX).trans hcut

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), bounded prime values and divergent active reciprocal sum imply the stated original ordered-pair lower bound and its constant at least one, without any coupling or intensity hypothesis. -/
theorem boundedPrimeOrderedCollisions {w : ℕ → ℕ} (hw : additive w) (C : ℕ)
    (hCpos : 1 ≤ C) (hC : ∀ p : ℕ, p.Prime → w p ≤ C)
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (Active.primeSet w)) :
    let g := activePrimeGcd w C
    (∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      (phaseCollisionConstant w g-ε)*(N : ℝ) ≤ (G w N : ℝ)) ∧
      1 ≤ phaseCollisionConstant w g := by
  let g := activePrimeGcd w C
  have hg : 0 < g := (activePrimeGcdPosLe w C hC (activePrimeWeightNotSummable w hdiv)).1
  have hs : Summable (primeResidueErrorWeight w g) := exceptionalPrimeReciprocalsSummable w C hC
  refine ⟨?_,phaseCollisionConstantLower hw hg hs⟩
  intro ε hε
  have h := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (orderedCollisionPrefixLower hw C hC hCpos hdiv hg hs ε hε)
  simpa only [cumulativeOrderedPairs,Nat.floor_natCast] using h

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the same exact lower coefficient is valid through all real scales, including their literal floor endpoints. -/
theorem boundedPrimeOrderedCollisionsReal {w : ℕ → ℕ} (hw : additive w) (C : ℕ)
    (hCpos : 1 ≤ C) (hC : ∀ p : ℕ, p.Prime → w p ≤ C)
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (Active.primeSet w)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop,
      (phaseCollisionConstant w (activePrimeGcd w C)-ε)*X ≤ (G w ⌊X⌋₊ : ℝ) := by
  have hg := (activePrimeGcdPosLe w C hC (activePrimeWeightNotSummable w hdiv)).1
  exact orderedCollisionPrefixLower hw C hC hCpos hdiv hg
    (exceptionalPrimeReciprocalsSummable w C hC)

end LambertDigits.Additive
#print axioms LambertDigits.Additive.truncatedFilteredCollisionConstantTendsto
#print axioms LambertDigits.Additive.boundedPrimeOrderedCollisions
#print axioms LambertDigits.Additive.boundedPrimeOrderedCollisionsReal
