import LambertDigits.Additive.ActiveRemainderBounds

/-! # The common actual-source remainder cap exception

Only the exponentially small remainder-cap exception is united over the
actual offset set. Thin prime phase errors are not united in this way.
The measure below is the original uniform AP-class mixture throughout.
-/
noncomputable section
open Filter Finset Real
open scoped Classical Topology BigOperators
namespace LambertDigits.Additive.Active
open LambertDigits.Arithmetic.Model

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), failure of the actual weighted remainder cap at a read offset. -/
def remainderCapFailure (w : ℕ → ℕ) (C : ℕ) (C' : ℝ) (g : ℕ) (Y : ℝ) (n : ℕ) : Prop :=
  ∃ t ∈ offsets w C' g Y,
    C * cap w Y < LambertDigits.Additive.weightedLargePrimeCount w (windowUpper w Y) n t

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the common remainder exception in the unchanged two-stage AP source. -/
def remainderCapMass (w : ℕ → ℕ) (C : ℕ) (C' : ℝ) (g : ℕ) (Y : ℝ) : ℝ :=
  samplesMean (sampleScale w Y) (modulus w Y)
    (fun n => if remainderCapFailure w C C' g Y n then (1 : ℝ) else 0)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), outside the common exception every genuine read offset satisfies its weighted cap. -/
theorem remainderCapAtOffset {w : ℕ → ℕ} {C : ℕ} {C' : ℝ} {g : ℕ} {Y : ℝ} {n t : ℕ}
    (hgood : ¬ remainderCapFailure w C C' g Y n) (ht : t ∈ offsets w C' g Y) :
    LambertDigits.Additive.weightedLargePrimeCount w (windowUpper w Y) n t ≤ C * cap w Y := by
  by_contra h
  exact hgood ⟨t,ht,lt_of_not_ge h⟩

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the actual AP remainder exception has nonnegative mass. -/
theorem remainderCapMassNonneg (w : ℕ → ℕ) (C : ℕ) (C' : ℝ) (g : ℕ) (Y : ℝ) :
    0 ≤ remainderCapMass w C C' g Y := by
  rw [remainderCapMass,← sum_point_mass_mul (modulusPos w Y)]
  exact Finset.sum_nonneg fun n _ => mul_nonneg (point_mass_nonneg _ _ n) (by split_ifs <;> norm_num)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the inherited exponential distinct-prime bound controls the actual weighted common cap exception. -/
theorem remainderCapMassBoundAtScale (w : ℕ → ℕ) (C : ℕ) (C' : ℝ) (g : ℕ) (Y : ℝ)
    (hC : ∀ p : ℕ, p.Prime → w p ≤ C)
    (hN : 4 * (modulus w Y : ℝ) ≤ sampleScale w Y)
    (hT : ∀ t ∈ offsets w C' g Y, (t : ℝ) ≤ sampleScale w Y) :
    remainderCapMass w C C' g Y ≤
      6 * (offsets w C' g Y).card * (3/2 : ℝ)^(-(cap w Y : ℝ)) *
        Real.exp ((1/2 : ℝ) * remainderReciprocalMass w Y + momentError (3/2)) := by
  let A : Set ℕ := {p : ℕ | windowUpper w Y < (p : ℝ) ∧ w p ≠ 0}
  have htail := sample_distinct_tail_le A (modulusPos w Y) hN
    (offsets w C' g Y) hT (z := 3/2) (B := cap w Y) (by norm_num) (by norm_num)
  have htail' :
      (∑ n ∈ sample (sampleScale w Y), pointMass (sampleScale w Y) (modulus w Y) n *
        if ∃ t ∈ offsets w C' g Y, (cap w Y : ℝ) < (activeLargePrimeCount w (windowUpper w Y) n t : ℝ)
        then (1 : ℝ) else 0) ≤
      6 * (offsets w C' g Y).card * (3/2 : ℝ)^(-(cap w Y : ℝ)) *
        Real.exp ((1/2 : ℝ) * remainderReciprocalMass w Y + momentError (3/2)) := by
    convert htail using 1 <;>
      simp only [A,Set.mem_setOf_eq,activeLargePrimeCount,remainderReciprocalMass,largeActivePrimes] <;> norm_num
  rw [remainderCapMass,← sum_point_mass_mul (modulusPos w Y)]
  refine le_trans (Finset.sum_le_sum fun n hn => ?_) htail'
  apply mul_le_mul_of_nonneg_left _ (point_mass_nonneg _ _ n)
  by_cases hf : remainderCapFailure w C C' g Y n
  · obtain ⟨t,ht,hfail⟩ := hf
    have hc : cap w Y < activeLargePrimeCount w (windowUpper w Y) n t :=
      weightedPrimeCapFailureActive w C (cap w Y) hC (windowUpper w Y) n t hfail
    have he : ∃ t ∈ offsets w C' g Y,
        (cap w Y : ℝ) < (activeLargePrimeCount w (windowUpper w Y) n t : ℝ) :=
      ⟨t,ht,by exact_mod_cast hc⟩
    simp only [if_pos (show remainderCapFailure w C C' g Y n from ⟨t,ht,hfail⟩),if_pos he,le_refl]
  · simp only [if_neg hf]
    split_ifs <;> norm_num

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), a vanishing explicit envelope for the common genuine-source remainder exception. -/
def remainderCapEnvelope (w : ℕ → ℕ) (K : ℝ) (Y : ℝ) : ℝ :=
  (6 * Real.exp (K/2 + momentError (3/2))) *
    (activeScale w Y ^ 3 * (3/2 : ℝ)^(-(cap w Y : ℝ)) * Real.exp (8 * logScale w Y))

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the actual cubic offset count is absorbed by the prescribed squared-logarithm remainder cap. -/
theorem remainderCapEnvelopeTendsto {w : ℕ → ℕ}
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w)) (K : ℝ) :
    Tendsto (remainderCapEnvelope w K) atTop (𝓝 0) := by
  change Tendsto (fun Y : ℝ => (6 * Real.exp (K/2 + momentError (3/2))) *
    (activeScale w Y ^ 3 * (3/2 : ℝ)^(-(cap w Y : ℝ)) * Real.exp (8 * logScale w Y))) atTop (𝓝 0)
  simpa only [mul_zero] using
    (activeCubicCapRate hdiv 8).const_mul (6 * Real.exp (K/2 + momentError (3/2)))

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the common actual-source remainder exception is eventually below its explicit vanishing envelope. -/
theorem remainderCapMassEventuallyBound {w : ℕ → ℕ}
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w)) (C : ℕ)
    (hC : ∀ p : ℕ, p.Prime → w p ≤ C) {C' : ℝ} (hC' : 0 ≤ C')
    {g : ℕ} (hg : 0 < g) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ Y : ℝ in atTop,
      remainderCapMass w C C' g Y ≤ remainderCapEnvelope w K Y := by
  obtain ⟨K,hK,hmass⟩ := remainderReciprocalMassBound hdiv
  refine ⟨K,hK,?_⟩
  filter_upwards [hmass,sourceModulusSmall hdiv,offsetsLeSample hdiv hC' hg,
    offsetsCardBound hdiv hC' hg] with Y hmass hN hT hcard
  have hcap : 0 ≤ (3/2 : ℝ)^(-(cap w Y : ℝ)) := Real.rpow_nonneg (by norm_num) _
  have hfactor : 0 ≤ 6 * activeScale w Y ^ 3 * (3/2 : ℝ)^(-(cap w Y : ℝ)) :=
    mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (activeScaleNonneg w Y) _)) hcap
  calc
    _ ≤ 6 * (offsets w C' g Y).card * (3/2 : ℝ)^(-(cap w Y : ℝ)) *
        Real.exp ((1/2 : ℝ) * remainderReciprocalMass w Y + momentError (3/2)) :=
      remainderCapMassBoundAtScale w C C' g Y hC hN hT
    _ ≤ 6 * activeScale w Y ^ 3 * (3/2 : ℝ)^(-(cap w Y : ℝ)) *
        Real.exp ((1/2 : ℝ) * remainderReciprocalMass w Y + momentError (3/2)) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard (by norm_num)) hcap
    _ ≤ 6 * activeScale w Y ^ 3 * (3/2 : ℝ)^(-(cap w Y : ℝ)) *
        Real.exp (8 * logScale w Y + (K/2 + momentError (3/2))) := by
      apply mul_le_mul_of_nonneg_left _ hfactor
      exact Real.exp_le_exp.mpr (by linarith)
    _ = remainderCapEnvelope w K Y := by rw [remainderCapEnvelope,Real.exp_add]; ring

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the common weighted remainder-cap exception tends to zero under the original AP-class source. -/
theorem remainderCapMassTendsto {w : ℕ → ℕ}
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w)) (C : ℕ)
    (hC : ∀ p : ℕ, p.Prime → w p ≤ C) {C' : ℝ} (hC' : 0 ≤ C')
    {g : ℕ} (hg : 0 < g) :
    Tendsto (remainderCapMass w C C' g) atTop (𝓝 0) := by
  obtain ⟨K,_hK,hbound⟩ := remainderCapMassEventuallyBound hdiv C hC hC' hg
  exact squeeze_zero' (Filter.Eventually.of_forall (remainderCapMassNonneg w C C' g))
    hbound (remainderCapEnvelopeTendsto hdiv K)

end LambertDigits.Additive.Active
#print axioms LambertDigits.Additive.Active.remainderCapMassBoundAtScale
#print axioms LambertDigits.Additive.Active.remainderCapMassTendsto
