import LambertDigits.Normality.Divergence.Class
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # The finite prime colours and the summable exceptional prime set

This is the first arithmetic step in the bounded-prime-value extension.
It does not assume or assert the later coloured incidence-model laws.
-/

noncomputable section
open Filter Finset
open scoped BigOperators Classical Topology

namespace LambertDigits.Additive

/-- Reciprocal mass of a fixed prime-value colour. -/
def primeColorWeight (w : ℕ → ℕ) (b p : ℕ) : ℝ :=
  if p.Prime ∧ w p = b then (p : ℝ)⁻¹ else 0

/-- Reciprocal mass of the active primes. -/
def primeActiveWeight (w : ℕ → ℕ) (p : ℕ) : ℝ :=
  if p.Prime ∧ w p ≠ 0 then (p : ℝ)⁻¹ else 0

/-- The prime colours whose reciprocal series diverges. -/
def divergentPrimeColors (w : ℕ → ℕ) (C : ℕ) : Finset ℕ :=
  (Icc 1 C).filter (fun b => ¬ Summable (primeColorWeight w b))

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the gcd
of precisely the divergent positive prime-value colours. -/
def activePrimeGcd (w : ℕ → ℕ) (C : ℕ) : ℕ :=
  (divergentPrimeColors w C).gcd id

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), finite
colours split the full active reciprocal mass exactly. -/
theorem sumPrimeColorWeights (w : ℕ → ℕ) (C : ℕ)
    (hC : ∀ p : ℕ, p.Prime → w p ≤ C) (p : ℕ) :
    (∑ b ∈ Icc 1 C, primeColorWeight w b p) = primeActiveWeight w p := by
  by_cases hp : p.Prime
  · by_cases hw0 : w p = 0
    · have hzero : (∑ b ∈ Icc 1 C, primeColorWeight w b p) = 0 := by
        apply sum_eq_zero
        intro b hb
        have hb0 : b ≠ 0 := by have := (mem_Icc.mp hb).1; omega
        simp [primeColorWeight, hw0, Ne.symm hb0]
      rw [hzero]
      simp [primeActiveWeight, hw0]
    · have hwmem : w p ∈ Icc 1 C :=
        mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hw0, hC p hp⟩
      rw [sum_eq_single_of_mem (w p) hwmem]
      · simp [primeColorWeight, primeActiveWeight, hp, hw0]
      · intro b _ hne
        simp [primeColorWeight, hp, Ne.symm hne]
  · simp [primeColorWeight, primeActiveWeight, hp]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), a
divergent active reciprocal sum forces at least one divergent colour. -/
theorem divergentPrimeColorsNonempty (w : ℕ → ℕ) (C : ℕ)
    (hC : ∀ p : ℕ, p.Prime → w p ≤ C)
    (hdiv : ¬ Summable (primeActiveWeight w)) :
    (divergentPrimeColors w C).Nonempty := by
  by_contra hempty
  have hall : ∀ b ∈ Icc 1 C, Summable (primeColorWeight w b) := by
    intro b hb
    by_contra hs
    exact hempty ⟨b, mem_filter.mpr ⟨hb, hs⟩⟩
  have hs : Summable (fun p => ∑ b ∈ Icc 1 C, primeColorWeight w b p) :=
    summable_sum hall
  exact hdiv (hs.congr (sumPrimeColorWeights w C hC))

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the gcd
divides every divergent colour. -/
theorem activePrimeGcdDvd (w : ℕ → ℕ) (C b : ℕ)
    (hb : b ∈ Icc 1 C) (hdiv : ¬ Summable (primeColorWeight w b)) :
    activePrimeGcd w C ∣ b :=
  gcd_dvd (f := id) (mem_filter.mpr ⟨hb, hdiv⟩)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the
phase modulus is positive and at most the prime-value bound. -/
theorem activePrimeGcdPosLe (w : ℕ → ℕ) (C : ℕ)
    (hC : ∀ p : ℕ, p.Prime → w p ≤ C)
    (hdiv : ¬ Summable (primeActiveWeight w)) :
    0 < activePrimeGcd w C ∧ activePrimeGcd w C ≤ C := by
  obtain ⟨b, hb⟩ := divergentPrimeColorsNonempty w C hC hdiv
  have hb' := mem_filter.mp hb
  have hb0 : 0 < b := (mem_Icc.mp hb'.1).1
  have hd := activePrimeGcdDvd w C b hb'.1 hb'.2
  have hg : activePrimeGcd w C ≠ 0 := by
    intro hz
    rw [hz] at hd
    have := zero_dvd_iff.mp hd
    omega
  exact ⟨Nat.pos_of_ne_zero hg, (Nat.le_of_dvd hb0 hd).trans (mem_Icc.mp hb'.1).2⟩

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), a
colour excluded by the gcd has a convergent reciprocal series. -/
theorem primeColorSummableOfGcdNotDvd (w : ℕ → ℕ) (C b : ℕ)
    (hb : b ∈ Icc 1 C) (hnot : ¬ activePrimeGcd w C ∣ b) :
    Summable (primeColorWeight w b) := by
  by_contra hdiv
  exact hnot (activePrimeGcdDvd w C b hb hdiv)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the
exceptional primes g ∤ w(p) have summable reciprocal mass. -/
theorem exceptionalPrimeReciprocalsSummable (w : ℕ → ℕ) (C : ℕ)
    (hC : ∀ p : ℕ, p.Prime → w p ≤ C) :
    Summable (fun p : ℕ =>
      if p.Prime ∧ ¬ activePrimeGcd w C ∣ w p then (p : ℝ)⁻¹ else 0) := by
  have hnonneg : ∀ b p : ℕ, 0 ≤ primeColorWeight w b p := by
    intro b p
    unfold primeColorWeight
    split_ifs <;> positivity
  have hs : Summable (fun p : ℕ =>
      ∑ b ∈ Icc 1 C, if activePrimeGcd w C ∣ b then 0 else primeColorWeight w b p) := by
    apply summable_sum
    intro b hb
    by_cases hd : activePrimeGcd w C ∣ b
    · simp only [hd, ite_true]
      exact summable_zero
    · simpa only [hd, ite_false] using primeColorSummableOfGcdNotDvd w C b hb hd
  apply Summable.of_nonneg_of_le (fun p => by split_ifs <;> positivity) ?_ hs
  intro p
  by_cases hp : p.Prime ∧ ¬ activePrimeGcd w C ∣ w p
  · simp only [hp, ite_true]
    have hw0 : w p ≠ 0 := by
      intro hz
      exact hp.2 (hz ▸ dvd_zero (activePrimeGcd w C))
    have hb : w p ∈ Icc 1 C :=
      mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hw0, hC p hp.1⟩
    calc
      (p : ℝ)⁻¹ =
          (if activePrimeGcd w C ∣ w p then 0 else primeColorWeight w (w p) p) := by
        simp [hp.2, primeColorWeight, hp.1]
      _ ≤ ∑ b ∈ Icc 1 C,
          if activePrimeGcd w C ∣ b then 0 else primeColorWeight w b p :=
        single_le_sum
          (f := fun b => if activePrimeGcd w C ∣ b then 0 else primeColorWeight w b p)
          (fun b _ => by split_ifs <;> first | exact le_rfl | exact hnonneg b p) hb
  · simp only [hp, ite_false]
    exact sum_nonneg (fun b _ => by split_ifs <;> first | exact le_rfl | exact hnonneg b p)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the
literal real-cutoff divergence hypothesis implies the series formulation. -/
theorem activePrimeWeightNotSummable (w : ℕ → ℕ)
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence {p : ℕ | p.Prime ∧ w p ≠ 0}) :
    ¬ Summable (primeActiveWeight w) := by
  have h := (LambertDigits.Normality.Divergence.activePrimeDivergence_iff_not_summable
    (P := {p : ℕ | p.Prime ∧ w p ≠ 0}) (fun p hp => hp.1)).mp hdiv
  intro hs
  apply h
  apply (summable_subtype_iff_indicator
    (s := {p : ℕ | p.Prime ∧ w p ≠ 0})
    (f := fun p : ℕ => (1 : ℝ) / (p : ℝ))).mpr
  apply hs.congr
  intro p
  simp [one_div, Set.indicator, primeActiveWeight]

end LambertDigits.Additive

#print axioms LambertDigits.Additive.sumPrimeColorWeights
#print axioms LambertDigits.Additive.divergentPrimeColorsNonempty
#print axioms LambertDigits.Additive.activePrimeGcdDvd
#print axioms LambertDigits.Additive.activePrimeGcdPosLe
#print axioms LambertDigits.Additive.primeColorSummableOfGcdNotDvd
#print axioms LambertDigits.Additive.exceptionalPrimeReciprocalsSummable
#print axioms LambertDigits.Additive.activePrimeWeightNotSummable
