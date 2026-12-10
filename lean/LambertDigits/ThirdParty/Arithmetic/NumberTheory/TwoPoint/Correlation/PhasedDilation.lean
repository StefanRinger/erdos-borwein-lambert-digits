/- Module paths and namespaces were relocated; see PROVENANCE.md. -/

import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.LocalDilation
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.Proposition
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.LiouvilleDivisorExtraction
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.WeightedShiftAverage
import Mathlib.Algebra.Order.Floor.Semifield

/-! A finite specialization of
`LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.QuantitativeResidueBins`
from the same library (Apache-2.0).
-/

namespace LambertDigits.Correlation.Construction

open LambertDigits.Correlation.Interface LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations Finset
open scoped Classical

/-- Exactly the local data consumed by one dilation. -/
def LocalUnitPowers (f : ℕ → ℂ) (u : ℕ) : Prop :=
  ∀ p ∈ u.primeFactors, ‖f p‖ = 1 ∧ ∀ k : ℕ, f (p ^ k) = f p ^ k

lemma powerOnReserveInterval_local {f : ℕ → ℂ} {L : ℝ} (hf : PowerOnReserveInterval L f)
    (u : ℕ) (hu : ∀ p ∈ u.primeFactors, L < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp L) :
    LocalUnitPowers f u :=
  fun p hp => hf p (Nat.prime_of_mem_primeFactors hp) (hu p hp).1 (hu p hp).2

/-- This criterion records why arbitrary natural origins cannot be used
in a local-dilation proof without a separate zero case. -/
lemma dilation_at_zero_iff (f : ℕ → ℂ) (u : ℕ) :
    f (u * 0) = f u * f 0 ↔ f 0 = 0 ∨ f u = 1 := by
  constructor
  · intro he
    by_cases h0 : f 0 = 0
    · exact Or.inl h0
    · right
      apply mul_right_cancel₀ h0
      simpa only [Nat.mul_zero, one_mul] using he.symm
  · rintro (h0 | hu)
    · simp [h0]
    · simp [hu]

noncomputable def dilationPhase (f g : ℕ → ℂ) (t : ℕ) : ℂ := star (f t * g t)

lemma dilationPhase_norm_le (f g : ℕ → ℂ)
    (hf : UnitBoundedMultiplicative f) (hg : UnitBoundedMultiplicative g)
    (t : ℕ) : ‖dilationPhase f g t‖ ≤ 1 := by
  simp only [dilationPhase, norm_star, norm_mul]
  simpa only [one_mul] using mul_le_mul (hf.1 t) (hg.1 t) (norm_nonneg _) zero_le_one

lemma dilationPhase_extract (f g : ℕ → ℂ)
    (hf : UnitBoundedMultiplicative f) (hg : UnitBoundedMultiplicative g)
    (u z : ℕ) (hu : 0 < u) (hz : 0 < z)
    (hfu : LocalUnitPowers f u) (hgu : LocalUnitPowers g u) :
    dilationPhase f g (u * z) * (f u * g u) = dilationPhase f g z := by
  have hfm := unitBoundedMultiplicative_multiplicative hf
  have hgm := unitBoundedMultiplicative_multiplicative hg
  have hfn := completion_local_dilation_unit f hfm hf.2.1 u hu
    (fun p hp => (hfu p hp).2) (fun p hp => (hfu p hp).1)
  have hgn := completion_local_dilation_unit g hgm hg.2.1 u hu
    (fun p hp => (hgu p hp).2) (fun p hp => (hgu p hp).1)
  have hc : star (f u * g u) * (f u * g u) = 1 := by
    rw [Complex.star_def, Complex.conj_mul']
    norm_num [norm_mul, hfn, hgn]
  unfold dilationPhase
  rw [completion_local_dilation f hfm hf.2.1 u z hu hz (fun p hp => (hfu p hp).2),
    completion_local_dilation g hgm hg.2.1 u z hu hz (fun p hp => (hgu p hp).2)]
  calc
    star (f u * f z * (g u * g z)) * (f u * g u) =
        (star (f u * g u) * (f u * g u)) * star (f z * g z) := by
      simp only [star_mul]
      ring
    _ = _ := by rw [hc, one_mul]

/-- The phase belongs to the numerical dilation t, not to the origin n. -/
noncomputable def phasedProgressionPair (f g : ℕ → ℂ) (l : ℕ) [NeZero l]
    (b : ZMod l) (t h n : ℕ) : ℂ :=
  dilationPhase f g t *
    (progressionSequence f l (b * (t : ZMod l)) n * g (n + h * t))

lemma phasedProgressionPair_dilate (f g : ℕ → ℂ)
    (hf : UnitBoundedMultiplicative f) (hg : UnitBoundedMultiplicative g)
    (l : ℕ) [NeZero l] (b : ZMod l) (u v z h : ℕ)
    (hu : 0 < u) (hv : 0 < v) (hz : 0 < z) (hunit : IsUnit (u : ZMod l))
    (hfu : LocalUnitPowers f u) (hgu : LocalUnitPowers g u) :
    phasedProgressionPair f g l b (u * z) h (u * v) =
      phasedProgressionPair f g l b z h v := by
  simp only [phasedProgressionPair, progressionSequence,
    unit_progression_cancel l b u z v hunit]
  by_cases hb : (v : ZMod l) = b * (z : ZMod l)
  · simp only [hb, ite_true]
    rw [show u * v + h * (u * z) = u * (v + h * z) by ring,
      completion_pair_dilation f g (unitBoundedMultiplicative_multiplicative hf)
        (unitBoundedMultiplicative_multiplicative hg) hf.2.1 hg.2.1
        u v (h * z) hu hv (fun p hp => (hfu p hp).2) (fun p hp => (hgu p hp).2),
      ← mul_assoc, dilationPhase_extract f g hf hg u z hu hz hfu hgu]
  · simp only [hb, ite_false, zero_mul, mul_zero]

noncomputable def phasedRoughProfile (f g : ℕ → ℂ) (l : ℕ) [NeZero l]
    (b : ZMod l) (Z : Finset ℕ) (h n : ℕ) : ℂ :=
  ∑ z ∈ Z, (z : ℂ)⁻¹ * phasedProgressionPair f g l b z h n

noncomputable def phasedPartialProfile (f g : ℕ → ℂ) (l : ℕ) [NeZero l]
    (b : ZMod l) (u : ℕ) (Z : Finset ℕ) (h n : ℕ) : ℂ :=
  natDivisibilityIndicator u n *
    ∑ z ∈ Z, (z : ℂ)⁻¹ * phasedProgressionPair f g l b (u * z) h n

/-- Exact extraction of the divisor u. The only origins tested below are
n+1; no identity at zero is silently used. -/
theorem phasedPartialProfile_prefix (f g : ℕ → ℂ)
    (hf : UnitBoundedMultiplicative f) (hg : UnitBoundedMultiplicative g)
    (l : ℕ) [NeZero l] (b : ZMod l) (u : ℕ) (Z : Finset ℕ) (h X : ℕ)
    (hu : 0 < u) (hZ : ∀ z ∈ Z, 0 < z) (hunit : IsUnit (u : ZMod l))
    (hfu : LocalUnitPowers f u) (hgu : LocalUnitPowers g u) :
    positivePrefix (phasedPartialProfile f g l b u Z h) X =
      positivePrefix (phasedRoughProfile f g l b Z h) (X / u) := by
  unfold phasedPartialProfile
  rw [divisibility_positivePrefix _ u X hu]
  unfold positivePrefix
  apply sum_congr rfl
  intro n hn
  unfold phasedRoughProfile
  apply sum_congr rfl
  intro z hz
  rw [phasedProgressionPair_dilate f g hf hg l b u (n + 1) z h
    hu (by omega) (hZ z hz) hunit hfu hgu]

/-- Pure normalization identity, shared by partial and full extraction. -/
lemma phased_real_divisor_denominator (H : ℕ → ℂ) (u : ℕ) (hu : 0 < u)
    (T : ℝ) (hT : 0 < T) :
    positivePrefix H (⌊T⌋₊ / u) / (T : ℂ) =
      (1 / (u : ℂ)) * (positivePrefix H ⌊T / u⌋₊ / ((T / u : ℝ) : ℂ)) := by
  rw [Nat.floor_div_natCast]
  push_cast
  have huC : (u : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
  have hTC : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  field_simp

/-- Real normalization is exact; floor division introduces no error. -/
theorem phasedPartialProfile_real_prefix (f g : ℕ → ℂ)
    (hf : UnitBoundedMultiplicative f) (hg : UnitBoundedMultiplicative g)
    (l : ℕ) [NeZero l] (b : ZMod l) (u : ℕ) (Z : Finset ℕ) (h : ℕ)
    (hu : 0 < u) (hZ : ∀ z ∈ Z, 0 < z) (hunit : IsUnit (u : ZMod l))
    (hfu : LocalUnitPowers f u) (hgu : LocalUnitPowers g u)
    (T : ℝ) (hT : 0 < T) :
    positivePrefix (phasedPartialProfile f g l b u Z h) ⌊T⌋₊ / (T : ℂ) =
      (1 / (u : ℂ)) *
        (positivePrefix (phasedRoughProfile f g l b Z h) ⌊T / u⌋₊ /
          ((T / u : ℝ) : ℂ)) := by
  rw [phasedPartialProfile_prefix f g hf hg l b u Z h _ hu hZ hunit hfu hgu]
  exact phased_real_divisor_denominator _ u hu T hT

/-- Splitting by the residue of z leaves the fixed coefficient
c(z)=conj(f(z)g(z)) unchanged and costs no multiplicity in this identity. -/
lemma phasedRoughProfile_partition (f g : ℕ → ℂ)
    (l : ℕ) [NeZero l] (b : ZMod l) (Z : Finset ℕ) (h n : ℕ) :
    phasedRoughProfile f g l b Z h n =
      ∑ r : ZMod l, weightedRoughShiftProfile (progressionSequence f l (b * r)) g
        (Z.filter (fun z : ℕ => (z : ZMod l) = r)) (dilationPhase f g) h n := by
  have hs := sum_modulus_fibres l Z (fun r z =>
    (dilationPhase f g z / (z : ℂ)) *
      (progressionSequence f l (b * r) n * g (n + h * z)))
  rw [show (∑ r : ZMod l, weightedRoughShiftProfile (progressionSequence f l (b * r)) g
      (Z.filter (fun z : ℕ => (z : ZMod l) = r)) (dilationPhase f g) h n) =
      ∑ z ∈ Z, (dilationPhase f g z / (z : ℂ)) *
        (progressionSequence f l (b * (z : ZMod l)) n * g (n + h * z)) from hs]
  unfold phasedRoughProfile
  apply sum_congr rfl
  intro z hz
  unfold phasedProgressionPair
  ring

lemma phasedRoughProfile_prefix_partition (f g : ℕ → ℂ)
    (l : ℕ) [NeZero l] (b : ZMod l) (Z : Finset ℕ) (h N : ℕ) :
    positivePrefix (phasedRoughProfile f g l b Z h) N =
      ∑ r : ZMod l, positivePrefix
        (weightedRoughShiftProfile (progressionSequence f l (b * r)) g
          (Z.filter (fun z : ℕ => (z : ZMod l) = r)) (dilationPhase f g) h) N := by
  simp only [positivePrefix, phasedRoughProfile_partition]
  rw [sum_comm]

end LambertDigits.Correlation.Construction
