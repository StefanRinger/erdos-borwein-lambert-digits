import LambertDigits.Normality.Divergence.Exponential.Model
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.Framework

/-! # Actual atoms and the same coupled pivot counts imply normality

This module proves the entropy assembly. No entropy lower bound is assumed:
it is derived from the full-reference local atom inequality. Arithmetic
factorisation, model approximation, remainder cost, coverage and tails
remain individually named inputs for the optional Section direction.
-/

noncomputable section
open Finset Filter
open scoped Classical Topology

namespace LambertDigits.Normality.Divergence.Exponential
open LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.EntropyTransfer
namespace ModelData
variable {a : ℕ} {d : MStarDataDiv a} (C : ModelData d)

/-- Paper: thm:I (Theorem 5.1), explicit finite arithmetic entropy transfer for the divergence class. -/
theorem sourceWeight_eq_countableWeight (Y s : ℕ)
    (hQ : 0 < C.Q Y) (hN : 2 * C.Q Y ≤ C.scale Y) :
    C.sourceWeight Y s = (apSample (C.scale Y) (C.Q Y) s hQ hN).countableWeight := by
  funext n
  simp only [sourceWeight, Sample.countableWeight, apSample, Sample.uniformOn]
  split_ifs with hn <;> simp_all

/-- Paper: thm:I (Theorem 5.1), explicit finite arithmetic entropy transfer for the divergence class. -/
theorem coupling_eq_referenceCoupling (Y s : ℕ)
    (hQ : 0 < C.Q Y) (hN : 2 * C.Q Y ≤ C.scale Y) :
    C.coupling Y s =
      (apSample (C.scale Y) (C.Q Y) s hQ hN).referenceCoupling
        (C.counts Y) (C.reference Y) := by
  unfold coupling Sample.referenceCoupling
  rw [C.sourceWeight_eq_countableWeight Y s hQ hN]

/-- Paper: thm:I (Theorem 5.1), explicit finite arithmetic entropy transfer for the divergence class. -/
theorem code_eq_actual {B : ℕ} (hB : 0 < B) (Y s n : ℕ)
    (hcoeff : ∀ r : C.Dilation Y, ∀ j : ↥(Ioc 0 (C.J Y)),
      (d.coeff (ceilIndex (r : ℕ) n + (j : ℕ)) : ℝ) =
        (a : ℝ) ^ (C.counts Y n (C.site Y s r j)) *
          C.coefficient Y s (C.remainder Y s n) r j) :
    truncatedSignedCeilingWord hB d.coeff (C.L Y) (C.J Y) (C.D Y) n =
      C.code hB Y s (C.remainder Y s n) (C.counts Y n) := by
  funext r
  unfold truncatedSignedCeilingWord code
  congr 1
  unfold signedTruncatedSeriesTail truncation
  rw [← Finset.sum_coe_sort]
  exact sum_congr rfl (fun j _ => by rw [hcoeff r j])

/-- Paper: thm:I (Theorem 5.1), explicit finite arithmetic entropy transfer for the divergence class. -/
theorem capacity_pos {B Y : ℕ} (hB : 2 ≤ B) (hL : 0 < C.L Y) (hD : 1 ≤ C.D Y) :
    0 < C.capacity B Y := jointWord_capacity_pos hB hL hD

/-- Paper: thm:I (Theorem 5.1), explicit finite arithmetic entropy transfer for the divergence class. -/
theorem actual_class_entropy_ge {B Y s : ℕ} (hB : 2 ≤ B)
    (hQ : 0 < C.Q Y) (hN : 2 * C.Q Y ≤ C.scale Y)
    (hcoeff : ∀ n ∈ LambertDigits.Digits.Foundation.Resonant.apClass (C.scale Y) (C.Q Y) s,
      ∀ r : C.Dilation Y, ∀ j : ↥(Ioc 0 (C.J Y)),
      (d.coeff (ceilIndex (r : ℕ) n + (j : ℕ)) : ℝ) =
        (a : ℝ) ^ (C.counts Y n (C.site Y s r j)) *
          C.coefficient Y s (C.remainder Y s n) r j)
    (hatom : ∀ w : C.Remainder Y s,
      ∀ c : JointWordAlphabet B (C.L Y) (C.D Y), ∀ e : C.PivotRecord Y,
      weightedEventMass (C.reference Y)
          {x | C.code (by omega : 0 < B) Y s w x = c ∧ C.pivotCounts Y s w x = e} ≤
        weightedEventMass (C.reference Y) {x | C.pivotCounts Y s w x = e} *
          Real.exp (-C.score Y e)) :
    C.expectedScore Y s - apEntropy (C.remainder Y s) (C.scale Y) (C.Q Y) s -
      (Real.log 2 +
        countableTV (apLaw (C.counts Y) (C.scale Y) (C.Q Y) s) (C.reference Y) *
          C.capacity B Y) ≤
      apEntropy (truncatedSignedCeilingWord (by omega : 0 < B) d.coeff
        (C.L Y) (C.J Y) (C.D Y)) (C.scale Y) (C.Q Y) s := by
  let S := apSample (C.scale Y) (C.Q Y) s hQ hN
  letI : Nonempty (Fin (B ^ C.L Y)) := ⟨⟨0, Nat.pow_pos (by omega)⟩⟩
  have h := LambertDigits.Resonance.Geometry.Converse.actual_entropy_ge_local_atoms S (C.reference_nonneg Y) (C.reference_hasSum Y)
    (C.counts Y) (C.remainder Y s) (C.code (by omega : 0 < B) Y s)
    (C.pivotCounts Y s)
    (truncatedSignedCeilingWord (by omega : 0 < B) d.coeff (C.L Y) (C.J Y) (C.D Y))
    (fun n hn => C.code_eq_actual (by omega) Y s n (hcoeff n hn))
    (fun _ e => C.score Y e) hatom
  dsimp only at h
  have he :
      (coupledObservableSample (S.referenceCoupling (C.counts Y) (C.reference Y))
        (S.referenceCoupling_nonneg (C.reference_nonneg Y) (C.counts Y))
        (S.referenceCoupling_hasSum (C.reference_nonneg Y) (C.reference_hasSum Y) (C.counts Y))
        Prod.snd (fun z => C.remainder Y s z.1)
        (C.code (by omega : 0 < B) Y s) (C.pivotCounts Y s)).expectation
          (fun v => C.score Y v.2.2) = C.expectedScore Y s := by
    unfold coupledObservableSample
    rw [finiteObservableSample_expectation]
    change (∑' z : ℕ × C.Source Y,
      (apSample (C.scale Y) (C.Q Y) s hQ hN).referenceCoupling
        (C.counts Y) (C.reference Y) z *
          C.score Y (C.pivotCounts Y s (C.remainder Y s z.1) z.2)) = _
    rw [← C.coupling_eq_referenceCoupling Y s hQ hN]
    rfl
  rw [he] at h
  dsimp only [S] at h
  rw [apSample_H, apSample_H, log_card_jointWordAlphabet] at h
  have hlaw : (apSample (C.scale Y) (C.Q Y) s hQ hN).law (C.counts Y) =
      apLaw (C.counts Y) (C.scale Y) (C.Q Y) s :=
    funext (apSample_law (C.counts Y) s hQ hN)
  rw [hlaw] at h
  exact h

/-- Paper: thm:I (Theorem 5.1), explicit finite arithmetic entropy transfer for the divergence class. -/
theorem actual_deficit_nonneg {B Y : ℕ} (hB : 2 ≤ B)
    (hL : 0 < C.L Y) (hD : 1 ≤ C.D Y)
    (hQ : 0 < C.Q Y) (hN : 2 * C.Q Y ≤ C.scale Y) :
    0 ≤ averageAPSignedTruncatedCeilingDeficit (by omega : 0 < B) d.coeff
      (C.L Y) (C.J Y) (C.D Y) (C.scale Y) (C.Q Y) := by
  let A := truncatedSignedCeilingWord (by omega : 0 < B) d.coeff (C.L Y) (C.J Y) (C.D Y)
  have h := (average_apEntropy_le_residueMixtureEntropy A hQ hN).trans
    (residueMixtureEntropy_le_log_card A hQ hN)
  rw [log_card_jointWordAlphabet] at h
  have hd := (div_le_one (C.capacity_pos hB hL hD)).mpr h
  exact sub_nonneg.mpr hd

/-- Paper: thm:I (Theorem 5.1), explicit finite arithmetic entropy transfer for the divergence class. -/
theorem actual_deficit_le_budget {B Y : ℕ} (hB : 2 ≤ B)
    (hL : 0 < C.L Y) (hD : 1 ≤ C.D Y)
    (hQ : 0 < C.Q Y) (hN : 2 * C.Q Y ≤ C.scale Y)
    (hcoeff : ∀ s ∈ range (C.Q Y),
      ∀ n ∈ LambertDigits.Digits.Foundation.Resonant.apClass (C.scale Y) (C.Q Y) s,
      ∀ r : C.Dilation Y, ∀ j : ↥(Ioc 0 (C.J Y)),
      (d.coeff (ceilIndex (r : ℕ) n + (j : ℕ)) : ℝ) =
        (a : ℝ) ^ (C.counts Y n (C.site Y s r j)) *
          C.coefficient Y s (C.remainder Y s n) r j)
    (hatom : ∀ s ∈ range (C.Q Y), ∀ w : C.Remainder Y s,
      ∀ c : JointWordAlphabet B (C.L Y) (C.D Y), ∀ e : C.PivotRecord Y,
      weightedEventMass (C.reference Y)
          {x | C.code (by omega : 0 < B) Y s w x = c ∧ C.pivotCounts Y s w x = e} ≤
        weightedEventMass (C.reference Y) {x | C.pivotCounts Y s w x = e} *
          Real.exp (-C.score Y e)) :
    averageAPSignedTruncatedCeilingDeficit (by omega : 0 < B) d.coeff
      (C.L Y) (C.J Y) (C.D Y) (C.scale Y) (C.Q Y) ≤
        C.coverageDeficit B Y + C.remainderCost B Y +
          Real.log 2 / C.capacity B Y + C.meanTV Y := by
  have hsum := sum_le_sum (s := range (C.Q Y))
    (fun s hs => C.actual_class_entropy_ge hB hQ hN (hcoeff s hs) (hatom s hs))
  have hq : (0 : ℝ) < C.Q Y := Nat.cast_pos.mpr hQ
  have hc := C.capacity_pos hB hL hD
  have hh := div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right hsum hq.le) hc.le
  simp only [sum_sub_distrib, sum_add_distrib, sum_const, card_range,
    nsmul_eq_mul, ← sum_mul] at hh
  have heq : C.meanScore Y / C.capacity B Y - C.remainderCost B Y -
      (Real.log 2 / C.capacity B Y + C.meanTV Y) =
      ((∑ s ∈ range (C.Q Y), C.expectedScore Y s) -
        (∑ s ∈ range (C.Q Y), apEntropy (C.remainder Y s) (C.scale Y) (C.Q Y) s) -
        ((C.Q Y : ℝ) * Real.log 2 +
          (∑ s ∈ range (C.Q Y),
            countableTV (apLaw (C.counts Y) (C.scale Y) (C.Q Y) s) (C.reference Y)) *
            C.capacity B Y)) / C.Q Y / C.capacity B Y := by
    dsimp only [meanScore, remainderCost, meanTV]
    field_simp
    <;> ring
  rw [← heq] at hh
  have hshort : 1 - C.meanScore Y / C.capacity B Y ≤ C.coverageDeficit B Y := le_max_right _ _
  change 1 -
    ((∑ s ∈ range (C.Q Y),
      apEntropy (truncatedSignedCeilingWord (by omega : 0 < B) d.coeff
        (C.L Y) (C.J Y) (C.D Y)) (C.scale Y) (C.Q Y) s) / C.Q Y) / C.capacity B Y ≤ _
  linarith

set_option pp.fullNames true
#check @sourceWeight_eq_countableWeight
#print axioms sourceWeight_eq_countableWeight
#check @coupling_eq_referenceCoupling
#print axioms coupling_eq_referenceCoupling
#check @code_eq_actual
#print axioms code_eq_actual
#check @capacity_pos
#print axioms capacity_pos
#check @actual_class_entropy_ge
#print axioms actual_class_entropy_ge
#check @actual_deficit_nonneg
#print axioms actual_deficit_nonneg
#check @actual_deficit_le_budget
#print axioms actual_deficit_le_budget

end ModelData
end LambertDigits.Normality.Divergence.Exponential
