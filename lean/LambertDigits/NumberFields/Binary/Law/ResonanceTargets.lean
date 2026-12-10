import LambertDigits.NumberFields.Binary.Law.ResonanceFilter
import LambertDigits.NumberFields.Galois.ResonanceHits
import LambertDigits.NumberFields.Binary.Law.ResonanceMarksMoments

/-! # Actual source weights and the capped target rates -/

noncomputable section
open Finset LambertDigits.Arithmetic.Model LambertDigits.NumberFields.Galois
open scoped BigOperators Classical

namespace LambertDigits.NumberFields.Binary.Law.PartiallyActiveClassField
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Additive.Model.TameModel
open PartiallyActiveField
variable {c t : ℕ} (d : PartiallyActiveData c t)

/-- The source label is computed from the exact gcd value, before the read. -/
def sourceLabel (r : ℕ) (Y : ℝ) (s : Fin (Q Y)) (dj : ℕ × ℕ) : ℤ × ℤ :=
  let a := dj.1
  let j := dj.2
  let A := smallPartial Y s (sourceShift a s.val j) / a
  (d.unitMark A, ((d.exponent A : ℤ) - (r : ℤ) * (coverIndex a s.val + j)) % t)

def sourceWeight (r R γ P k : ℕ) (Y : ℝ) (s : Fin (Q Y)) (dj : ℕ × ℕ) : ℝ :=
  if d.unitClass r R γ (sourceLabel d r Y s dj) then
    d.classRate r R γ (d.phaseIndex (sourceLabel d r Y s dj).2) P k else 0

theorem sourceWeight_bounds (r R γ P k : ℕ) (Y : ℝ) (s : Fin (Q Y)) (dj : ℕ × ℕ) :
    0 ≤ sourceWeight d r R γ P k Y s dj ∧
      sourceWeight d r R γ P k Y s dj ≤ (t : ℝ) / r := by
  unfold sourceWeight
  split_ifs
  · exact d.classRate_bounds r R γ _ P k
  · exact ⟨le_rfl, div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)⟩

theorem smallSource_eq_gcd (Y : ℝ) (s : Fin (Q Y)) {a : ℕ}
    (ha : 0 < a) (haQ : a ∣ Q Y) (j : ℕ) :
    smallPartial Y s (sourceShift a s.val j) / a =
      Nat.gcd (Q Y / a) (coverIndex a s.val + j) := by
  have hs := fixed_shifts ha haQ (Nat.ModEq.refl s.val) j
  have hadvd : a ∣ s.val + sourceShift a s.val j := ⟨_, hs.symm⟩
  rw [smallPartial, ← Nat.gcd_div haQ hadvd, ← hs, Nat.mul_div_cancel_left _ ha]

theorem sourceLabel_eq_clipped (r : ℕ) (Y : ℝ) (s : Fin (Q Y)) {a : ℕ}
    (ha : 0 < a) (haQ : a ∣ Q Y) (j : ℕ) :
    sourceLabel d r Y s (a, j) =
      d.clippedMarkLabel (Q Y / a) r (coverIndex a s.val + j) := by
  simp only [sourceLabel, smallSource_eq_gcd Y s ha haQ j,
    PartiallyActiveData.clippedMarkLabel, Nat.cast_add]

theorem sourceWeight_eq_sum (r R γ P k : ℕ) (Y : ℝ) (s : Fin (Q Y)) (dj : ℕ × ℕ) :
    sourceWeight d r R γ P k Y s dj =
      ∑ φ ∈ Finset.range t,
        (if d.residueMarkPredicate r R γ φ (sourceLabel d r Y s dj) then 1 else 0) *
          d.classRate r R γ φ P k := by
  have hphase : (d.phaseIndex (sourceLabel d r Y s dj).2 : ℤ) =
      (sourceLabel d r Y s dj).2 := by
    rw [d.phaseIndex_cast]
    exact Int.emod_emod _ _
  have hiff (φ : ℕ) : d.residueMarkPredicate r R γ φ (sourceLabel d r Y s dj) ↔
      d.unitClass r R γ (sourceLabel d r Y s dj) ∧
        d.phaseIndex (sourceLabel d r Y s dj).2 = φ := by
    simp only [PartiallyActiveData.residueMarkPredicate, PartiallyActiveData.unitClass]
    constructor
    · rintro ⟨hU, hγ, hφ⟩
      exact ⟨⟨hU, hγ⟩, by exact_mod_cast hphase.trans hφ⟩
    · rintro ⟨⟨hU, hγ⟩, hφ⟩
      exact ⟨hU, hγ, hphase.symm.trans (by exact_mod_cast hφ)⟩
  simp_rw [hiff]
  by_cases hU : d.unitClass r R γ (sourceLabel d r Y s dj)
  · simp [sourceWeight, hU, d.phaseIndex_lt]
  · simp [sourceWeight, hU]

/-- Exact averaging identity on the original initial classes. -/
theorem sourceWeight_initialMean (r R γ P k : ℕ) (Y : ℝ) {a : ℕ}
    (ha : 0 < a) (haQ : a ∣ Q Y) (j : ℕ) :
    (∑ s : Fin (Q Y), initialWeight Y s * sourceWeight d r R γ P k Y s (a, j)) =
      d.initialClippedClassWeightedMean Y r R γ P k a j := by
  simp_rw [sourceWeight_eq_sum, mul_sum]
  rw [Finset.sum_comm]
  unfold PartiallyActiveData.initialClippedClassWeightedMean
  apply Finset.sum_congr rfl
  intro φ hφ
  simp_rw [← mul_assoc, ← Finset.sum_mul, sourceLabel_eq_clipped d r Y _ ha haQ j]
  rw [mul_comm]
  rfl

/-- Literal physical target, with no random normalization of initial classes. -/
def target (r C R γ P k : ℕ) (Y η : ℝ) (s : Fin (Q Y))
    (a : Fin (cellCount r C Y η)) : ℝ :=
  let dz := physicalCell r C Y η a
  d.classTarget r R γ P k (coverIndex dz.1 s.val) dz.2

theorem target_bounds (r C R γ P k : ℕ) (Y η : ℝ) (s : Fin (Q Y))
    (a : Fin (cellCount r C Y η)) :
    0 ≤ target d r C R γ P k Y η s a ∧
      target d r C R γ P k Y η s a ≤ (t : ℝ) / r :=
  d.classTarget_bounds _ _ _ _ _ _ _

/-- Every actual model landing has exactly the source weight attached
before reading. The zero-mark and wrong-class cases have weight zero. -/
theorem raw_target_sourceWeight {r C R γ P k : ℕ} {Y η : ℝ}
    (good : Fin (Q Y) → Prop) (s : Fin (Q Y)) (u y : ℕ) {dz : ℕ × ℕ}
    (hz : dz ∈ PureLists.rawList r t (words Y η)
      (LambertDigits.Additive.Model.TameParameters.x0 C Y) (ell Y) (LambertDigits.Additive.Model.TameParameters.LPrime C Y)
      s.val (PartiallyActiveField.kappa d Y s) (retained Y good s) u y) :
    (if d.unitMark (smallPartial Y s u / dz.1) ≠ 0 ∧
        d.unitMark (smallPartial Y s u / dz.1) % ((c ^ r) ^ R : ℕ) = γ then
      d.classTarget r R γ P k (coverIndex dz.1 s.val) dz.2 else 0) =
      sourceWeight d r R γ P k Y s (PureLists.rawSource s.val u dz) := by
  obtain ⟨_, hd, _, _, j, _, _, hju, hland⟩ := PureLists.mem_rawList_iff.mp hz
  have hj : positionsIndex dz.1 s.val u = j := positions_index_eq (dilations_pos hd) hju
  have hphase := PureLists.landing_phase (n₀ := coverIndex dz.1 s.val) hland
  have hph : ((d.exponent (smallPartial Y s u / dz.1) : ℤ) -
      (r : ℤ) * (coverIndex dz.1 s.val + j)) % t =
      (-((r : ℤ) * coverIndex dz.1 s.val + dz.2)) % t := hphase
  simp only [sourceWeight, PureLists.rawSource, sourceLabel, hj, hju,
    PartiallyActiveData.unitClass]
  split_ifs
  · unfold PartiallyActiveData.classTarget
    congr 1
    unfold PartiallyActiveData.phaseIndex
    rw [hph]
    simp only [Int.emod_emod]
    congr 2
    ring
  · rfl

#print axioms smallSource_eq_gcd
#print axioms sourceWeight_initialMean
#print axioms raw_target_sourceWeight

end LambertDigits.NumberFields.Binary.Law.PartiallyActiveClassField
