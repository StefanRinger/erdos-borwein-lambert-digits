import LambertDigits.Pairs.FixedGap.Definitions
import LambertDigits.Pairs.FixedGap.ProgressionRounding

/-! # The literal class factor for every integer residue -/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Pairs.FixedGap

/-- Paper: lem:sg-progressions (Lemma C.2), a natural representative
for every signed residue s, including negative values. -/
def naturalResidue (W : ℕ) (s : ℤ) : ℕ := (s % (W : ℤ)).toNat

/-- Paper: lem:sg-progressions (Lemma C.2), the representative lies
in the exact complete residue interval. -/
theorem naturalResidueLt {W : ℕ} (hW : 0 < W) (s : ℤ) :
    naturalResidue W s < W := by
  have hWz : (0 : ℤ) < W := by exact_mod_cast hW
  exact (Int.toNat_lt (Int.emod_nonneg s hWz.ne')).mpr (Int.emod_lt_of_pos s hWz)

/-- Paper: lem:sg-progressions (Lemma C.2), equivalence of the
literal signed congruence and the existing natural class predicate. -/
theorem integerResidueIff {W : ℕ} (hW : 0 < W) (s : ℤ) (n : ℕ) :
    (n : ℤ) % (W : ℤ) = s % (W : ℤ) ↔ Nat.ModEq W n (naturalResidue W s) := by
  have hWz : (0 : ℤ) < W := by exact_mod_cast hW
  have hr : ((naturalResidue W s : ℕ) : ℤ) = s % (W : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg s hWz.ne')
  change (n : ℤ) % (W : ℤ) = s % (W : ℤ) ↔
    n % W = naturalResidue W s % W
  rw [Nat.mod_eq_of_lt (naturalResidueLt hW s), ← hr, ← Int.natCast_emod]
  exact Int.natCast_inj

/-- Paper: lem:sg-progressions (Lemma C.2), the exact number of
Q-residues in any integer W-class is Q/W. -/
theorem integerProgressionResidueCard {Q W : ℕ}
    (hW : 0 < W) (hWQ : W ∣ Q) (s : ℤ) :
    ((range Q).filter (fun n : ℕ =>
      (n : ℤ) % (W : ℤ) = s % (W : ℤ))).card = Q / W := by
  have he : ((range Q).filter (fun n : ℕ =>
      (n : ℤ) % (W : ℤ) = s % (W : ℤ))).card =
      (progressionSubclasses Q W (naturalResidue W s)).card := by
    apply Finset.card_bij (fun n hn =>
      (⟨n, mem_range.mp (mem_filter.mp hn).1⟩ : Fin Q))
    · intro n hn
      exact mem_filter.mpr ⟨mem_univ _, (integerResidueIff hW s n).mp (mem_filter.mp hn).2⟩
    · intro n hn m hm he
      exact congrArg Fin.val he
    · intro a ha
      refine ⟨a.val, mem_filter.mpr ⟨mem_range.mpr a.isLt,
        (integerResidueIff hW s a.val).mpr (mem_filter.mp ha).2⟩, ?_⟩
      rfl
  rw [he, progressionSubclassCard hW hWQ]

/-- Paper: lem:sg-progressions (Lemma C.2), the stated interval
bound for the actual D(s,W), with no asymptotic or analytical assumption. -/
theorem classFactorBounds {c t : ℕ} (d : LambertDigits.Resonance.Natural.PureLocalFactors c t)
    (b : ℕ) (m s : ℤ) {W : ℕ} (u : ℝ)
    (hW : 0 < W) (hWQ : W ∣ modelPeriod u) :
    0 ≤ classFactor d b m s W u ∧ classFactor d b m s W u ≤ 1 := by
  refine ⟨classFactor_nonneg d b m s W u, ?_⟩
  have hc : (((range (modelPeriod u)).filter (fun n : ℕ =>
      (n : ℤ) % (W : ℤ) = s % (W : ℤ) ∧
      (t : ℤ) ∣ (recordedExponent d u (n + b) : ℤ) - recordedExponent d u n - m)).card : ℝ) ≤
      ((modelPeriod u / W : ℕ) : ℝ) := by
    have hh := card_le_card (show
      (range (modelPeriod u)).filter (fun n : ℕ =>
        (n : ℤ) % (W : ℤ) = s % (W : ℤ) ∧
        (t : ℤ) ∣ (recordedExponent d u (n + b) : ℤ) - recordedExponent d u n - m) ⊆
      (range (modelPeriod u)).filter (fun n : ℕ =>
        (n : ℤ) % (W : ℤ) = s % (W : ℤ)) from by
          intro n hn
          exact mem_filter.mpr ⟨(mem_filter.mp hn).1, (mem_filter.mp hn).2.1⟩)
    rw [integerProgressionResidueCard hW hWQ] at hh
    exact_mod_cast hh
  have hWr : (0 : ℝ) < W := by exact_mod_cast hW
  have hQr : (0 : ℝ) < modelPeriod u := by exact_mod_cast modelPeriod_pos u
  calc
    classFactor d b m s W u ≤ (W : ℝ) / modelPeriod u * (modelPeriod u / W : ℕ) :=
      mul_le_mul_of_nonneg_left hc (by positivity)
    _ = 1 := by
      rw [Nat.cast_div hWQ hWr.ne']
      field_simp

/-- Paper: lem:sg-progressions (Lemma C.2), for t=1 every residue
is retained and the actual class factor is exactly one. -/
theorem classFactorExponentOne {c : ℕ} (d : LambertDigits.Resonance.Natural.PureLocalFactors c 1)
    (b : ℕ) (m s : ℤ) {W : ℕ} (u : ℝ)
    (hW : 0 < W) (hWQ : W ∣ modelPeriod u) : classFactor d b m s W u = 1 := by
  have hWr : (0 : ℝ) < W := by exact_mod_cast hW
  have hQr : (0 : ℝ) < modelPeriod u := by exact_mod_cast modelPeriod_pos u
  simp only [classFactor, Nat.cast_one, one_dvd, and_true,
    integerProgressionResidueCard hW hWQ, Nat.cast_div hWQ hWr.ne']
  field_simp

end LambertDigits.Pairs.FixedGap

#print axioms LambertDigits.Pairs.FixedGap.classFactorBounds
#print axioms LambertDigits.Pairs.FixedGap.classFactorExponentOne
