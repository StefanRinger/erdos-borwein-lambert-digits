import LambertDigits.Foundations.Canonical.Pisot_Geometry.PreparationSymbolicWords
import LambertDigits.Digits.Foundation.BinaryObstruction.Normality

/-! # Integer-base words and their actual cylinders

This is the finite-word adapter needed to compare the greedy Parry definition
with `LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal`. The words here really are functions
`Fin r → ℕ`; no word is replaced by a numerical code in the definition.

The equivalence with codes uses the finite-word identities. No assumption about normality is used.
-/

namespace LambertDigits.Pisot.Geometry

open Classical Filter
open scoped Topology

noncomputable section

/-- The actual length-`r` word of canonical base-`B` digits at position `n`. -/
def integerWord (B : ℕ) (x : ℝ) (r n : ℕ) : Fin r → ℕ :=
  fun i => LambertDigits.Digits.Foundation.BinaryObstruction.digitAt B x (n + i)

/-- The actual word at the rational left endpoint of code `d`. -/
def integerCodeWord (B r d : ℕ) : Fin r → ℕ :=
  integerWord B ((d : ℝ) / (B : ℝ) ^ r) r 0

/-- The cylinder of an actual finite word, in the unit interval. -/
def integerCylinder (B r : ℕ) (w : Fin r → ℕ) : Set ℝ :=
  {x | x ∈ Set.Ico (0 : ℝ) 1 ∧ integerWord B x r 0 = w}

/-- Forgetting the bounds on the original finite-alphabet canonical word gives
exactly `integerWord`. -/
theorem integerWord_eq_canonical {B : ℕ} (hB : 0 < B) (x : ℝ) (r n : ℕ) :
    integerWord B x r n = fun i =>
      (LambertDigits.Averages.wordAt (LambertDigits.Averages.canonicalDigits hB x) n r i).val :=
  rfl

/-- Equality is unchanged when the finite-alphabet word is regarded as a
natural-valued word. -/
theorem integerWord_eq_iff_canonical_eq {B : ℕ} (hB : 0 < B)
    (x y : ℝ) (r n m : ℕ) :
    integerWord B x r n = integerWord B y r m ↔
      LambertDigits.Averages.wordAt (LambertDigits.Averages.canonicalDigits hB x) n r =
        LambertDigits.Averages.wordAt (LambertDigits.Averages.canonicalDigits hB y) m r := by
  constructor
  · intro h
    funext i
    apply Fin.ext
    exact congrFun h i
  · intro h
    funext i
    exact congrArg Fin.val (congrFun h i)

/-- The original code equivalence, with actual natural-valued words and the
canonical project word code. -/
theorem integerWord_eq_iff_code_eq {B : ℕ} (hB : 0 < B)
    (x y : ℝ) (r n : ℕ) :
    integerWord B x r n = integerWord B y r 0 ↔
      LambertDigits.Digits.Foundation.BinaryObstruction.wordAt B r x n = LambertDigits.Averages.wordCode B r y := by
  change integerWord B x r n = integerWord B y r 0 ↔
    LambertDigits.Averages.wordCode B r ((B : ℝ) ^ n * x) = LambertDigits.Averages.wordCode B r y
  rw [integerWord_eq_iff_canonical_eq hB,
    LambertDigits.Averages.wordAt_canonical_shift hB r n x,
    LambertDigits.Averages.wordAt_canonical_eq_iff hB r]

/-- Every valid code recognizes exactly its actual finite word. -/
theorem integerWord_eq_codeWord_iff {B : ℕ} (hB : 0 < B)
    {r d : ℕ} (hd : d < B ^ r) (x : ℝ) (n : ℕ) :
    integerWord B x r n = integerCodeWord B r d ↔
      LambertDigits.Digits.Foundation.BinaryObstruction.wordAt B r x n = d := by
  unfold integerCodeWord
  rw [integerWord_eq_iff_code_eq hB,
    LambertDigits.Averages.wordCode_nat_div_pow hB r d hd]

/-- Every digit of the actual integer-base word is in its alphabet. -/
theorem integerWord_lt {B : ℕ} (hB : 0 < B) (x : ℝ) (r n : ℕ) (i : Fin r) :
    integerWord B x r n i < B :=
  LambertDigits.Digits.Foundation.BinaryObstruction.digitAt_lt hB x (n + i)

/-- In particular, words chosen at rational cylinder endpoints are valid. -/
theorem integerCodeWord_lt {B : ℕ} (hB : 0 < B) (r d : ℕ) (i : Fin r) :
    integerCodeWord B r d i < B :=
  integerWord_lt hB _ r 0 i

/-- Every natural-valued word in the alphabet is realized by a valid code.
This includes the unique word of length zero. -/
theorem exists_integerCodeWord {B : ℕ} (hB : 0 < B) {r : ℕ}
    (w : Fin r → ℕ) (hw : ∀ i, w i < B) :
    ∃ d : ℕ, d < B ^ r ∧ integerCodeWord B r d = w := by
  obtain ⟨v, hv⟩ := LambertDigits.Averages.exists_code_of_symbolic_word hB r
    (fun i => ⟨w i, hw i⟩)
  refine ⟨v.val, v.isLt, ?_⟩
  funext i
  exact congrArg Fin.val (congrFun hv i)

/-- A word containing a digit outside the alphabet never occurs. -/
theorem integerWord_ne_of_not_lt {B : ℕ} (hB : 0 < B) {r : ℕ}
    {w : Fin r → ℕ} (hw : ¬ ∀ i, w i < B) (x : ℝ) (n : ℕ) :
    integerWord B x r n ≠ w := by
  intro h
  apply hw
  intro i
  rw [← h]
  exact integerWord_lt hB x r n i

/-- Consequently the cylinder of any such word is empty. -/
theorem integerCylinder_eq_empty {B : ℕ} (hB : 0 < B) {r : ℕ}
    {w : Fin r → ℕ} (hw : ¬ ∀ i, w i < B) :
    integerCylinder B r w = ∅ := by
  ext x
  simp only [integerCylinder, Set.mem_setOf_eq, Set.mem_empty_iff_false]
  constructor
  · rintro ⟨_, hword⟩
    exact integerWord_ne_of_not_lt hB hw x 0 hword
  · intro h
    exact h.elim

/-- A valid numerical cylinder is contained in the unit interval, including
both the empty-word case and the top cylinder's open upper endpoint. -/
theorem integerCodeCylinder_subset {B : ℕ} (hB : 0 < B) {r d : ℕ}
    (hd : d < B ^ r) :
    PrimeGapNormality.BFree.digitCylinder B r d ⊆ Set.Ico (0 : ℝ) 1 := by
  have hpow : (0 : ℝ) < (B : ℝ) ^ r := pow_pos (by exact_mod_cast hB) r
  have hupper : (d : ℝ) + 1 ≤ (B : ℝ) ^ r := by
    exact_mod_cast Nat.succ_le_iff.mpr hd
  intro x hx
  change (d : ℝ) / (B : ℝ) ^ r ≤ x ∧
    x < ((d : ℝ) + 1) / (B : ℝ) ^ r at hx
  refine ⟨(div_nonneg (Nat.cast_nonneg d) hpow.le).trans hx.1, ?_⟩
  exact hx.2.trans_le ((div_le_one hpow).mpr hupper)

/-- An actual finite-word cylinder is precisely the expected half-open
interval. This is a consequence of the cylinder theorem. -/
theorem integerCylinder_codeWord {B : ℕ} (hB : 0 < B) {r d : ℕ}
    (hd : d < B ^ r) :
    integerCylinder B r (integerCodeWord B r d) =
      Set.Ico ((d : ℝ) / (B : ℝ) ^ r) (((d : ℝ) + 1) / (B : ℝ) ^ r) := by
  ext x
  change (x ∈ Set.Ico (0 : ℝ) 1 ∧ integerWord B x r 0 = integerCodeWord B r d) ↔
    x ∈ PrimeGapNormality.BFree.digitCylinder B r d
  constructor
  · rintro ⟨hx, hword⟩
    have hcode := (integerWord_eq_codeWord_iff hB hd x 0).mp hword
    have hcode' : LambertDigits.Averages.wordCode B r x = d := by
      simpa only [LambertDigits.Digits.Foundation.BinaryObstruction.wordAt, pow_zero, one_mul,
        LambertDigits.Averages.wordCode] using hcode
    have hmem := (LambertDigits.Averages.fract_mem_digitCylinder_iff hB r d x).mpr hcode'
    simpa only [Int.fract_eq_self.mpr hx] using hmem
  · intro hx
    have hx01 := integerCodeCylinder_subset hB hd hx
    refine ⟨hx01, (integerWord_eq_codeWord_iff hB hd x 0).mpr ?_⟩
    have hmem : Int.fract x ∈ PrimeGapNormality.BFree.digitCylinder B r d := by
      simpa only [Int.fract_eq_self.mpr hx01] using hx
    have hcode := (LambertDigits.Averages.fract_mem_digitCylinder_iff hB r d x).mp hmem
    simpa only [LambertDigits.Digits.Foundation.BinaryObstruction.wordAt, pow_zero, one_mul,
      LambertDigits.Averages.wordCode] using hcode

/-- The word-code adapter preserves every finite occurrence count exactly. -/
theorem integerWord_count_codeWord {B : ℕ} (hB : 0 < B) {r d : ℕ}
    (hd : d < B ^ r) (x : ℝ) (N : ℕ) :
    ((Finset.range N).filter (fun n => integerWord B x r n = integerCodeWord B r d)).card =
      ((Finset.range N).filter (fun n => LambertDigits.Digits.Foundation.BinaryObstruction.wordAt B r x n = d)).card := by
  classical
  congr 1
  exact Finset.filter_congr fun n _ => integerWord_eq_codeWord_iff hB hd x n

/-- Canonical project normality is equivalent to frequencies of every actual
finite word: the uniform frequency for valid words and zero otherwise. This
is an equivalence theorem, not a replacement normality definition. -/
theorem isNormal_iff_integerWordFrequency {B : ℕ} (hB : 0 < B) (x : ℝ) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B x ↔
      ∀ (r : ℕ) (w : Fin r → ℕ),
        Tendsto (fun N : ℕ =>
          (((Finset.range N).filter (fun n => integerWord B x r n = w)).card : ℝ) /
            (N : ℝ)) atTop
          (𝓝 (if ∀ i, w i < B then 1 / (B : ℝ) ^ r else 0)) := by
  constructor
  · intro hx r w
    by_cases hw : ∀ i, w i < B
    · obtain ⟨d, hd, hword⟩ := exists_integerCodeWord hB w hw
      rw [← hword]
      simpa only [if_pos (integerCodeWord_lt hB r d),
        integerWord_count_codeWord hB hd] using hx r d hd
    · have hcount (N : ℕ) :
          ((Finset.range N).filter (fun n => integerWord B x r n = w)).card = 0 := by
        rw [Finset.filter_false_of_mem (fun n _ => integerWord_ne_of_not_lt hB hw x n),
          Finset.card_empty]
      simpa only [if_neg hw, hcount, Nat.cast_zero, zero_div] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  · intro hx r d hd
    have h := hx r (integerCodeWord B r d)
    simpa only [if_pos (integerCodeWord_lt hB r d),
      integerWord_count_codeWord hB hd] using h

end

end LambertDigits.Pisot.Geometry

#print axioms LambertDigits.Pisot.Geometry.integerWord_eq_codeWord_iff
#print axioms LambertDigits.Pisot.Geometry.exists_integerCodeWord
#print axioms LambertDigits.Pisot.Geometry.integerCylinder_codeWord
#print axioms LambertDigits.Pisot.Geometry.isNormal_iff_integerWordFrequency
