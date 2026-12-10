import LambertDigits.Applications.Classical.WeightedVectorsDefinitions
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Actual weighted exponent vectors

An explicit slack coordinate connects stars-and-bars counting to Mathlib's
finite Finsupp antidiagonal. All weights are positive. Summation over the
exact weight fiber uses an actual sigma-fiber bijection.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Applications.Classical

/-- Add a slack coordinate to a genuinely counted unweighted vector. -/
def unweightedVectorsLEEquivAntidiag (h v : ℕ) :
    WeightedVectorsLE (fun _ : Fin h => 1) v ≃
      ((Finset.univ : Finset (Fin (h + 1))).finsuppAntidiag v) where
  toFun e := ⟨Finsupp.equivFunOnFinite.symm (Fin.cons (v - ∑ i, e.1 i) e.1), by
    apply Finset.mem_finsuppAntidiag.mpr
    refine ⟨?_, Finset.subset_univ _⟩
    change (∑ i : Fin (h + 1), Fin.cons (v - ∑ j, e.1 j) e.1 i) = v
    rw [Fin.sum_cons]
    exact Nat.sub_add_cancel (by simpa using e.2)⟩
  invFun w := ⟨fun i => w.1 i.succ, by
    have hw := (Finset.mem_finsuppAntidiag.mp w.2).1
    rw [Fin.sum_univ_succ] at hw
    simpa only [one_mul] using (show (∑ i : Fin h, w.1 i.succ) ≤ v by omega)⟩
  left_inv e := by
    apply Subtype.ext
    rfl
  right_inv w := by
    apply Subtype.ext
    apply Finsupp.ext
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · change v - (∑ j : Fin h, w.1 j.succ) = w.1 0
      have hw := (Finset.mem_finsuppAntidiag.mp w.2).1
      rw [Fin.sum_univ_succ] at hw
      omega
    · rfl

instance weightedVectorsLE_one_finite (h v : ℕ) :
    Finite (WeightedVectorsLE (fun _ : Fin h => 1) v) :=
  Finite.of_injective (unweightedVectorsLEEquivAntidiag h v)
    (unweightedVectorsLEEquivAntidiag h v).injective

/-- Exact stars-and-bars cardinality, including h=0 and v=0. -/
theorem weightedVectorCount_one (h v : ℕ) :
    weightedVectorCount (fun _ : Fin h => 1) v = (v + h).choose h := by
  rw [weightedVectorCount, Nat.card_congr (unweightedVectorsLEEquivAntidiag h v),
    Nat.card_eq_finsetCard, Finset.card_finsuppAntidiag_nat_eq_choose]
  simp only [Finset.card_univ, Fintype.card_fin]
  rw [show h + 1 + v - 1 = v + h by omega]
  exact Nat.choose_symm_add

/-- Positivity of every weight permits forgetting the weights injectively. -/
def weightedVectorsForgetWeights {h : ℕ} (f : Fin h → ℕ)
    (hf : ∀ i, 0 < f i) (v : ℕ) :
    WeightedVectorsLE f v ↪ WeightedVectorsLE (fun _ : Fin h => 1) v where
  toFun e := ⟨e.1, by
    calc
      (∑ i, 1 * e.1 i) ≤ ∑ i, f i * e.1 i := by
        apply Finset.sum_le_sum
        intro i _
        exact Nat.mul_le_mul_right (e.1 i) (hf i)
      _ ≤ v := e.2⟩
  inj' := by
    intro e w hew
    exact Subtype.ext (congrArg
      (fun z : WeightedVectorsLE (fun _ : Fin h => 1) v => z.1) hew)

theorem weightedVectorsLE_finite {h : ℕ} (f : Fin h → ℕ)
    (hf : ∀ i, 0 < f i) (v : ℕ) : Finite (WeightedVectorsLE f v) :=
  Finite.of_injective (weightedVectorsForgetWeights f hf v)
    (weightedVectorsForgetWeights f hf v).injective

theorem weightedVectorsEQ_finite {h : ℕ} (f : Fin h → ℕ)
    (hf : ∀ i, 0 < f i) (v : ℕ) : Finite (WeightedVectorsEQ f v) := by
  letI := weightedVectorsLE_finite f hf v
  let incl : WeightedVectorsEQ f v → WeightedVectorsLE f v := fun e => ⟨e.1, e.2.le⟩
  apply Finite.of_injective incl
  intro e w hew
  exact Subtype.ext (congrArg (fun z : WeightedVectorsLE f v => z.1) hew)

theorem weightedVectorCount_pos {h : ℕ} (f : Fin h → ℕ)
    (hf : ∀ i, 0 < f i) (v : ℕ) : 1 ≤ weightedVectorCount f v := by
  letI := weightedVectorsLE_finite f hf v
  letI : Nonempty (WeightedVectorsLE f v) := ⟨⟨fun _ => 0, by simp⟩⟩
  exact Nat.card_pos

theorem dimension_le_sum_weights {h : ℕ} (f : Fin h → ℕ)
    (hf : ∀ i, 0 < f i) : h ≤ ∑ i, f i := by
  calc
    h = ∑ _i : Fin h, 1 := by simp
    _ ≤ ∑ i, f i := Finset.sum_le_sum (fun i _ => hf i)

/-- The literal paper binomial bound on the actual weighted vector count. -/
theorem weightedVectorCount_le_choose {h d : ℕ} (f : Fin h → ℕ)
    (hf : ∀ i, 0 < f i) (hhd : h ≤ d) (v : ℕ) :
    weightedVectorCount f v ≤ (v + d).choose d := by
  have hcard : weightedVectorCount f v ≤ weightedVectorCount (fun _ : Fin h => 1) v :=
    Nat.card_le_card_of_injective (weightedVectorsForgetWeights f hf v)
      (weightedVectorsForgetWeights f hf v).injective
  rw [weightedVectorCount_one] at hcard
  have hchoose : (v + h).choose h ≤ (v + d).choose d := by
    rw [← Nat.choose_symm_add (a := v) (b := h),
      ← Nat.choose_symm_add (a := v) (b := d)]
    exact Nat.choose_le_choose v (Nat.add_le_add_left hhd v)
  exact hcard.trans hchoose

theorem weightedVectorCount_le_basePow {h d : ℕ} (f : Fin h → ℕ)
    (hf : ∀ i, 0 < f i) (hhd : h ≤ d) (v : ℕ) :
    weightedVectorCount f v ≤ (d + 1) ^ v := by
  apply (weightedVectorCount_le_choose f hf hhd v).trans
  rw [← Nat.choose_symm_add (a := v) (b := d), Nat.add_comm v d]
  exact Nat.choose_add_le_add_one_pow d v

theorem weightedVectorCount_le_twoPow {h d : ℕ} (f : Fin h → ℕ)
    (hf : ∀ i, 0 < f i) (hhd : h ≤ d) (v : ℕ) :
    weightedVectorCount f v ≤ 2 ^ (v + d) :=
  (weightedVectorCount_le_choose f hf hhd v).trans (Nat.choose_le_two_pow (v + d) d)

theorem weightedVectorCount_bounds {h d : ℕ} (f : Fin h → ℕ)
    (hf : ∀ i, 0 < f i) (hhd : h ≤ d) (v : ℕ) :
    1 ≤ weightedVectorCount f v ∧ weightedVectorCount f v ≤ (v + d).choose d ∧
      weightedVectorCount f v ≤ min ((d + 1) ^ v) (2 ^ (v + d)) := by
  exact ⟨weightedVectorCount_pos f hf v, weightedVectorCount_le_choose f hf hhd v,
    le_min (weightedVectorCount_le_basePow f hf hhd v)
      (weightedVectorCount_le_twoPow f hf hhd v)⟩

theorem weightedVectorCount_bounds_of_sum_le {h d : ℕ} (f : Fin h → ℕ)
    (hf : ∀ i, 0 < f i) (hsum : (∑ i, f i) ≤ d) (v : ℕ) :
    1 ≤ weightedVectorCount f v ∧ weightedVectorCount f v ≤ (v + d).choose d ∧
      weightedVectorCount f v ≤ min ((d + 1) ^ v) (2 ^ (v + d)) :=
  weightedVectorCount_bounds f hf ((dimension_le_sum_weights f hf).trans hsum) v

theorem weightedVectorCount_zero {h : ℕ} (f : Fin h → ℕ)
    (hf : ∀ i, 0 < f i) : weightedVectorCount f 0 = 1 := by
  apply Nat.le_antisymm
  · simpa using weightedVectorCount_le_choose f hf (le_refl h) 0
  · exact weightedVectorCount_pos f hf 0

/-- The actual exact-weight fibers partition the vectors with weight at most v. -/
def weightedVectors_sigmaEquiv {h : ℕ} (f : Fin h → ℕ) (v : ℕ) :
    (Σ j : Fin (v + 1), WeightedVectorsEQ f j.1) ≃ WeightedVectorsLE f v where
  toFun e := ⟨e.2.1, by rw [e.2.2]; exact Nat.le_of_lt_succ e.1.2⟩
  invFun e := ⟨⟨∑ i, f i * e.1 i, Nat.lt_succ_of_le e.2⟩, ⟨e.1, rfl⟩⟩
  left_inv e := by
    rcases e with ⟨⟨j, hj⟩, ⟨w, hw⟩⟩
    change (∑ i, f i * w i) = j at hw
    subst j
    rfl
  right_inv e := rfl

theorem sum_weightedExactVectorCount {h : ℕ} (f : Fin h → ℕ)
    (hf : ∀ i, 0 < f i) (v : ℕ) :
    (∑ j ∈ Finset.range (v + 1), weightedExactVectorCount f j) =
      weightedVectorCount f v := by
  letI (j : Fin (v + 1)) : Finite (WeightedVectorsEQ f j.1) :=
    weightedVectorsEQ_finite f hf j.1
  have heq := Nat.card_congr (weightedVectors_sigmaEquiv f v)
  rw [Nat.card_sigma] at heq
  rw [← Fin.sum_univ_eq_sum_range]
  exact heq

theorem weightedExactVectorCount_zero {h : ℕ} (f : Fin h → ℕ)
    (hf : ∀ i, 0 < f i) : weightedExactVectorCount f 0 = 1 := by
  simpa [weightedVectorCount_zero f hf] using sum_weightedExactVectorCount f hf 0

/-- A constant positive weight is removed by integer division of the budget. -/
def weightedVectorsConstEquiv (h f v : ℕ) (hf : 0 < f) :
    WeightedVectorsLE (fun _ : Fin h => f) v ≃
      WeightedVectorsLE (fun _ : Fin h => 1) (v / f) :=
  Equiv.subtypeEquivRight (fun e => by
    simp only [← Finset.mul_sum, one_mul]
    simpa only [Nat.mul_comm] using (Nat.le_div_iff_mul_le hf).symm)

theorem weightedVectorCount_const (h f v : ℕ) (hf : 0 < f) :
    weightedVectorCount (fun _ : Fin h => f) v = (v / f + h).choose h := by
  rw [weightedVectorCount, Nat.card_congr (weightedVectorsConstEquiv h f v hf)]
  exact weightedVectorCount_one h (v / f)

theorem weightedVectorCount_const_one (h f : ℕ) (hf : 0 < f) :
    weightedVectorCount (fun _ : Fin h => f) 1 = if f = 1 then h + 1 else 1 := by
  rw [weightedVectorCount_const h f 1 hf]
  by_cases hf1 : f = 1
  · simp [hf1, Nat.add_comm]
  · have hlt : 1 < f := by omega
    simp [hf1, Nat.div_eq_of_lt hlt]

/-- The precise first-prime dichotomy when the common residue degree satisfies hf=d. -/
theorem weightedVectorCount_const_one_degree {h f d : ℕ} (hf : 0 < f)
    (hdeg : h * f = d) :
    weightedVectorCount (fun _ : Fin h => f) 1 = if f = 1 then d + 1 else 1 := by
  rw [weightedVectorCount_const_one h f hf]
  by_cases hf1 : f = 1
  · have hhd : h = d := by simpa [hf1] using hdeg
    simp [hf1, hhd]
  · simp [hf1]

end LambertDigits.Applications.Classical

#print axioms LambertDigits.Applications.Classical.weightedVectorCount_one
#print axioms LambertDigits.Applications.Classical.weightedVectorCount_bounds
#print axioms LambertDigits.Applications.Classical.sum_weightedExactVectorCount
#print axioms LambertDigits.Applications.Classical.weightedVectorCount_const
#print axioms LambertDigits.Applications.Classical.weightedVectorCount_const_one_degree
