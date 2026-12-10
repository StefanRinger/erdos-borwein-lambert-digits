import LambertDigits.Profiles.Adaptive.PositiveFiberTransportRecords
import LambertDigits.Foundations.Canonical.Foundations_Entropy.ExampleArithmeticAssembly

/-! # Exact original-coordinate readback and true digit targets -/
noncomputable section
open Finset Filter Real LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Pivot
open scoped Classical Topology BigOperators
namespace LambertDigits.Profiles.Adaptive.PositiveTower
open LambertDigits.Foundations.Entropy
set_option backward.isDefEq.respectTransparency false

/-- Paper: prop:positive (Proposition F.32).
The existing convolution observable agrees with its finite list-index sum.
-/
theorem imageListSumEqualsFiniteSum {μ χ : ℝ} {hμ : 0 < μ} {hχ : 2 ≤ χ}
    (F : CentralImageFamily μ χ hμ hχ) (js : List ℕ) (z : centralListsValues μ χ js) :
    imageListSum F js z =
      ∑ i, F.value (js.get i) (centralListsEquivFin μ χ js z i : ℕ) := by
  induction js with
  | nil => simp [imageListSum]
  | cons j js ih =>
    change F.value j (z.1 : ℕ) + imageListSum F js z.2 = _
    rw [ih z.2]
    exact (Fin.sum_univ_succ (fun i : Fin (js.length+1) =>
      F.value ((j::js).get i) (centralListsEquivFin μ χ (j::js) z i : ℕ))).symm

/-- Paper: prop:positive (Proposition F.32), the existing record-fiber
bijection reads exactly the original hidden coordinate in every summand.
-/
theorem imageListSumOnFiber {I D : Type} [Fintype I] [DecidableEq I] [Fintype D]
    {μ χ : ℝ} {hμ : 0 < μ} {hχ : 2 ≤ χ}
    (F : D → CentralImageFamily μ χ hμ hχ) (e : I → Option ℕ)
    (js : D → List ℕ) (κ : hiddenCoordinate e ≃ (Σ d, Fin (js d).length))
    (z : poissonFiberValue μ χ e) (d : D) :
    imageListSum (F d) (js d) (poissonFiberRowsEquiv μ χ e js κ z d) =
      ∑ i : Fin (js d).length, (F d).value ((js d).get i) (z.val (κ.symm ⟨d,i⟩).val) := by
  rw [imageListSumEqualsFiniteSum]
  apply sum_congr rfl
  intro i _
  rw [poisson_fiber_rows_coordinate]

/-- Paper: prop:positive (Proposition F.32), the actual periodic digit target.
-/
def wordCellLeft (B len c : ℕ) (m : ℤ) : ℝ :=
  (m : ℝ) + (c : ℝ) * baseWeight B len

/-- Paper: prop:positive (Proposition F.32), the actual periodic digit target.
-/
def wordCellRight (B len c : ℕ) (m : ℤ) : ℝ :=
  (m : ℝ) + ((c : ℝ)+1) * baseWeight B len

/-- Paper: prop:positive (Proposition F.32), the actual periodic digit target.
-/
theorem wordCellWidth (B len c : ℕ) (m : ℤ) :
    wordCellRight B len c m - wordCellLeft B len c m = baseWeight B len := by
  unfold wordCellRight wordCellLeft
  ring

/-- Paper: prop:positive (Proposition F.32), the actual periodic digit target.
-/
theorem wordCellsSeparated {B len : ℕ} (hB : 2 ≤ B) (hlen : 1 ≤ len)
    (c : ℕ) (m n : ℤ) (hmn : m ≠ n) :
    wordCellRight B len c m + 1/2 ≤ wordCellLeft B len c n ∨
      wordCellRight B len c n + 1/2 ≤ wordCellLeft B len c m := by
  have hdelta : baseWeight B len ≤ (1/2 : ℝ) := by
    apply (baseWeightAntitone hB hlen).trans
    simpa only [baseWeight, pow_one] using
      one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) (by exact_mod_cast hB)
  rcases lt_or_gt_of_ne hmn with hmn | hnm
  · left
    have hi : m+1 ≤ n := by omega
    have hr : (m : ℝ)+1 ≤ n := by exact_mod_cast hi
    unfold wordCellRight wordCellLeft
    nlinarith
  · right
    have hi : n+1 ≤ m := by omega
    have hr : (n : ℝ)+1 ≤ m := by exact_mod_cast hi
    unfold wordCellRight wordCellLeft
    nlinarith

/-- Paper: prop:positive (Proposition F.32).
The actual base-B word code implies membership in its periodic target.
-/
theorem modelWordCodeInCells {B : ℕ} (hB : 0 < B) (len c : ℕ) (x : ℝ)
    (hx : modelWordCode B len x = c) :
    x ∈ ⋃ m : ℤ, Set.Icc (wordCellLeft B len c m) (wordCellRight B len c m) := by
  have hB0 : (0 : ℝ) < B := by exact_mod_cast hB
  have hA : 0 < (B : ℝ)^len := pow_pos hB0 _
  have hnn : 0 ≤ (B : ℝ)^len * Int.fract x := mul_nonneg hA.le (Int.fract_nonneg x)
  have hcell : (c : ℝ) ≤ (B : ℝ)^len * Int.fract x ∧
      (B : ℝ)^len * Int.fract x < (c : ℝ)+1 := (Nat.floor_eq_iff hnn).mp hx
  have hlo : (c : ℝ)/(B : ℝ)^len ≤ Int.fract x :=
    (div_le_iff₀ hA).mpr (by nlinarith [hcell.1])
  have hhi : Int.fract x ≤ ((c : ℝ)+1)/(B : ℝ)^len :=
    (le_div_iff₀ hA).mpr (by nlinarith [hcell.2])
  have hfract : (⌊x⌋ : ℝ)+Int.fract x = x := by unfold Int.fract; ring
  apply Set.mem_iUnion.mpr
  refine ⟨⌊x⌋, ?_⟩
  simp only [Set.mem_Icc, wordCellLeft, wordCellRight, baseWeight,
    div_eq_mul_inv, one_mul] at hlo hhi ⊢
  constructor <;> linarith

/-- Paper: prop:positive (Proposition F.32), equality of actual
digit names supplies the exact periodic target for the atom estimate.
-/
theorem modelDigitNameInCells {B : ℕ} (hB : 0 < B) (len : ℕ) (x y : ℝ)
    (hxy : modelDigitsName B len x = modelDigitsName B len y) :
    x ∈ ⋃ m : ℤ, Set.Icc (wordCellLeft B len (modelWordCode B len y) m)
      (wordCellRight B len (modelWordCode B len y) m) :=
  modelWordCodeInCells hB len _ x ((model_digits_name_eq_iff_code hB len x y).mp hxy)

end LambertDigits.Profiles.Adaptive.PositiveTower
#print axioms LambertDigits.Profiles.Adaptive.PositiveTower.imageListSumEqualsFiniteSum
#print axioms LambertDigits.Profiles.Adaptive.PositiveTower.imageListSumOnFiber
#print axioms LambertDigits.Profiles.Adaptive.PositiveTower.wordCellWidth
#print axioms LambertDigits.Profiles.Adaptive.PositiveTower.wordCellsSeparated
#print axioms LambertDigits.Profiles.Adaptive.PositiveTower.modelWordCodeInCells
#print axioms LambertDigits.Profiles.Adaptive.PositiveTower.modelDigitNameInCells
