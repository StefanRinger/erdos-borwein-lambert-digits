import LambertDigits.Profiles.Adaptive.PositiveIntervalTower
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! # Exact base weights and finite later-pivot ranges

Selective copy of the profile-independent B-adic list calculations. The
actual tower using these bounds is the new interval-concentration tower.
-/
noncomputable section
open Filter Real Finset LambertDigits.Digits.Foundation.Pivot
open scoped Classical Topology BigOperators
namespace LambertDigits.Profiles.Adaptive.PositiveTower
open LambertDigits.Foundations.Entropy

/-- Paper: prop:positive (Proposition F.32), the actual finite B-adic pivot geometry.
-/
def baseWeight (B j : ℕ) : ℝ := 1 / (B : ℝ) ^ j

/-- Paper: prop:positive (Proposition F.32), the actual finite B-adic pivot geometry.
-/
theorem baseWeightPositive {B : ℕ} (hB : 2 ≤ B) (j : ℕ) :
    0 < baseWeight B j := by
  have hB0 : (0 : ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  unfold baseWeight
  positivity

/-- Paper: prop:positive (Proposition F.32), the actual finite B-adic pivot geometry.
-/
theorem baseWeightAdd (B i j : ℕ) :
    baseWeight B (i + j) = baseWeight B i * baseWeight B j := by
  simp only [baseWeight, pow_add, one_div_mul_one_div]

/-- Paper: prop:positive (Proposition F.32), the actual finite B-adic pivot geometry.
-/
theorem baseWeightAntitone {B : ℕ} (hB : 2 ≤ B) {i j : ℕ} (hij : i ≤ j) :
    baseWeight B j ≤ baseWeight B i := by
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast (show 1 ≤ B by omega)
  have hB0 : (0 : ℝ) < B := by linarith
  exact one_div_le_one_div_of_le (pow_pos hB0 i) (pow_le_pow_right₀ hB1 hij)

/-- Paper: prop:positive (Proposition F.32), the actual finite B-adic pivot geometry.
-/
theorem baseWeightCeilingLogScale {B : ℕ} (hB : 2 ≤ B)
    {x : ℝ} (hx : 0 < x) (L : ℕ) :
    x * baseWeight B (⌈logb (B : ℝ) x⌉₊ + L) ≤ baseWeight B L := by
  have hB1 : (1 : ℝ) < B := by exact_mod_cast (show 1 < B by omega)
  have hB0 : (0 : ℝ) < B := by linarith
  have hpow : x ≤ (B : ℝ) ^ ⌈logb (B : ℝ) x⌉₊ := by
    have h := (logb_le_iff_le_rpow hB1 hx).mp (Nat.le_ceil (logb (B : ℝ) x))
    simpa only [rpow_natCast] using h
  have hquot : x / (B : ℝ) ^ ⌈logb (B : ℝ) x⌉₊ ≤ 1 :=
    (div_le_one (by positivity)).mpr hpow
  calc
    _ = (x / (B : ℝ) ^ ⌈logb (B : ℝ) x⌉₊) * baseWeight B L := by
      unfold baseWeight
      rw [pow_add]
      ring
    _ ≤ 1 * baseWeight B L :=
      mul_le_mul_of_nonneg_right hquot (baseWeightPositive hB L).le
    _ = baseWeight B L := one_mul _

/-- Paper: prop:positive (Proposition F.32), the actual finite B-adic pivot geometry.
-/
def baseRangeSum (B : ℕ) (R : ℝ) (js : List ℕ) : ℝ :=
  (js.map (fun j => R * baseWeight B j)).sum

/-- Paper: prop:positive (Proposition F.32), the actual finite B-adic pivot geometry.
-/
theorem baseWeightSuccessorLeHalf {B : ℕ} (hB : 2 ≤ B) (j : ℕ) :
    baseWeight B (j + 1) ≤ baseWeight B j / 2 := by
  have hB2 : (2 : ℝ) ≤ B := by exact_mod_cast hB
  have hrec : (1 : ℝ) / (B : ℝ) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) hB2
  calc
    baseWeight B (j + 1) = baseWeight B j * (1 / (B : ℝ)) := by
      rw [baseWeightAdd]
      simp only [baseWeight, pow_one]
    _ ≤ baseWeight B j * (1 / 2) :=
      mul_le_mul_of_nonneg_left hrec (baseWeightPositive hB j).le
    _ = baseWeight B j / 2 := by ring

/-- Paper: prop:positive (Proposition F.32), the actual finite B-adic pivot geometry.
-/
theorem baseRangeSumBound {B : ℕ} (hB : 2 ≤ B) {R : ℝ} (hR : 0 ≤ R)
    (js : List ℕ) {H : ℕ} (hsort : js.Pairwise (fun i j => i < j))
    (hmin : ∀ j ∈ js, H ≤ j) :
    baseRangeSum B R js ≤ 2 * R * baseWeight B H := by
  induction js generalizing H with
  | nil =>
      simp only [baseRangeSum, List.map_nil, List.sum_nil]
      exact mul_nonneg (mul_nonneg (by norm_num) hR) (baseWeightPositive hB H).le
  | cons j js ih =>
      obtain ⟨hfirst, htail⟩ := List.pairwise_cons.mp hsort
      have htailmin : ∀ t ∈ js, j + 1 ≤ t := by
        intro t ht
        have h := hfirst t ht
        omega
      have htailbound := ih htail htailmin
      have hhead := baseWeightAntitone hB (hmin j (by simp))
      have hhalf : 2 * R * baseWeight B (j + 1) ≤ R * baseWeight B j := by
        have h := mul_le_mul_of_nonneg_left (baseWeightSuccessorLeHalf hB j)
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hR)
        nlinarith
      change R * baseWeight B j + baseRangeSum B R js ≤ _
      calc
        _ ≤ R * baseWeight B j + 2 * R * baseWeight B (j + 1) :=
          add_le_add le_rfl htailbound
        _ ≤ 2 * R * baseWeight B j := by linarith
        _ ≤ 2 * R * baseWeight B H :=
          mul_le_mul_of_nonneg_left hhead (mul_nonneg (by norm_num) hR)

/-- Paper: prop:positive (Proposition F.32), the actual finite B-adic pivot geometry.
-/
theorem pivotListWidthBound (B : ℕ) (R : ℝ) (F : ℕ → FiniteSummand)
    (js : List ℕ)
    (hwidth : ∀ j ∈ js, (F j).upper - (F j).lower ≤ R * baseWeight B j) :
    widthSum (js.map F) ≤ baseRangeSum B R js := by
  induction js with
  | nil => simp [widthSum, baseRangeSum]
  | cons j js ih =>
      have ht : ∀ t ∈ js, (F t).upper - (F t).lower ≤ R * baseWeight B t := by
        intro t ht
        exact hwidth t (by simp [ht])
      change (F j).upper - (F j).lower + widthSum (js.map F) ≤
        R * baseWeight B j + baseRangeSum B R js
      exact add_le_add (hwidth j (by simp)) (ih ht)

/-- Paper: prop:positive (Proposition F.32), the actual finite B-adic pivot geometry.
-/
theorem pivotListFullWidth {B : ℕ} (hB : 2 ≤ B) {R : ℝ} (hR : 0 ≤ R)
    (F : ℕ → FiniteSummand) (js : List ℕ) {H : ℕ} {gap : ℝ}
    (hsort : js.Pairwise (fun i j => i < j)) (hmin : ∀ j ∈ js, H ≤ j)
    (hwidth : ∀ j ∈ js, (F j).upper - (F j).lower ≤ R * baseWeight B j)
    (hsize : 2 * R * baseWeight B H < gap) :
    widthSum (js.map F) < gap :=
  ((pivotListWidthBound B R F js hwidth).trans
    (baseRangeSumBound hB hR js hsort hmin)).trans_lt hsize

/-- Paper: prop:positive (Proposition F.32), the actual finite B-adic pivot geometry.
-/
theorem pivotListCapProduct (F : ℕ → FiniteSummand) (js : List ℕ)
    (θ : ℝ) (hcap : ∀ j ∈ js, (F j).cap = θ) :
    LambertDigits.Foundations.Entropy.pivotCapProduct (js.map F) = θ ^ js.length := by
  induction js with
  | nil => simp only [List.map_nil, LambertDigits.Foundations.Entropy.pivotCapProduct, List.prod_nil,
      List.length_nil, pow_zero]
  | cons j js ih =>
      have ht : ∀ t ∈ js, (F t).cap = θ := by
        intro t ht
        exact hcap t (by simp [ht])
      change (F j).cap * LambertDigits.Foundations.Entropy.pivotCapProduct (js.map F) = θ ^ (js.length + 1)
      rw [hcap j (by simp), ih ht, pow_succ]
      ring

end LambertDigits.Profiles.Adaptive.PositiveTower
#print axioms LambertDigits.Profiles.Adaptive.PositiveTower.baseWeightCeilingLogScale
#print axioms LambertDigits.Profiles.Adaptive.PositiveTower.baseRangeSumBound
