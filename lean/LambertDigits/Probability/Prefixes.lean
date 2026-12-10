import LambertDigits.Probability.Foundations
import Mathlib.Algebra.BigOperators.Fin

/-!
# Prefix conditioning on finite paths

Zero-mass prefixes of conditional rows are filled with the corresponding
reference row. Every average is taken under the actual path law.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section
open scoped BigOperators Classical
open Finset

namespace LambertDigits.Probability

variable {α : Type*} [Fintype α] {k : ℕ}

private theorem sum_div_const {ι : Type*} (T : Finset ι) (f : ι → ℝ) (c : ℝ) :
    (∑ i ∈ T, f i) / c = ∑ i ∈ T, f i / c := by
  simp only [div_eq_mul_inv, Finset.sum_mul]

/-- Two paths agree strictly before time `n`. -/
def equalTo (n : ℕ) (x y : Fin k → α) : Prop :=
  ∀ i, i.val < n → x i = y i

/-- A test known before time `n` is constant on prefix fibers. -/
def predictable {β : Type*} (n : ℕ) (f : (Fin k → α) → β) : Prop :=
  ∀ x y, equalTo n x y → f x = f y

/-- The mass of the observed prefix. -/
def prefixMass (P : (Fin k → α) → ℝ) (n : ℕ) (x : Fin k → α) : ℝ :=
  by classical exact ∑ y, if equalTo n x y then P y else 0

/-- The joint mass of prefix and current site value. -/
def rowsMass (P : (Fin k → α) → ℝ) (i : Fin k) (x : Fin k → α) (z : α) : ℝ :=
  by classical exact ∑ y, if equalTo i.val x y ∧ y i = z then P y else 0

/-- The conditional site distribution. On zero-mass prefixes the fixed reference is the fallback. -/
def conditionalRow (P : (Fin k → α) → ℝ) (q : Fin k → α → ℝ)
    (i : Fin k) (x : Fin k → α) (z : α) : ℝ :=
  by classical exact if prefixMass P i.val x = 0 then q i z
  else rowsMass P i x z / prefixMass P i.val x

/-- The conditional average of an arbitrary path test; zero on zero-mass prefixes. -/
def conditionalExpectation (P : (Fin k → α) → ℝ) (n : ℕ)
    (f : (Fin k → α) → ℝ) (x : Fin k → α) : ℝ :=
  by classical exact (∑ y, if equalTo n x y then P y * f y else 0) / prefixMass P n x

@[refl] theorem equalTo.refl (n : ℕ) (x : Fin k → α) : equalTo n x x := by
  intro i _
  rfl

@[symm] theorem equalTo.symm {n : ℕ} {x y : Fin k → α}
    (h : equalTo n x y) : equalTo n y x := by
  intro i hi
  exact (h i hi).symm

@[trans] theorem equalTo.trans {n : ℕ} {x y z : Fin k → α}
    (hxy : equalTo n x y) (hyz : equalTo n y z) : equalTo n x z := by
  intro i hi
  exact (hxy i hi).trans (hyz i hi)

theorem equalTo.mono {n m : ℕ} {x y : Fin k → α}
    (h : equalTo n x y) (hmn : m ≤ n) : equalTo m x y := by
  intro i hi
  exact h i (lt_of_lt_of_le hi hmn)

@[simp] theorem equal_to_zero (x y : Fin k → α) : equalTo 0 x y := by
  intro i hi
  exact False.elim (Nat.not_lt_zero _ hi)

@[simp] theorem equal_to_end (x y : Fin k → α) : equalTo k x y ↔ x = y := by
  constructor
  · intro h
    funext i
    exact h i i.isLt
  · rintro rfl
    exact equalTo.refl _ _

theorem equal_to_succ (i : Fin k) (x y : Fin k → α) :
    equalTo (i.val + 1) x y ↔ equalTo i.val x y ∧ y i = x i := by
  constructor
  · intro h
    exact ⟨h.mono (Nat.le_succ _), (h i (Nat.lt_succ_self _)).symm⟩
  · rintro ⟨h, hi⟩ j hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hji | hji
    · exact h j hji
    · have : j = i := Fin.ext hji
      subst j
      exact hi.symm

theorem equal_to_fiber {n : ℕ} {x y : Fin k → α} (h : equalTo n x y)
    (z : Fin k → α) : equalTo n x z ↔ equalTo n y z :=
  ⟨fun h' => h.symm.trans h', fun h' => h.trans h'⟩

theorem prefix_mass_constant (P : (Fin k → α) → ℝ) (n : ℕ) :
    predictable n (prefixMass P n) := by
  intro x y h
  apply Finset.sum_congr rfl
  intro z _
  simp only [equal_to_fiber h z]

theorem rows_mass_constant (P : (Fin k → α) → ℝ) (i : Fin k) (z : α) :
    predictable i.val (fun x => rowsMass P i x z) := by
  intro x y h
  apply Finset.sum_congr rfl
  intro t _
  simp only [equal_to_fiber h t]

theorem conditional_row_constant (P : (Fin k → α) → ℝ) (q : Fin k → α → ℝ)
    (i : Fin k) (z : α) : predictable i.val (fun x => conditionalRow P q i x z) := by
  intro x y h
  simp only [conditionalRow, prefix_mass_constant P i.val x y h,
    rows_mass_constant P i z x y h]

theorem conditional_expectation_constant (P : (Fin k → α) → ℝ) (n : ℕ)
    (f : (Fin k → α) → ℝ) : predictable n (conditionalExpectation P n f) := by
  intro x y h
  simp only [conditionalExpectation, prefix_mass_constant P n x y h]
  congr 1
  apply Finset.sum_congr rfl
  intro z _
  simp only [equal_to_fiber h z]

@[simp] theorem prefix_mass_zero (P : (Fin k → α) → ℝ) (x : Fin k → α) :
    prefixMass P 0 x = ∑ y, P y := by
  simp [prefixMass]

@[simp] theorem prefix_mass_end (P : (Fin k → α) → ℝ) (x : Fin k → α) :
    prefixMass P k x = P x := by
  classical
  simp [prefixMass, eq_comm]

theorem prefix_mass_succ (P : (Fin k → α) → ℝ) (i : Fin k) (x : Fin k → α) :
    prefixMass P (i.val + 1) x = rowsMass P i x (x i) := by
  simp only [prefixMass, rowsMass, equal_to_succ]

theorem prefix_mass_nonneg {P : (Fin k → α) → ℝ} (hP : ∀ x, 0 ≤ P x)
    (n : ℕ) (x : Fin k → α) : 0 ≤ prefixMass P n x := by
  unfold prefixMass
  exact Finset.sum_nonneg fun y _ => by split_ifs <;> simp_all

theorem rows_mass_nonneg {P : (Fin k → α) → ℝ} (hP : ∀ x, 0 ≤ P x)
    (i : Fin k) (x : Fin k → α) (z : α) : 0 ≤ rowsMass P i x z := by
  unfold rowsMass
  exact Finset.sum_nonneg fun y _ => by split_ifs <;> simp_all

theorem weight_le_prefix_mass {P : (Fin k → α) → ℝ} (hP : ∀ x, 0 ≤ P x)
    (n : ℕ) (x : Fin k → α) : P x ≤ prefixMass P n x := by
  classical
  calc
    P x = (if equalTo n x x then P x else 0) := by simp [equalTo.refl]
    _ ≤ ∑ y, if equalTo n x y then P y else 0 :=
      Finset.single_le_sum (f := fun y => if equalTo n x y then P y else 0)
        (fun y _ => by split_ifs <;> simp_all) (Finset.mem_univ x)

theorem weight_le_rows_mass {P : (Fin k → α) → ℝ} (hP : ∀ x, 0 ≤ P x)
    (i : Fin k) (x : Fin k → α) : P x ≤ rowsMass P i x (x i) := by
  classical
  calc
    P x = (if equalTo i.val x x ∧ x i = x i then P x else 0) := by
      simp [equalTo.refl]
    _ ≤ ∑ y, if equalTo i.val x y ∧ y i = x i then P y else 0 :=
      Finset.single_le_sum (f := fun y => if equalTo i.val x y ∧ y i = x i then P y else 0)
        (fun y _ => by split_ifs <;> simp_all) (Finset.mem_univ x)

theorem prefix_mass_pos {P : (Fin k → α) → ℝ} (hP : ∀ x, 0 ≤ P x)
    (n : ℕ) {x : Fin k → α} (hx : P x ≠ 0) : 0 < prefixMass P n x :=
  (lt_of_le_of_ne (hP x) (Ne.symm hx)).trans_le (weight_le_prefix_mass hP n x)

theorem weight_zero_of_prefix_zero {P : (Fin k → α) → ℝ} (hP : ∀ x, 0 ≤ P x)
    (n : ℕ) {x : Fin k → α} (hx : prefixMass P n x = 0) : P x = 0 := by
  exact le_antisymm (hx ▸ weight_le_prefix_mass hP n x) (hP x)

theorem sum_rows_mass (P : (Fin k → α) → ℝ) (i : Fin k) (x : Fin k → α) :
    ∑ z, rowsMass P i x z = prefixMass P i.val x := by
  classical
  unfold rowsMass prefixMass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  by_cases h : equalTo i.val x y
  · simp [h]
  · simp [h]

theorem conditional_row_nonneg {P : (Fin k → α) → ℝ} {q : Fin k → α → ℝ}
    (hP : ∀ x, 0 ≤ P x) (hq : ∀ i z, 0 ≤ q i z)
    (i : Fin k) (x : Fin k → α) (z : α) : 0 ≤ conditionalRow P q i x z := by
  unfold conditionalRow
  split_ifs
  · exact hq i z
  · exact div_nonneg (rows_mass_nonneg hP i x z) (prefix_mass_nonneg hP i.val x)

theorem sum_conditional_row {P : (Fin k → α) → ℝ} {q : Fin k → α → ℝ}
    (hq : ∀ i, ∑ z, q i z = 1) (i : Fin k) (x : Fin k → α) :
    ∑ z, conditionalRow P q i x z = 1 := by
  classical
  by_cases h : prefixMass P i.val x = 0
  · simp [conditionalRow, h, hq]
  · simp only [conditionalRow, h, if_false, ← sum_div_const, sum_rows_mass]
    exact div_self h

theorem conditional_row_le_one {P : (Fin k → α) → ℝ} {q : Fin k → α → ℝ}
    (hP : ∀ x, 0 ≤ P x) (hq0 : ∀ i z, 0 ≤ q i z)
    (hq1 : ∀ i, ∑ z, q i z = 1) (i : Fin k) (x : Fin k → α) (z : α) :
    conditionalRow P q i x z ≤ 1 := by
  classical
  rw [← sum_conditional_row hq1 i x]
  exact Finset.single_le_sum (fun z _ => conditional_row_nonneg hP hq0 i x z)
    (Finset.mem_univ z)

theorem conditional_row_pos {P : (Fin k → α) → ℝ} (q : Fin k → α → ℝ)
    (hP : ∀ x, 0 ≤ P x) (i : Fin k) {x : Fin k → α} (hx : P x ≠ 0) :
    0 < conditionalRow P q i x (x i) := by
  have hm := prefix_mass_pos hP i.val hx
  simp only [conditionalRow, ne_of_gt hm, if_false]
  exact div_pos ((lt_of_le_of_ne (hP x) (Ne.symm hx)).trans_le
    (weight_le_rows_mass hP i x)) hm

theorem conditional_row_absolute_continuous {P : (Fin k → α) → ℝ}
    {q : Fin k → α → ℝ}
    (hPQ : ∀ x, P x ≠ 0 → ∀ i, q i (x i) ≠ 0)
    (i : Fin k) (x : Fin k → α) : absoluteContinuous (conditionalRow P q i x) (q i) := by
  classical
  intro z hz hqz
  have hrow : rowsMass P i x z = 0 := by
    unfold rowsMass
    apply Finset.sum_eq_zero
    intro y _
    split_ifs with h
    · by_contra hy
      exact hPQ y hy i (h.2 ▸ hqz)
    · rfl
  apply hz
  simp only [conditionalRow, hrow, hqz, zero_div]
  split_ifs <;> rfl

/-- Double-sum form of the finite tower property. The first argument of `f`
is constant on the observed prefix; the second argument remains the actual future. -/
theorem prefix_tower {P : (Fin k → α) → ℝ} (hP : ∀ x, 0 ≤ P x)
    (n : ℕ) (f : (Fin k → α) → (Fin k → α) → ℝ)
    (hf : ∀ x y, equalTo n x y → f x y = f y y) :
    (∑ x, P x * ((∑ y, if equalTo n x y then P y * f x y else 0) /
      prefixMass P n x)) = ∑ y, P y * f y y := by
  classical
  simp only [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  by_cases hy : P y = 0
  · simp [hy]
  have hm : prefixMass P n y ≠ 0 := (prefix_mass_pos hP n hy).ne'
  calc
    (∑ x, P x * ((if equalTo n x y then P y * f x y else 0) *
        (prefixMass P n x)⁻¹)) =
        ∑ x, (if equalTo n y x then P x else 0) *
          ((prefixMass P n y)⁻¹ * (P y * f y y)) := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases hxy : equalTo n x y
      · rw [if_pos hxy, if_pos hxy.symm, hf x y hxy,
          prefix_mass_constant P n x y hxy]
        ring
      · have hyx : ¬ equalTo n y x := fun h => hxy h.symm
        simp [hxy, hyx]
    _ = prefixMass P n y * ((prefixMass P n y)⁻¹ * (P y * f y y)) := by
      rw [← Finset.sum_mul]
      rfl
    _ = P y * f y y := by field_simp

/-- Conditioning preserves expectations. -/
theorem conditional_expectation_expectation {P : (Fin k → α) → ℝ} (hP : ∀ x, 0 ≤ P x)
    (n : ℕ) (f : (Fin k → α) → ℝ) :
    expectation P (conditionalExpectation P n f) = expectation P f := by
  exact prefix_tower hP n (fun _ y => f y) (fun _ _ _ => rfl)

/-- A predictable multiplier can be taken through finite conditioning. -/
theorem conditional_expectation_test {P : (Fin k → α) → ℝ} (hP : ∀ x, 0 ≤ P x)
    (n : ℕ) (f g : (Fin k → α) → ℝ) (hg : predictable n g) :
    expectation P (fun x => g x * conditionalExpectation P n f x) =
      expectation P (fun x => g x * f x) := by
  classical
  have ht := prefix_tower hP n (fun x y => g x * f y)
    (fun x y h => by rw [hg x y h])
  unfold expectation conditionalExpectation
  convert ht using 1
  apply Finset.sum_congr rfl
  intro x _
  congr 1
  dsimp only
  rw [← mul_div_assoc, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro y _
  split_ifs <;> ring

/-- Replacing the current site by its conditional law preserves an expectation
of every test that depends on the past and the current site. -/
theorem conditional_row_expectation {P : (Fin k → α) → ℝ} (q : Fin k → α → ℝ)
    (hP : ∀ x, 0 ≤ P x) (i : Fin k) (f : (Fin k → α) → α → ℝ)
    (hf : ∀ z, predictable i.val (fun x => f x z)) :
    expectation P (fun x => ∑ z, conditionalRow P q i x z * f x z) =
      expectation P (fun x => f x (x i)) := by
  classical
  have ht := prefix_tower hP i.val (fun x y => f x (y i))
    (fun x y h => hf (y i) x y h)
  unfold expectation
  calc
    (∑ x, P x * ∑ z, conditionalRow P q i x z * f x z) =
      ∑ x, P x * ((∑ y, if equalTo i.val x y then P y * f x (y i) else 0) /
        prefixMass P i.val x) := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : prefixMass P i.val x = 0
      · rw [weight_zero_of_prefix_zero hP i.val hx]
        simp
      · congr 1
        simp only [conditionalRow, hx, if_false, div_mul_eq_mul_div,
          ← sum_div_const]
        congr 1
        simp only [rowsMass, Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro y _
        by_cases hxy : equalTo i.val x y
        · simp [hxy]
        · simp [hxy]
    _ = ∑ y, P y * f y (y i) := ht

/-- On a path of positive mass, the conditional atom is the ratio of consecutive
prefix masses. -/
theorem conditional_row_quotient {P : (Fin k → α) → ℝ} (q : Fin k → α → ℝ)
    (hP : ∀ x, 0 ≤ P x) (i : Fin k) {x : Fin k → α} (hx : P x ≠ 0) :
    conditionalRow P q i x (x i) =
      prefixMass P (i.val + 1) x / prefixMass P i.val x := by
  simp only [conditionalRow, (prefix_mass_pos hP i.val hx).ne', if_false,
    prefix_mass_succ]

/-- Logarithms of conditional probabilities telescope under the actual law. -/
theorem log_path_rows {P : (Fin k → α) → ℝ} (q : Fin k → α → ℝ)
    (hP : ∀ x, 0 ≤ P x) (hP1 : ∑ x, P x = 1)
    {x : Fin k → α} (hx : P x ≠ 0) :
    ∑ i, Real.log (conditionalRow P q i x (x i)) = Real.log (P x) := by
  classical
  calc
    (∑ i, Real.log (conditionalRow P q i x (x i))) =
      ∑ i : Fin k, (Real.log (prefixMass P (i.val + 1) x) -
        Real.log (prefixMass P i.val x)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [conditional_row_quotient q hP i hx,
        Real.log_div (prefix_mass_pos hP (i.val + 1) hx).ne'
          (prefix_mass_pos hP i.val hx).ne']
    _ = Real.log (prefixMass P k x) - Real.log (prefixMass P 0 x) := by
      simpa only [Finset.sum_range] using
        (Finset.sum_range_sub (fun n => Real.log (prefixMass P n x)) k)
    _ = Real.log (P x) := by simp [hP1]

/-- Product decomposition of the actual path law along its positive support. -/
theorem path_product_conditional_row {P : (Fin k → α) → ℝ} (q : Fin k → α → ℝ)
    (hP : ∀ x, 0 ≤ P x) (hP1 : ∑ x, P x = 1)
    {x : Fin k → α} (hx : P x ≠ 0) :
    P x = ∏ i, conditionalRow P q i x (x i) := by
  have hp : 0 < P x := lt_of_le_of_ne (hP x) (Ne.symm hx)
  calc
    P x = Real.exp (Real.log (P x)) := (Real.exp_log hp).symm
    _ = Real.exp (∑ i, Real.log (conditionalRow P q i x (x i))) := by
      rw [log_path_rows q hP hP1 hx]
    _ = ∏ i, Real.exp (Real.log (conditionalRow P q i x (x i))) := by
      rw [Real.exp_sum]
    _ = ∏ i, conditionalRow P q i x (x i) := by
      apply Finset.prod_congr rfl
      intro i _
      exact Real.exp_log (conditional_row_pos q hP i hx)

/-- At a site, averaging its conditional relative entropy is the expectation
of the log conditional/reference likelihood ratio at the actual site value. -/
theorem expectation_rows_kl {P : (Fin k → α) → ℝ} (q : Fin k → α → ℝ)
    (hP : ∀ x, 0 ≤ P x) (i : Fin k) :
    expectation P (fun x => kl (conditionalRow P q i x) (q i)) =
      expectation P (fun x => Real.log (conditionalRow P q i x (x i) / q i (x i))) := by
  apply conditional_row_expectation q hP i
  intro z x y h
  exact congrArg (fun t => Real.log (t / q i z))
    (conditional_row_constant P q i z x y h)

/-- Chain rule against a fixed product reference. The outside expectation is
under `P`, and every zero actual atom contributes exactly zero. -/
theorem kl_chain_rule {P : (Fin k → α) → ℝ} (q : Fin k → α → ℝ)
    (hP : ∀ x, 0 ≤ P x) (hP1 : ∑ x, P x = 1)
    (hPQ : ∀ x, P x ≠ 0 → ∀ i, q i (x i) ≠ 0) :
    kl P (fun x => ∏ i, q i (x i)) =
      ∑ i, expectation P (fun x => kl (conditionalRow P q i x) (q i)) := by
  classical
  calc
    kl P (fun x => ∏ i, q i (x i)) =
      expectation P (fun x => ∑ i,
        Real.log (conditionalRow P q i x (x i) / q i (x i))) := by
      unfold kl expectation
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : P x = 0
      · simp [hx]
      · congr 1
        rw [Real.log_div hx (Finset.prod_ne_zero_iff.mpr (fun i _ => hPQ x hx i))]
        have hlog (i : Fin k) :
            Real.log (conditionalRow P q i x (x i) / q i (x i)) =
              Real.log (conditionalRow P q i x (x i)) - Real.log (q i (x i)) :=
          Real.log_div (conditional_row_pos q hP i hx).ne' (hPQ x hx i)
        simp_rw [hlog]
        rw [Finset.sum_sub_distrib, log_path_rows q hP hP1 hx,
          Real.log_prod (fun i _ => hPQ x hx i)]
    _ = ∑ i, expectation P (fun x =>
        Real.log (conditionalRow P q i x (x i) / q i (x i))) := by
      simp only [expectation, Finset.mul_sum]
      rw [Finset.sum_comm]
    _ = ∑ i, expectation P (fun x => kl (conditionalRow P q i x) (q i)) := by
      apply Finset.sum_congr rfl
      intro i _
      exact (expectation_rows_kl q hP i).symm

/-- Predictable tests remain predictable when more past coordinates are available. -/
theorem predictable.mono {β : Type*} {n m : ℕ} {f : (Fin k → α) → β}
    (hf : predictable n f) (hnm : n ≤ m) : predictable m f := by
  intro x y h
  exact hf x y (h.mono hnm)

theorem predictable.constant {β : Type*} (n : ℕ) (b : β) :
    predictable (α := α) (k := k) n (fun _ => b) := by
  intro _ _ _
  rfl

theorem predictable.comp {β γ : Type*} {n : ℕ} {f : (Fin k → α) → β}
    (hf : predictable n f) (g : β → γ) : predictable n (fun x => g (f x)) := by
  intro x y h
  dsimp only
  rw [hf x y h]

theorem predictable.add {n : ℕ} {f g : (Fin k → α) → ℝ}
    (hf : predictable n f) (hg : predictable n g) :
    predictable n (fun x => f x + g x) := by
  intro x y h
  dsimp only
  rw [hf x y h, hg x y h]

theorem predictable.sub {n : ℕ} {f g : (Fin k → α) → ℝ}
    (hf : predictable n f) (hg : predictable n g) :
    predictable n (fun x => f x - g x) := by
  intro x y h
  dsimp only
  rw [hf x y h, hg x y h]

theorem predictable.mul {n : ℕ} {f g : (Fin k → α) → ℝ}
    (hf : predictable n f) (hg : predictable n g) :
    predictable n (fun x => f x * g x) := by
  intro x y h
  dsimp only
  rw [hf x y h, hg x y h]

theorem predictable.div {n : ℕ} {f g : (Fin k → α) → ℝ}
    (hf : predictable n f) (hg : predictable n g) :
    predictable n (fun x => f x / g x) := by
  intro x y h
  dsimp only
  rw [hf x y h, hg x y h]

theorem predictable.sum {ι : Type*} (T : Finset ι) {n : ℕ}
    (f : ι → (Fin k → α) → ℝ) (hf : ∀ j ∈ T, predictable n (f j)) :
    predictable n (fun x => ∑ j ∈ T, f j x) := by
  intro x y h
  apply Finset.sum_congr rfl
  intro j hj
  exact hf j hj x y h

theorem predictable_coordinate (i : Fin k) {n : ℕ} (hin : i.val < n) :
    predictable n (fun x : Fin k → α => x i) := by
  intro x y h
  exact h i hin

theorem conditional_expectation_nonneg {P : (Fin k → α) → ℝ}
    (hP : ∀ x, 0 ≤ P x) (n : ℕ) {f : (Fin k → α) → ℝ}
    (hf : ∀ x, 0 ≤ f x) (x : Fin k → α) : 0 ≤ conditionalExpectation P n f x := by
  apply div_nonneg _ (prefix_mass_nonneg hP n x)
  apply Finset.sum_nonneg
  intro y _
  split_ifs
  · exact mul_nonneg (hP y) (hf y)
  · exact le_rfl

theorem conditional_expectation_mono {P : (Fin k → α) → ℝ}
    (hP : ∀ x, 0 ≤ P x) (n : ℕ) {f g : (Fin k → α) → ℝ}
    (hfg : ∀ x, f x ≤ g x) (x : Fin k → α) :
    conditionalExpectation P n f x ≤ conditionalExpectation P n g x := by
  apply div_le_div_of_nonneg_right _ (prefix_mass_nonneg hP n x)
  apply Finset.sum_le_sum
  intro y _
  split_ifs
  · exact mul_le_mul_of_nonneg_left (hfg y) (hP y)
  · exact le_rfl

theorem conditional_expectation_predictable {P : (Fin k → α) → ℝ} (n : ℕ)
    (f : (Fin k → α) → ℝ) (hf : predictable n f)
    {x : Fin k → α} (hx : prefixMass P n x ≠ 0) :
    conditionalExpectation P n f x = f x := by
  unfold conditionalExpectation
  have he : (∑ y, if equalTo n x y then P y * f y else 0) =
      prefixMass P n x * f x := by
    unfold prefixMass
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro y _
    split_ifs with h
    · rw [hf x y h]
    · simp
  rw [he]
  exact mul_div_cancel_left₀ _ hx

/-- Linearity of finite conditional expectation, including the null-prefix convention. -/
theorem conditional_expectation_add (P : (Fin k → α) → ℝ) (n : ℕ)
    (f g : (Fin k → α) → ℝ) (x : Fin k → α) :
    conditionalExpectation P n (fun y => f y + g y) x =
      conditionalExpectation P n f x + conditionalExpectation P n g x := by
  unfold conditionalExpectation
  rw [← add_div, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro y _
  split_ifs <;> ring

theorem conditional_expectation_sub (P : (Fin k → α) → ℝ) (n : ℕ)
    (f g : (Fin k → α) → ℝ) (x : Fin k → α) :
    conditionalExpectation P n (fun y => f y - g y) x =
      conditionalExpectation P n f x - conditionalExpectation P n g x := by
  unfold conditionalExpectation
  rw [← sub_div, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro y _
  split_ifs <;> ring

theorem conditional_expectation_mul_predictable (P : (Fin k → α) → ℝ) (n : ℕ)
    (f g : (Fin k → α) → ℝ) (hg : predictable n g) (x : Fin k → α) :
    conditionalExpectation P n (fun y => g y * f y) x =
      g x * conditionalExpectation P n f x := by
  unfold conditionalExpectation
  dsimp only
  rw [← mul_div_assoc, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro y _
  split_ifs with h
  · rw [hg x y h]
    ring
  · ring

/-- Pointwise relation between prefix conditioning and the conditional site row.
Only the positive-prefix case is used; null prefixes are harmless in every expectation. -/
theorem conditional_expectation_row {P : (Fin k → α) → ℝ}
    (q : Fin k → α → ℝ) (i : Fin k) (f : (Fin k → α) → α → ℝ)
    (hf : ∀ z, predictable i.val (fun x => f x z))
    {x : Fin k → α} (hx : prefixMass P i.val x ≠ 0) :
    conditionalExpectation P i.val (fun y => f y (y i)) x =
      ∑ z, conditionalRow P q i x z * f x z := by
  classical
  simp only [conditionalExpectation, conditionalRow, hx, if_false,
    div_mul_eq_mul_div, ← sum_div_const]
  congr 1
  simp only [rowsMass, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  by_cases hxy : equalTo i.val x y
  · simp [hxy, hf (y i) x y hxy]
  · simp [hxy]

/-- Iteration of a finite conditional supermartingale. The inequality at each
step is tested under the actual law. No pathwise compensator bound is inserted here. -/
theorem supermartingale_iteration {P : (Fin k → α) → ℝ}
    (hP : ∀ x, 0 ≤ P x) (Z : ℕ → (Fin k → α) → ℝ)
    (hstep : ∀ i : Fin k, ∀ x, P x ≠ 0 →
      conditionalExpectation P i.val (Z (i.val + 1)) x ≤ Z i.val x) :
    expectation P (Z k) ≤ expectation P (Z 0) := by
  have hs (i : Fin k) : expectation P (Z (i.val + 1)) ≤ expectation P (Z i.val) := by
    rw [← conditional_expectation_expectation hP i.val (Z (i.val + 1))]
    unfold expectation
    apply Finset.sum_le_sum
    intro x _
    by_cases hx : P x = 0
    · simp [hx]
    · exact mul_le_mul_of_nonneg_left (hstep i x hx) (hP x)
  have hle : ∀ n, n ≤ k → expectation P (Z n) ≤ expectation P (Z 0) := by
    intro n
    induction n with
    | zero => intro _; exact le_rfl
    | succ n ih =>
      intro hn
      exact (hs ⟨n, Nat.lt_of_succ_le hn⟩).trans (ih (Nat.le_of_succ_le hn))
  exact hle k le_rfl

/-- Predictable factors are orthogonal to centered current-site increments. -/
theorem innovation_test_null {P : (Fin k → α) → ℝ} (q : Fin k → α → ℝ)
    (hP : ∀ x, 0 ≤ P x) (i : Fin k) (f : (Fin k → α) → α → ℝ)
    (hf : ∀ z, predictable i.val (fun x => f x z))
    (g : (Fin k → α) → ℝ) (hg : predictable i.val g) :
    expectation P (fun x => g x *
      (f x (x i) - ∑ z, conditionalRow P q i x z * f x z)) = 0 := by
  classical
  have ht := conditional_row_expectation q hP i (fun x z => g x * f x z)
    (fun z => hg.mul (hf z))
  have he : expectation P (fun x => g x * (∑ z, conditionalRow P q i x z * f x z)) =
      expectation P (fun x => g x * f x (x i)) := by
    convert ht using 1
    unfold expectation
    apply Finset.sum_congr rfl
    intro x _
    congr 1
    dsimp only
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    ring
  simp only [mul_sub]
  rw [expectation_sub, he, sub_self]

/-- Every centered current-site increment has mean zero. -/
theorem innovation_mean_zero {P : (Fin k → α) → ℝ} (q : Fin k → α → ℝ)
    (hP : ∀ x, 0 ≤ P x) (i : Fin k) (f : (Fin k → α) → α → ℝ)
    (hf : ∀ z, predictable i.val (fun x => f x z)) :
    expectation P (fun x =>
      f x (x i) - ∑ z, conditionalRow P q i x z * f x z) = 0 := by
  simpa only [one_mul] using
    innovation_test_null q hP i f hf (fun _ => 1) (predictable.constant _ _)

/-- Finite summation commutes with prefix conditioning, also on null prefixes. -/
theorem conditional_expectation_sum {ι : Type*} (P : (Fin k → α) → ℝ) (n : ℕ)
    (T : Finset ι) (f : ι → (Fin k → α) → ℝ) (x : Fin k → α) :
    conditionalExpectation P n (fun y => ∑ a ∈ T, f a y) x =
      ∑ a ∈ T, conditionalExpectation P n (f a) x := by
  unfold conditionalExpectation
  rw [← sum_div_const]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  by_cases h : equalTo n x y
  · simp only [h, if_true, Finset.mul_sum]
  · simp [h]

end LambertDigits.Probability
