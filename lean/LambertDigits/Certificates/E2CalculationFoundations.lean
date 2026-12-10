import LambertDigits.Certificates.E2CalculationData

/-!
# Positive finite kernels and rounded-down integer lower weights

The basic operation is used for prime marks, mark sums, and carries.
Rounding down loses mass; no renormalization is performed.
-/

set_option maxHeartbeats 800000

open Finset
open scoped BigOperators

namespace LambertDigits.Certificates

/-- A finite positive transition kernel, with target states beyond the cap discarded. -/
def e2Kernel (C : ℕ) (op : ℕ → ℕ → ℕ)
    (left right : Fin (C + 1) → ℚ) (a : Fin (C + 1)) : ℚ :=
  ∑ s : Fin (C + 1), ∑ c : Fin (C + 1),
    if op s.val c.val = a.val then left s * right c else 0

/-- The same operation on integer weights. -/
def e2IntegerKernel (C : ℕ) (op : ℕ → ℕ → ℕ)
    (left right : Fin (C + 1) → ℕ) (a : Fin (C + 1)) : ℕ :=
  ∑ s : Fin (C + 1), ∑ c : Fin (C + 1),
    if op s.val c.val = a.val then left s * right c else 0

/-- One downward-rounded update on the common grid `1/S`. -/
def e2RoundedKernel (S C : ℕ) (op : ℕ → ℕ → ℕ)
    (left right : Fin (C + 1) → ℕ) (a : Fin (C + 1)) : ℕ :=
  e2IntegerKernel C op left right a / S

/-- A grid numerator regarded as its rational lower weight. -/
def e2GridWeight (S C : ℕ) (w : Fin (C + 1) → ℕ) (a : Fin (C + 1)) : ℚ :=
  (w a : ℚ) / S

theorem e2GridWeight_nonneg (S C : ℕ) (w : Fin (C + 1) → ℕ) (a : Fin (C + 1)) :
    0 ≤ e2GridWeight S C w a := by
  unfold e2GridWeight
  positivity

theorem e2Kernel_nonneg (C : ℕ) (op : ℕ → ℕ → ℕ)
    {left right : Fin (C + 1) → ℚ}
    (hl : ∀ s, 0 ≤ left s) (hr : ∀ c, 0 ≤ right c) (a : Fin (C + 1)) :
    0 ≤ e2Kernel C op left right a := by
  unfold e2Kernel
  apply Finset.sum_nonneg
  intro s hs
  apply Finset.sum_nonneg
  intro c hc
  split_ifs
  · exact mul_nonneg (hl s) (hr c)
  · exact le_rfl

theorem e2Kernel_mono (C : ℕ) (op : ℕ → ℕ → ℕ)
    {left right upperLeft upperRight : Fin (C + 1) → ℚ}
    (hl0 : ∀ s, 0 ≤ left s) (hr0 : ∀ c, 0 ≤ right c)
    (hl : ∀ s, left s ≤ upperLeft s) (hr : ∀ c, right c ≤ upperRight c)
    (a : Fin (C + 1)) :
    e2Kernel C op left right a ≤ e2Kernel C op upperLeft upperRight a := by
  unfold e2Kernel
  apply Finset.sum_le_sum
  intro s hs
  apply Finset.sum_le_sum
  intro c hc
  split_ifs
  · exact mul_le_mul (hl s) (hr c) (hr0 c) ((hl0 s).trans (hl s))
  · exact le_rfl

theorem e2Kernel_grid_eq (S C : ℕ) (op : ℕ → ℕ → ℕ)
    (left right : Fin (C + 1) → ℕ) (a : Fin (C + 1)) :
    e2Kernel C op (e2GridWeight S C left) (e2GridWeight S C right) a =
      (e2IntegerKernel C op left right a : ℚ) / (S : ℚ)^2 := by
  unfold e2Kernel e2IntegerKernel e2GridWeight
  simp only [Nat.cast_sum]
  simp_rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro s hs
  apply Finset.sum_congr rfl
  intro c hc
  split_ifs <;> simp [Nat.cast_mul, div_mul_div_comm, pow_two]

/-- Rounding is certified solely by natural division, with no numerical premise. -/
theorem e2RoundedKernel_le (S C : ℕ) (hS : 0 < S) (op : ℕ → ℕ → ℕ)
    (left right : Fin (C + 1) → ℕ) (a : Fin (C + 1)) :
    e2GridWeight S C (e2RoundedKernel S C op left right) a ≤
      e2Kernel C op (e2GridWeight S C left) (e2GridWeight S C right) a := by
  rw [e2Kernel_grid_eq]
  unfold e2GridWeight e2RoundedKernel
  have h := Nat.div_mul_le_self (e2IntegerKernel C op left right a) S
  have h' : ((e2IntegerKernel C op left right a / S : ℕ) : ℚ) * S ≤
      (e2IntegerKernel C op left right a : ℚ) := by exact_mod_cast h
  have hS' : (0 : ℚ) < S := by exact_mod_cast hS
  apply (div_le_div_iff₀ hS' (pow_pos hS' 2)).mpr
  simpa [pow_two, mul_assoc] using mul_le_mul_of_nonneg_right h' hS'.le

/-- The rounded update preserves any coefficientwise nonnegative lower bounds. -/
theorem e2RoundedKernel_le_of_le (S C : ℕ) (hS : 0 < S) (op : ℕ → ℕ → ℕ)
    (left right : Fin (C + 1) → ℕ)
    {upperLeft upperRight : Fin (C + 1) → ℚ}
    (hl : ∀ s, e2GridWeight S C left s ≤ upperLeft s)
    (hr : ∀ c, e2GridWeight S C right c ≤ upperRight c) (a : Fin (C + 1)) :
    e2GridWeight S C (e2RoundedKernel S C op left right) a ≤
      e2Kernel C op upperLeft upperRight a :=
  (e2RoundedKernel_le S C hS op left right a).trans
    (e2Kernel_mono C op (e2GridWeight_nonneg _ _ _) (e2GridWeight_nonneg _ _ _) hl hr a)

/-- Reusable splitting of a finite vector into head and tail. -/
theorem e2Sum_fin_succ_vectors {α M : Type*} [Fintype α] [AddCommMonoid M]
    (m : ℕ) (f : (Fin (m + 1) → α) → M) :
    ∑ a, f a = ∑ s : α, ∑ b : Fin m → α, f (Fin.cons s b) := by
  rw [← (Fin.consEquiv (fun _ : Fin (m + 1) => α)).sum_comp f,
    Fintype.sum_prod_type]
  rfl

/-- Finite summation over an exact fibre, with no probabilistic assumptions. -/
theorem e2Weighted_fiber_sum {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] (g : α → β) (w : α → ℚ) (f : β → ℚ) :
    ∑ c : β, (∑ a : α, if g a = c then w a else 0) * f c =
      ∑ a : α, w a * f (g a) := by
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  simp

/-- Product weight of a finite independent vector. -/
def e2VectorWeight {C m : ℕ} (w : Fin (C + 1) → ℚ)
    (a : Fin m → Fin (C + 1)) : ℚ := ∏ j, w (a j)

/-- Histogram of a finite weighted sample under a natural-valued label. -/
def e2Histogram {α : Type*} [Fintype α]
    (label : α → ℕ) (weight : α → ℚ) (n : ℕ) : ℚ :=
  ∑ a, if label a = n then weight a else 0

theorem e2Histogram_nonneg {α : Type*} [Fintype α]
    (label : α → ℕ) {weight : α → ℚ} (hw : ∀ a, 0 ≤ weight a) (n : ℕ) :
    0 ≤ e2Histogram label weight n := by
  unfold e2Histogram
  apply Finset.sum_nonneg
  intro a ha
  split_ifs <;> first | exact hw a | exact le_rfl

/-- Dropping labels outside the finite state space can only decrease a positive sum. -/
theorem e2NatFiber_sum_le {α : Type*} [Fintype α] (C : ℕ)
    (label : α → ℕ) {weight : α → ℚ} (hw : ∀ a, 0 ≤ weight a)
    (test : ℕ → ℚ) (ht : ∀ n, 0 ≤ test n) :
    ∑ c : Fin (C + 1), e2Histogram label weight c.val * test c.val ≤
      ∑ a : α, weight a * test (label a) := by
  unfold e2Histogram
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro a ha
  by_cases h : label a ≤ C
  · let i : Fin (C + 1) := ⟨label a, Nat.lt_succ_of_le h⟩
    have hi : ∀ c : Fin (C + 1), label a = c.val ↔ c = i := by
      intro c
      simp [Fin.ext_iff, i, eq_comm]
    simp_rw [hi]
    simp [i]
  · have hi : ∀ c : Fin (C + 1), label a ≠ c.val := by
      intro c hc
      have hc' := c.is_lt
      omega
    simp only [hi, ite_false, zero_mul, Finset.sum_const_zero]
    exact mul_nonneg (hw a) (ht (label a))

/-- A bounded positive kernel is dominated by the full product histogram. -/
theorem e2Kernel_hist_le {α β : Type*} [Fintype α] [Fintype β]
    (C : ℕ) (op : ℕ → ℕ → ℕ) (labelA : α → ℕ) (labelB : β → ℕ)
    {weightA : α → ℚ} {weightB : β → ℚ}
    (ha : ∀ a, 0 ≤ weightA a) (hb : ∀ b, 0 ≤ weightB b) (n : Fin (C + 1)) :
    e2Kernel C op
      (fun s => e2Histogram labelA weightA s.val)
      (fun c => e2Histogram labelB weightB c.val) n ≤
      ∑ a : α, ∑ b : β,
        if op (labelA a) (labelB b) = n.val then weightA a * weightB b else 0 := by
  let test (u v : ℕ) : ℚ := if op u v = n.val then 1 else 0
  have ht (u v : ℕ) : 0 ≤ test u v := by dsimp [test]; split_ifs <;> norm_num
  have hinner (u : ℕ) := e2NatFiber_sum_le C labelB hb (test u) (ht u)
  have htest (u : ℕ) : 0 ≤ ∑ b : β, weightB b * test u (labelB b) :=
    Finset.sum_nonneg fun b _ => mul_nonneg (hb b) (ht _ _)
  calc
    e2Kernel C op _ _ n = ∑ s : Fin (C + 1), e2Histogram labelA weightA s.val *
        ∑ c : Fin (C + 1), e2Histogram labelB weightB c.val * test s.val c.val := by
      unfold e2Kernel
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s hs
      apply Finset.sum_congr rfl
      intro c hc
      dsimp [test]
      split_ifs <;> simp
    _ ≤ ∑ s : Fin (C + 1), e2Histogram labelA weightA s.val *
        ∑ b : β, weightB b * test s.val (labelB b) := by
      apply Finset.sum_le_sum
      intro s hs
      exact mul_le_mul_of_nonneg_left (hinner s.val) (e2Histogram_nonneg _ ha _)
    _ ≤ ∑ a : α, weightA a * ∑ b : β, weightB b * test (labelA a) (labelB b) :=
      e2NatFiber_sum_le C labelA ha _ htest
    _ = _ := by
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a hA
      apply Finset.sum_congr rfl
      intro b hB
      dsimp [test]
      split_ifs <;> simp

end LambertDigits.Certificates
