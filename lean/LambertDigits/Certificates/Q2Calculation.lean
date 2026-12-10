import LambertDigits.Certificates.Q2MassData
import LambertDigits.Digits.Laws.BinaryCylinder
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Integer carry calculation for the unmarked zero digit

Columns are read from right to left. A prefix of `m+1` columns has
`m` internal carries and a final parity query.
The finite Poisson mass is not renormalized.
-/

open Finset
open scoped BigOperators

namespace LambertDigits.Certificates

/-- The incoming integer carry of a finite column vector. -/
def carryNat : (m : ℕ) → (Fin m → ℕ) → ℕ
  | 0, _ => 0
  | m + 1, a => (a 0 + carryNat m (Fin.tail a)) / 2

theorem carryNat_le (K : ℕ) : ∀ (m : ℕ) (a : Fin m → ℕ),
    (∀ j, a j ≤ K) → carryNat m a ≤ K := by
  intro m
  induction m with
  | zero => intro a ha; simp [carryNat]
  | succ m ih =>
    intro a ha
    have h := ih (Fin.tail a) (fun j => ha j.succ)
    have h0 := ha 0
    simp only [carryNat]
    omega

/-- Integer weight of a retained Poisson column, common denominator `K!`. -/
def q2IntegerWeight (K : ℕ) (s : Fin (K + 1)) : ℕ :=
  K.factorial / s.val.factorial

/-- One unnormalised carry update on the finite state space. -/
def q2CarryStep (K : ℕ) (w : Fin (K + 1) → ℕ) (a : Fin (K + 1)) : ℕ :=
  ∑ c : Fin (K + 1), ∑ s : Fin (K + 1),
    if (s.val + c.val) / 2 = a.val then w c * q2IntegerWeight K s else 0

/-- Integer weight distribution after `m` inner columns. -/
def q2CarryWeights (K : ℕ) : ℕ → Fin (K + 1) → ℕ
  | 0 => fun c => if c = 0 then 1 else 0
  | m + 1 => q2CarryStep K (q2CarryWeights K m)

/-- Final zero bit weight: the head column is tested for parity. -/
def q2ZeroWeight (K m : ℕ) : ℕ :=
  ∑ c : Fin (K + 1), ∑ s : Fin (K + 1),
    if (s.val + c.val) % 2 = 0 then
      q2CarryWeights K m c * q2IntegerWeight K s else 0

/-- The original prefix splits into head and rescaled tail. -/
theorem finiteBinaryPrefix_succ (m : ℕ) (a : Fin (m + 1) → ℕ) :
    finiteBinaryPrefix (m + 1) a =
      ((a 0 : ℝ) + finiteBinaryPrefix m (Fin.tail a)) / 2 := by
  unfold finiteBinaryPrefix
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, zero_add, pow_one, Fin.val_succ]
  rw [add_div, Finset.sum_div]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  simp only [Fin.tail, pow_succ, div_mul_eq_div_div]

theorem finiteBinaryPrefix_nonneg (m : ℕ) (a : Fin m → ℕ) :
    0 ≤ finiteBinaryPrefix m a := by
  unfold finiteBinaryPrefix
  exact Finset.sum_nonneg fun _ _ => by positivity

/-- Exact carry invariant, including values on dyadic boundaries. -/
theorem carryNat_eq_floor_prefix (m : ℕ) (a : Fin m → ℕ) :
    carryNat m a = ⌊finiteBinaryPrefix m a⌋₊ := by
  induction m with
  | zero => simp [carryNat, finiteBinaryPrefix]
  | succ m ih =>
    rw [finiteBinaryPrefix_succ, Nat.floor_div_ofNat]
    rw [add_comm (a 0 : ℝ) (finiteBinaryPrefix m (Fin.tail a)),
      Nat.floor_add_natCast (finiteBinaryPrefix_nonneg _ _) (a 0)]
    simp only [carryNat]
    rw [ih (Fin.tail a), Nat.add_comm]

/-- Fractional parity test, with the actual half-open zero cylinder. -/
theorem half_prefix_zero_iff (s : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    Int.fract (((s : ℝ) + t) / 2) ∈ Set.Ico (0 : ℝ) (1 / 2) ↔
      (s + ⌊t⌋₊) % 2 = 0 := by
  rw [LambertDigits.Digits.Laws.fract_half_nat_add s ht]
  have hf0 := Int.fract_nonneg t
  have hf1 := Int.fract_lt_one t
  constructor
  · intro h
    by_contra hne
    have hmod : (1 : ℝ) ≤ ((s + ⌊t⌋₊) % 2 : ℕ) := by
      exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hne)
    have hh := h.2
    linarith
  · intro h
    rw [h]
    simp only [Nat.cast_zero, zero_add, Set.mem_Ico]
    exact ⟨by positivity, by linarith⟩

/-- Deterministic bridge from the actual fractional zero event to carries. -/
theorem finiteBinaryPrefix_zero_iff (m : ℕ) (a : Fin (m + 1) → ℕ) :
    Int.fract (finiteBinaryPrefix (m + 1) a) ∈ Set.Ico (0 : ℝ) (1 / 2) ↔
      (a 0 + carryNat m (Fin.tail a)) % 2 = 0 := by
  rw [finiteBinaryPrefix_succ, half_prefix_zero_iff _ _ (finiteBinaryPrefix_nonneg _ _),
    carryNat_eq_floor_prefix]

/-- Bounded state of the exact carry; the bound is proved above. -/
def q2CarryState {K m : ℕ} (a : Fin m → Fin (K + 1)) : Fin (K + 1) :=
  ⟨carryNat m (boundedColumnVector a),
    Nat.lt_succ_of_le (carryNat_le K m _ (fun j => Nat.le_of_lt_succ (a j).is_lt))⟩

/-- Product of the unnormalised integer weights of a retained vector. -/
def q2VectorWeight {K m : ℕ} (a : Fin m → Fin (K + 1)) : ℕ :=
  ∏ j : Fin m, q2IntegerWeight K (a j)

private theorem sum_fin_succ_vectors {α M : Type*} [Fintype α] [AddCommMonoid M]
    (m : ℕ) (f : (Fin (m + 1) → α) → M) :
    ∑ a, f a = ∑ s : α, ∑ b : Fin m → α, f (Fin.cons s b) := by
  rw [← (Fin.consEquiv (fun _ : Fin (m + 1) => α)).sum_comp f,
    Fintype.sum_prod_type]
  rfl

private theorem weighted_fiber_sum {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] (g : α → β) (w : α → ℕ) (f : β → ℕ) :
    ∑ c : β, (∑ a : α, if g a = c then w a else 0) * f c =
      ∑ a : α, w a * f (g a) := by
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  simp

private theorem q2CarryStep_factored (K : ℕ) (w : Fin (K + 1) → ℕ)
    (a : Fin (K + 1)) :
    q2CarryStep K w a = ∑ c : Fin (K + 1), w c *
      ∑ s : Fin (K + 1),
        if (s.val + c.val) / 2 = a.val then q2IntegerWeight K s else 0 := by
  unfold q2CarryStep
  simp_rw [Finset.mul_sum, mul_ite, mul_zero]

/-- Distribution invariant: every finite vector contributes its exact weight. -/
theorem q2CarryWeights_eq_vector_sum (K m : ℕ) (c : Fin (K + 1)) :
    q2CarryWeights K m c =
      ∑ a : Fin m → Fin (K + 1),
        if q2CarryState a = c then q2VectorWeight a else 0 := by
  induction m generalizing c with
  | zero =>
    simp [q2CarryWeights, q2CarryState, carryNat, q2VectorWeight, eq_comm]
  | succ m ih =>
    simp only [q2CarryWeights]
    rw [q2CarryStep_factored]
    simp_rw [ih]
    rw [weighted_fiber_sum]
    rw [sum_fin_succ_vectors]
    simp_rw [Finset.mul_sum, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s hs
    apply Finset.sum_congr rfl
    intro a ha
    simp [q2CarryState, q2VectorWeight, q2IntegerWeight, carryNat,
      boundedColumnVector, Fin.ext_iff, Fin.prod_univ_succ, mul_comm] <;> rfl

/-- The final parity step computes the actual finite zero-cylinder weight. -/
theorem q2ZeroWeight_eq_finitePoissonIntegerZeroWeight (K m : ℕ) :
    q2ZeroWeight K m = finitePoissonIntegerZeroWeight (m + 1) K := by
  classical
  have hfactor : q2ZeroWeight K m = ∑ c : Fin (K + 1), q2CarryWeights K m c *
      ∑ s : Fin (K + 1),
        if (s.val + c.val) % 2 = 0 then q2IntegerWeight K s else 0 := by
    unfold q2ZeroWeight
    simp_rw [Finset.mul_sum, mul_ite, mul_zero]
  rw [hfactor]
  simp_rw [q2CarryWeights_eq_vector_sum]
  rw [weighted_fiber_sum]
  unfold finitePoissonIntegerZeroWeight
  rw [sum_fin_succ_vectors]
  simp_rw [Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s hs
  apply Finset.sum_congr rfl
  intro a ha
  simp only [finiteBinaryPrefix_zero_iff]
  simp [q2CarryState, q2VectorWeight, q2IntegerWeight, carryNat,
    boundedColumnVector, Fin.prod_univ_succ, mul_comm] <;> rfl

end LambertDigits.Certificates
