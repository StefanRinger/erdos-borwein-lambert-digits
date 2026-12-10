import LambertDigits.Arithmetic.Model.KernelData
import LambertDigits.Probability.Count

/-! # Unchanged structure transport from the arithmetic field to the established core

The two libraries have equivalent data structures in separate
namespaces. This adapter copies each field literally. It changes
neither initial weights, admissible lists, the path law nor product
references. The real counts of LambertDigits.Probability are identified with the natural
counts of LambertDigits.Arithmetic.Model. The different notations for the zero summand in
the KL budget are algebraically equal.
-/

noncomputable section
open scoped BigOperators Classical
open Finset

namespace LambertDigits.Poisson.Hits

/-- An exact copy of the arithmetic data in the type of the established core. -/
def arithToKernel {S : Type} [Fintype S] {J k : ℕ}
    (F : LambertDigits.Arithmetic.Model.ReadField S J k) : LambertDigits.Probability.ReadField S J k where
  π := F.π
  admissible := F.admissible
  P := F.P
  q := F.q
  π_nonneg := F.π_nonneg
  π_sum := F.π_sum
  P_nonneg := F.P_nonneg
  P_sum := F.P_sum
  pAdmissible := F.pAdmissible
  q_nonneg := F.q_nonneg
  q_sum := F.q_sum
  qAdmissible := F.qAdmissible
  P_ll_q := F.P_ll_q

theorem arith_to_kernel_geometry {S : Type} [Fintype S] {J k I c mStar : ℕ}
    {F : LambertDigits.Arithmetic.Model.ReadField S J k} {m : S → Fin k → ℕ}
    (G : LambertDigits.Arithmetic.Model.Geometry F I c mStar m) :
    LambertDigits.Probability.Geometry (arithToKernel F) I c mStar m where
  list := G.list
  sum := G.sum
  single := G.single
  codegree := G.codegree
  c_pos := G.c_pos

theorem kernel_n_eq_arith_hits {J k : ℕ} (x : Fin k → Finset (Fin J)) (a : Fin J) :
    LambertDigits.Probability.N x a = (LambertDigits.Arithmetic.Model.ReadField.hits x a : ℝ) :=
  LambertDigits.Probability.N_eq_nat x a

@[simp] theorem arith_to_kernel_expectation {S : Type} [Fintype S] {J k : ℕ}
    (F : LambertDigits.Arithmetic.Model.ReadField S J k) (s : S)
    (f : (Fin k → Finset (Fin J)) → ℝ) :
    LambertDigits.Probability.expectation ((arithToKernel F).P s) f = F.expectation s f := rfl

@[simp] theorem arith_to_kernel_b {S : Type} [Fintype S] {J k : ℕ}
    (F : LambertDigits.Arithmetic.Model.ReadField S J k) : (arithToKernel F).b = F.b := by
  unfold LambertDigits.Probability.ReadField.b LambertDigits.Arithmetic.Model.ReadField.b
  simp only [kernel_n_eq_arith_hits, arith_to_kernel_expectation] <;> rfl

@[simp] theorem arith_to_kernel_empty {S : Type} [Fintype S] {J k : ℕ}
    (F : LambertDigits.Arithmetic.Model.ReadField S J k) : (arithToKernel F).empty = F.empty := by
  unfold LambertDigits.Probability.ReadField.empty LambertDigits.Arithmetic.Model.ReadField.empty
  simp only [kernel_n_eq_arith_hits, Nat.cast_eq_zero, arith_to_kernel_expectation] <;> rfl

@[simp] theorem arith_to_kernel_p2 {S : Type} [Fintype S] {J k : ℕ}
    (F : LambertDigits.Arithmetic.Model.ReadField S J k) : (arithToKernel F).P2 = F.Ptwo := by
  unfold LambertDigits.Probability.ReadField.P2 LambertDigits.Arithmetic.Model.ReadField.Ptwo
  simp only [kernel_n_eq_arith_hits, arith_to_kernel_expectation] <;> rfl

@[simp] theorem arith_to_kernel_flambda {S : Type} [Fintype S] {J k : ℕ}
    (F : LambertDigits.Arithmetic.Model.ReadField S J k) (lam : S → Fin J → ℝ) :
    (arithToKernel F).Flambda lam = F.fTarget lam := by
  unfold LambertDigits.Probability.ReadField.Flambda LambertDigits.Arithmetic.Model.ReadField.fTarget
  simp only [kernel_n_eq_arith_hits, arith_to_kernel_expectation] <;> rfl

@[simp] theorem arith_to_kernel_qlambda {S : Type} [Fintype S] {J k : ℕ}
    (F : LambertDigits.Arithmetic.Model.ReadField S J k) (lam : S → Fin J → ℝ) :
    (arithToKernel F).Qlambda lam = F.qTarget lam := rfl

@[simp] theorem arith_to_kernel_reference_hits {S : Type} [Fintype S] {J k : ℕ}
    (F : LambertDigits.Arithmetic.Model.ReadField S J k) (s : S) (i : Fin k) (a : Fin J) :
    (arithToKernel F).referenceHits s i a = F.referenceHitMass s i a := rfl

@[simp] theorem arith_to_kernel_k {S : Type} [Fintype S] {J k : ℕ}
    (F : LambertDigits.Arithmetic.Model.ReadField S J k) (s : S) : (arithToKernel F).K s = F.KL s := by
  unfold LambertDigits.Probability.ReadField.K LambertDigits.Probability.kl LambertDigits.Arithmetic.Model.ReadField.KL
  apply sum_congr rfl
  intro x _
  by_cases h : F.P s x = 0
  · simp [arithToKernel, h]
  · simp only [h, if_false] <;> rfl

@[simp] theorem arith_to_kernel_kbar {S : Type} [Fintype S] {J k : ℕ}
    (F : LambertDigits.Arithmetic.Model.ReadField S J k) : (arithToKernel F).Kbar = F.Kbar := by
  unfold LambertDigits.Probability.ReadField.Kbar LambertDigits.Arithmetic.Model.ReadField.Kbar
  simp only [arith_to_kernel_k] <;> rfl

@[simp] theorem arith_to_kernel_s2_star {S : Type} [Fintype S] {J k : ℕ}
    (F : LambertDigits.Arithmetic.Model.ReadField S J k) (I mStar : ℕ) (eta : ℝ) :
    (arithToKernel F).s2Star I mStar eta = F.s2Star I mStar eta := by
  simp only [LambertDigits.Probability.ReadField.s2Star, LambertDigits.Arithmetic.Model.ReadField.s2Star, arith_to_kernel_kbar]

#print axioms arith_to_kernel_geometry
#print axioms arith_to_kernel_b
#print axioms arith_to_kernel_p2
#print axioms arith_to_kernel_kbar
#print axioms arith_to_kernel_s2_star

end LambertDigits.Poisson.Hits
