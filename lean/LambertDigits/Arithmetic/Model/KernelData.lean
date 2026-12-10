import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Data for the arithmetic model

The field names and parameters in `LambertDigits.Arithmetic.Model` match the probability interface.
-/

noncomputable section
open scoped BigOperators
open Finset

namespace LambertDigits.Arithmetic.Model

structure ReadField (S : Type) [Fintype S] (J k : ℕ) where
  π : S → ℝ
  admissible : S → Fin k → Finset (Finset (Fin J))
  P : S → (Fin k → Finset (Fin J)) → ℝ
  q : S → Fin k → Finset (Fin J) → ℝ
  π_nonneg : ∀ s, 0 ≤ π s
  π_sum : ∑ s, π s = 1
  P_nonneg : ∀ s x, 0 ≤ P s x
  P_sum : ∀ s, ∑ x, P s x = 1
  pAdmissible : ∀ s x, P s x ≠ 0 → ∀ i, x i ∈ admissible s i
  q_nonneg : ∀ s i z, 0 ≤ q s i z
  q_sum : ∀ s i, ∑ z ∈ admissible s i, q s i z = 1
  qAdmissible : ∀ s i z, z ∉ admissible s i → q s i z = 0
  P_ll_q : ∀ s x, P s x ≠ 0 → ∀ i, q s i (x i) ≠ 0

structure Geometry {S : Type} [Fintype S] {J k : ℕ} (F : ReadField S J k)
    (I c mStar : ℕ) (m : S → Fin k → ℕ) : Prop where
  list : ∀ s i z, z ∈ F.admissible s i → z.card ≤ m s i
  sum : ∀ s, ∑ i, m s i ≤ I
  single : ∀ s i, m s i ≤ mStar
  codegree : ∀ s i j, i ≠ j → ∀ z ∈ F.admissible s i,
    ∀ z' ∈ F.admissible s j, (z ∩ z').card ≤ c
  c_pos : 1 ≤ c

namespace ReadField

variable {S : Type} [Fintype S] {J k : ℕ}

def hits (x : Fin k → Finset (Fin J)) (a : Fin J) : ℕ :=
  (univ.filter fun i => a ∈ x i).card

def expectation (F : ReadField S J k) (s : S) (f : (Fin k → Finset (Fin J)) → ℝ) : ℝ :=
  ∑ x, F.P s x * f x

def b (F : ReadField S J k) : ℝ :=
  (∑ s, F.π s * ∑ a, F.expectation s (fun x => hits x a)) / J

def empty (F : ReadField S J k) : ℝ :=
  (∑ s, F.π s * ∑ a, F.expectation s (fun x => if hits x a = 0 then 1 else 0)) / J

def productReference (F : ReadField S J k) (s : S) (x : Fin k → Finset (Fin J)) : ℝ :=
  ∏ i, F.q s i (x i)

def KL (F : ReadField S J k) (s : S) : ℝ :=
  ∑ x, if F.P s x = 0 then 0 else F.P s x * Real.log (F.P s x / F.productReference s x)

def Kbar (F : ReadField S J k) : ℝ := ∑ s, F.π s * F.KL s

def referenceHitMass (F : ReadField S J k) (s : S) (i : Fin k) (a : Fin J) : ℝ :=
  ∑ z ∈ F.admissible s i, if a ∈ z then F.q s i z else 0

def Ptwo (F : ReadField S J k) : ℝ :=
  ∑ s, F.π s * ∑ a, F.expectation s
    (fun x => (hits x a : ℝ) * ((hits x a : ℝ) - 1))

def fTarget (F : ReadField S J k) (lam : S → Fin J → ℝ) : ℝ :=
  ∑ s, F.π s * ∑ a, lam s a * F.expectation s (fun x => hits x a)

def qTarget (F : ReadField S J k) (lam : S → Fin J → ℝ) : ℝ :=
  ∑ s, F.π s * ∑ a, (lam s a) ^ 2

def s2Star (F : ReadField S J k) (I mStar : ℕ) (eta : ℝ) : ℝ :=
  I * Real.sqrt eta + 3 * mStar * F.Kbar / Real.log (1 / eta)

def deltaVoid (F : ReadField S J k) (I c : ℕ) (B : ℝ) : ℝ :=
  (2 * B * c * F.Kbar + 4 * B * Real.sqrt (c * I * F.Kbar)) / J

def kappaVoid (F : ReadField S J k) (I c mStar : ℕ) (eta B : ℝ) : ℝ :=
  F.b + F.deltaVoid I c B + 4 * B * F.s2Star I mStar eta / J

def alphaVoid (F : ReadField S J k) (I c mStar : ℕ) (eta B : ℝ) : ℝ :=
  1 - F.kappaVoid I c mStar eta B / Real.log B -
    8 * B * F.s2Star I mStar eta / J

end ReadField

def binaryEntropy (a : ℝ) : ℝ :=
  -a * Real.log a - (1 - a) * Real.log (1 - a)

end LambertDigits.Arithmetic.Model
