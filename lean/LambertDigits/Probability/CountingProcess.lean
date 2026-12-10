import LambertDigits.Probability.Count
import LambertDigits.Probability.Prefixes

/-! # Conditional hits, compensators and predictable stops

Conditional rates are formed from the actual prefix law under `P_s`.
On zero-mass prefixes the fixed reference row is used. `` is the
sum of squares of exactly these conditional rates.
-/

noncomputable section
open scoped BigOperators Classical
open Finset

namespace LambertDigits.Probability
namespace ReadField
variable {S : Type*} [Fintype S] {J k : ℕ} (F : ReadField S J k)

/-- The actual site row before step i, including initial information s. -/
def w (s : S) (i : Fin k) (x : path J k) (z : targetList J) : ℝ :=
  conditionalRow (F.P s) (F.q s) i x z

/-- The conditional hit probability, not an unconditional marginal. -/
def p (s : S) (i : Fin k) (x : path J k) (a : Fin J) : ℝ :=
  ∑ z, if a ∈ z then F.w s i x z else 0

/-- The compensator of a cell. -/
def Lambda (s : S) (x : path J k) (a : Fin J) : ℝ :=
  ∑ i, F.p s i x a

/-- The compensated hit count. -/
def M (s : S) (x : path J k) (a : Fin J) : ℝ :=
  N x a - F.Lambda s x a

/-- The conditional square sum at a fixed initial value. -/
def s2At (s : S) : ℝ :=
  ∑ a, expectation (F.P s) (fun x => ∑ i, (F.p s i x a) ^ 2)

/-- The separate second small quantity from the paper. -/
def S2 : ℝ := ∑ s, F.π s * F.s2At s

/-- The entropy of the current site row against the fixed reference. -/
def rowsKL (s : S) (i : Fin k) (x : path J k) : ℝ :=
  kl (F.w s i x) (F.q s i)

/-- The sum of rates through the current site; it is already measurable
before that site is revealed. -/
def cumulativeRate (s : S) (x : path J k) (a : Fin J) (i : Fin k) : ℝ :=
  ∑ j ∈ univ.filter (fun j : Fin k => j ≤ i), F.p s j x a

/-- For nonnegative rates, exactly the steps strictly before the first crossing. -/
def beforeStop (A : ℝ) (s : S) (x : path J k) (a : Fin J) (i : Fin k) : Prop :=
  F.cumulativeRate s x a i ≤ A

/-- The random set of stopped cells; it is always summed inside the expectation. -/
def stopCells (A : ℝ) (s : S) (x : path J k) : Finset (Fin J) := by
  classical
  exact univ.filter fun a => A < F.Lambda s x a

def lambdaBefore (A : ℝ) (s : S) (x : path J k) (a : Fin J) : ℝ := by
  classical
  exact ∑ i, if F.beforeStop A s x a i then F.p s i x a else 0

def lambdaTo (A : ℝ) (s : S) (x : path J k) (a : Fin J) : ℝ := by
  classical
  exact ∑ i, if F.beforeStop A s x a i then 0 else F.p s i x a

def nBefore (A : ℝ) (s : S) (x : path J k) (a : Fin J) : ℝ := by
  classical
  exact ∑ i, if F.beforeStop A s x a i then hits x i a else 0

def nTo (A : ℝ) (s : S) (x : path J k) (a : Fin J) : ℝ := by
  classical
  exact ∑ i, if F.beforeStop A s x a i then 0 else hits x i a

def mBefore (A : ℝ) (s : S) (x : path J k) (a : Fin J) : ℝ :=
  F.nBefore A s x a - F.lambdaBefore A s x a

def mTo (A : ℝ) (s : S) (x : path J k) (a : Fin J) : ℝ :=
  F.nTo A s x a - F.lambdaTo A s x a

/-- The left side of F3 with the random cell set inside the expectation. -/
def stopError (A L : ℝ) (lam : S → Fin J → ℝ) : ℝ :=
  ∑ s, F.π s * expectation (F.P s) (fun x =>
    (∑ a ∈ (univ \ F.stopCells A s x), (F.Lambda s x a - lam s a) ^ 2) +
      (A - 1 - L) ^ 2 * ((F.stopCells A s x).card : ℝ))

/-- The normalized capped compensator error, independently of any window choice. -/
def compensatorError (lam : S → Fin J → ℝ) : ℝ :=
  (∑ s, F.π s * ∑ a,
    expectation (F.P s) (fun x => min 1 |F.Lambda s x a - lam s a|)) / J

end ReadField
end LambertDigits.Probability
