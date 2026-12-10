import LambertDigits.Probability.Foundations

/-! # Finite site data

For every `s`, the cells are exactly `Fin J`.
A site value is already its target list. The geometry quantifies over
all admissible hypothetical lists of two distinct steps.
-/

noncomputable section
open scoped BigOperators Classical
open Finset

namespace LambertDigits.Probability

abbrev targetList (J : ℕ) := Finset (Fin J)
abbrev path (J k : ℕ) := Fin k → targetList J

/-- The required data structure, with fixed `J` across all initial values. -/
structure ReadField (S : Type*) [Fintype S] (J k : ℕ) where
  π : S → ℝ
  admissible : S → Fin k → Finset (targetList J)
  P : S → path J k → ℝ
  q : S → Fin k → targetList J → ℝ
  π_nonneg : ∀ s, 0 ≤ π s
  π_sum : ∑ s, π s = 1
  P_nonneg : ∀ s x, 0 ≤ P s x
  P_sum : ∀ s, ∑ x, P s x = 1
  pAdmissible : ∀ s x, P s x ≠ 0 → ∀ i, x i ∈ admissible s i
  q_nonneg : ∀ s i z, 0 ≤ q s i z
  q_sum : ∀ s i, ∑ z ∈ admissible s i, q s i z = 1
  qAdmissible : ∀ s i z, z ∉ admissible s i → q s i z = 0
  P_ll_q : ∀ s x, P s x ≠ 0 → ∀ i, q s i (x i) ≠ 0

/-- List sizes and hypothetical co-degree according to equation `eq:inc-geometry`. -/
structure Geometry {S : Type*} [Fintype S] {J k : ℕ}
    (F : ReadField S J k) (I c mStar : ℕ) (m : S → Fin k → ℕ) : Prop where
  list : ∀ s i z, z ∈ F.admissible s i → z.card ≤ m s i
  sum : ∀ s, ∑ i, m s i ≤ I
  single : ∀ s i, m s i ≤ mStar
  codegree : ∀ s i j, i ≠ j → ∀ z ∈ F.admissible s i,
    ∀ z' ∈ F.admissible s j, (z ∩ z').card ≤ c
  c_pos : 1 ≤ c

/-- The real hit indicator. -/
def hits {J k : ℕ} (x : path J k) (i : Fin k) (a : Fin J) : ℝ :=
  if a ∈ x i then 1 else 0

/-- The number of hits, initially as a finite natural count. -/
def hitCount {J k : ℕ} (x : path J k) (a : Fin J) : ℕ :=
  (univ.filter fun i => a ∈ x i).card

/-- The count in real formulas; subtractions are real subtractions. -/
def N {J k : ℕ} (x : path J k) (a : Fin J) : ℝ :=
  ∑ i, hits x i a

/-- Ordered pairs of distinct steps. -/
def pairCount {J k : ℕ} (x : path J k) (a : Fin J) : ℝ :=
  ∑ i, ∑ j, if i ≠ j then hits x i a * hits x j a else 0

namespace ReadField
variable {S : Type*} [Fintype S] {J k : ℕ} (F : ReadField S J k)

/-- The actual conditional path law at a fixed initial value. -/
def law (s : S) : Law (path J k) :=
  ⟨F.P s, F.P_nonneg s, F.P_sum s⟩

/-- The initial law. -/
def initial : Law S := ⟨F.π, F.π_nonneg, F.π_sum⟩

theorem q_assembly (s : S) (i : Fin k) : ∑ z, F.q s i z = 1 := by
  classical
  calc
    ∑ z, F.q s i z = ∑ z ∈ F.admissible s i, F.q s i z := by
      symm
      exact Finset.sum_subset (Finset.subset_univ _) (fun z _ hz => F.qAdmissible s i z hz)
    _ = 1 := F.q_sum s i

/-- A one-site reference as a normalized finite law. -/
def referenceRow (s : S) (i : Fin k) : Law (targetList J) :=
  ⟨F.q s i, F.q_nonneg s i, F.q_assembly s i⟩

/-- The product reference; the entropy budget uses KL of the actual path law against it. -/
def reference (s : S) (x : path J k) : ℝ := ∏ i, F.q s i (x i)

/-- The original entropy budget at a fixed initial value. -/
def K (s : S) : ℝ := kl (F.P s) (F.reference s)

/-- The averaged original entropy budget, never a budget under Q. -/
def Kbar : ℝ := ∑ s, F.π s * F.K s

/-- The reference probability that site i hits cell a. -/
def referenceHits (s : S) (i : Fin k) (a : Fin J) : ℝ :=
  ∑ z ∈ F.admissible s i, if a ∈ z then F.q s i z else 0

/-- The actual mean hit count per cell. -/
def b : ℝ := (∑ s, F.π s * ∑ a, expectation (F.P s) (fun x => N x a)) / J

/-- The actual mean void fraction, including cells padded as empty. -/
def empty : ℝ :=
  (∑ s, F.π s * ∑ a, expectation (F.P s) (fun x => if N x a = 0 then 1 else 0)) / J

/-- The averaged ordered factorial pair count. -/
def P2 : ℝ :=
  ∑ s, F.π s * ∑ a, expectation (F.P s) (fun x => N x a * (N x a - 1))

/-- The target-weighted first moment. Targets depend only on s and a. -/
def Flambda (lam : S → Fin J → ℝ) : ℝ :=
  ∑ s, F.π s * ∑ a, lam s a * expectation (F.P s) (fun x => N x a)

/-- The square sum of the targets chosen in advance. -/
def Qlambda (lam : S → Fin J → ℝ) : ℝ :=
  ∑ s, F.π s * ∑ a, (lam s a) ^ 2

/-- The antipinning bound, not a definition of the actual conditional square sum. -/
def s2Star (I mStar : ℕ) (η : ℝ) : ℝ :=
  I * Real.sqrt η + 3 * mStar * F.Kbar / Real.log (1 / η)

/-- F2: the optimized DV bound. -/
def DV (I c : ℕ) (A : ℝ) : ℝ :=
  c * F.Kbar + 2 * Real.sqrt ((c : ℝ) * A * I * F.Kbar)

/-- F5: the rate-response error per cell. -/
def deltaV (I c : ℕ) (Bv : ℝ) : ℝ :=
  (2 * Bv * c * F.Kbar + 4 * Bv * Real.sqrt ((c : ℝ) * I * F.Kbar)) / J

/-- F5: entropy costs from a given bound on S₂. -/
def kappaV (I c : ℕ) (Bv S2Bound : ℝ) : ℝ :=
  F.b + F.deltaV I c Bv + 4 * Bv * S2Bound / J

/-- F5: the remaining mass of the void event under the measure change. -/
def alphaV (I c : ℕ) (Bv S2Bound : ℝ) : ℝ :=
  1 - F.kappaV I c Bv S2Bound / Real.log Bv - 8 * Bv * S2Bound / J

/-- The remainder of the stopped cell inequality with a specified S₂ bound. -/
def restA (I c : ℕ) (A S2Bound : ℝ) (lam : S → Fin J → ℝ) : ℝ :=
  F.P2 - 2 * F.Flambda lam + F.Qlambda lam + S2Bound + 2 * F.DV I c A

/-- Small reference hit masses; no bound on the mass of the empty list. -/
def smallReference (η : ℝ) : Prop :=
  ∀ s i a, F.referenceHits s i a ≤ η

end ReadField

/-- Ordered windows fixed in advance, exactly as in S-W. -/
structure WindowScheme {S : Type*} [Fintype S] {J k : ℕ}
    (F : ReadField S J k) (r : ℕ) (κ bw : ℝ) where
  window : S → Finset (Fin r → Fin J)
  distinct : ∀ s W, W ∈ window s → Function.Injective W
  density : ∀ s, κ * J ≤ ((window s).card : ℝ)
  overlap : ∀ s a, (((window s).filter fun W => ∃ j, W j = a).card : ℝ) ≤ bw
  singleHits : ∀ s i z, z ∈ F.admissible s i → ∀ W ∈ window s,
    (univ.filter fun j => W j ∈ z).card ≤ 1

end LambertDigits.Probability
