import LambertDigits.Arithmetic.Model.Foundations
import LambertDigits.Arithmetic.Model.KernelData
import LambertDigits.Arithmetic.Model.ModelData
import LambertDigits.Arithmetic.Model.Undilation
import LambertDigits.Arithmetic.Model.ModelField
import LambertDigits.Arithmetic.Model.PositionsTransfer
import LambertDigits.Arithmetic.Model.MinusFoundations
import LambertDigits.Arithmetic.Model.ModelImportData

/-!
# Central list of named mathematical assumptions

No declaration in this file is an axiom. These propositions must be
passed as visible parameters or supplied by theorems established later.
A successful axiom audit does not discharge such parameters.
-/

noncomputable section
open scoped BigOperators Classical

namespace LambertDigits.Arithmetic.Model

/-- Theorem, `eq:omega-dyadic-void`; the statement is derived by
`empty_dyadic_of_contracts` from the five explicitly named inputs.
-/
def emptyDyadic : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ Y0 : ℝ, 1 ≤ Y0 ∧
    ∀ Y : ℝ, Y0 ≤ Y → (Real.exp (-1) - ε) * Y ≤ (Vdyadic Y : ℝ)

/-- Proposition, the last arithmetic intermediate step before
Lemma: dilations are already restricted to ((1-η)D,D].
The statement follows from the array reduction `local_mean_empty_of_contracts`.
-/
def localMeanEmpty : Prop :=
  ∀ η : ℝ, 0 < η → η < 1 / 4 →
    ∀ ε : ℝ, 0 < ε → ∃ Y0 : ℝ, 1 ≤ Y0 ∧
      ∀ Y : ℝ, Y0 ≤ Y → Real.exp (-1) - ε ≤
        nearMean emptyIndicator (PaperParameter.D Y) η Y

/-- Restoration of the actual sample, deleted incidences and external sources,
followed by atom and position transfer. This statement contains no e⁻¹ bound
and applies to every actual model coupling. It is discharged by
`void_transfer_of_recovery` and the established restoration costs;
no endpoint input remains.
-/
def arithmeticVoidTransfer : Prop :=
  ∀ η : ℝ, 0 < η → η < 1 / 4 →
    ∀ ε : ℝ, 0 < ε → ∃ Y0 : ℝ, 1 ≤ Y0 ∧
      ∀ Y : ℝ, Y0 ≤ Y →
        ∀ K : ∀ s : Fin (PaperParameter.Q Y), PaperParameter.ModelCoupling Y s,
          (PaperArray.kernelField Y η (PaperArray.goodClass Y) K).empty ≤
            nearMean emptyIndicator (PaperParameter.D Y) η Y + ε

/-- The five actual restoration and external-source error costs are combined
before the position comparison. No e⁻¹ bound is part of the statement.
`restoration_cost` establishes it without additional mathematical assumptions.
-/
def restorationCost : Prop :=
  ∀ η : ℝ, 0 < η → η < 1 / 4 →
    ∀ ε : ℝ, 0 < ε → ∃ Y0 : ℝ, 1 ≤ Y0 ∧
      ∀ Y : ℝ, Y0 ≤ Y →
        ∀ K : ∀ s : Fin (PaperParameter.Q Y), PaperParameter.ModelCoupling Y s,
          (PaperArray.kernelField Y η (PaperArray.goodClass Y) K).empty ≤
            PaperArray.arithCellMean emptyIndicator Y η + ε

/-- Theorem, derived from (a) by `empty_global_of_empty_dyadic`.
-/
def emptyGlobal : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ x0 : ℝ, 1 ≤ x0 ∧
    ∀ x : ℝ, x0 ≤ x → (Real.exp (-1) - ε) * x ≤ (V x : ℝ)

/-- EPS III, Theorem: a linear number of unordered source pairs. Literature input.
-/
def EPSLinear : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ x0 : ℝ, 1 ≤ x0 ∧
    ∀ x : ℝ, x0 ≤ x → (F x : ℝ) ≤ C * x

/-- Theorem, derived by `multiple_linear_of_empty_dyadic_eps` from
(a) and the visibly retained literature contract `EPSLinear`.
-/
def multipleLinear : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ x0 : ℝ, 1 ≤ x0 ∧
    ∀ x : ℝ, x0 ≤ x → c * x ≤ (Mtwo x : ℝ)

/-- Proposition, the unmarked minus map. The statement is derived
by `empty_minus_dyadic_of_contracts` from the five standard contracts.
-/
def emptyMinusDyadic : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ Y0 : ℝ, 1 ≤ Y0 ∧
    ∀ Y : ℝ, Y0 ≤ Y → (Real.exp (-1) - ε) * Y ≤ (VdyadicMinus Y : ℝ)

/-- Proposition, the arithmetic minus average already restricted.
The quantifier order is fixed η, then the real scale threshold.
-/
def localMeanMinusEmpty : Prop :=
  ∀ η : ℝ, 0 < η → η < 1 / 4 →
    ∀ ε : ℝ, 0 < ε → ∃ Y0 : ℝ, 1 ≤ Y0 ∧
      ∀ Y : ℝ, Y0 ≤ Y → Real.exp (-1) - ε ≤
        nearMean emptyMinusIndicator (PaperParameter.D Y) η Y

/-- Proposition, the global minus void statement.
The deduction from the dyadic form is elementary.
-/
def emptyMinusGlobal : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ x0 : ℝ, 1 ≤ x0 ∧
    ∀ x : ℝ, x0 ≤ x → (Real.exp (-1) - ε) * x ≤ (Vminus x : ℝ)

/-- An optional analogous upper pair bound for n−ω(n).
-/
def EPSMinusLinear : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ x0 : ℝ, 1 ≤ x0 ∧
    ∀ x : ℝ, x0 ≤ x → (Fminus x : ℝ) ≤ C * x

/-- The analogous optional minus multiplicity statement; the linear upper
pair bound used must remain visible as EPSMinusLinear in the theorem statement. -/
def multipleMinusLinear : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ x0 : ℝ, 1 ≤ x0 ∧
    ∀ x : ℝ, x0 ≤ x → c * x ≤ (MtwoMinus x : ℝ)

/-- Interface S-V for the void probability.
-/
def kernelContractEmpty : Prop :=
  ∀ {S : Type} [Fintype S] {J k : ℕ} (F : ReadField S J k)
    (I c mStar : ℕ) (m : S → Fin k → ℕ),
    Geometry F I c mStar m → 0 < J →
    ∀ eta : ℝ, 0 < eta → eta ≤ Real.exp (-6) →
    (∀ s i a, F.referenceHitMass s i a ≤ eta) →
    ∀ B : ℝ, 4 < B → 1 / 2 ≤ F.alphaVoid I c mStar eta B →
      Real.exp (-(F.kappaVoid I c mStar eta B +
        binaryEntropy (F.alphaVoid I c mStar eta B)) /
          F.alphaVoid I c mStar eta B) ≤ F.empty

/-- Interface S-K for the collision probability.
-/
def kernelContractCollision : Prop :=
  ∀ {S : Type} [Fintype S] {J k : ℕ} (F : ReadField S J k)
    (I c mStar : ℕ) (m : S → Fin k → ℕ),
    Geometry F I c mStar m → 0 < J →
    ∀ eta : ℝ, 0 < eta → eta ≤ Real.exp (-6) →
    (∀ s i a, F.referenceHitMass s i a ≤ eta) →
    ∀ (L : ℝ) (lam : S → Fin J → ℝ),
    (∀ s a, 0 ≤ lam s a ∧ lam s a ≤ L) →
    ∀ A : ℝ, L + 1 < A →
      2 * F.fTarget lam - F.qTarget lam - F.s2Star I mStar eta -
        2 * (c * F.Kbar + 2 * Real.sqrt (c * A * I * F.Kbar)) ≤ F.Ptwo

/-- S-B, Lemma B.1 `lem:inc-budget`. The countable version is needed.
Finiteness of remainder entropies is explicit.
-/
def kernelContractBudget : Prop :=
  ∀ (k : ℕ) (d : BudgetData k),
    Summable (klSummand d.X.mass (productMass d.q)) ∧
    discreteKL d.X.mass (productMass d.q) ≤ 2 * ∑ i, discreteEntropy (d.W i)

/-- S-P, Lemma B.1 `lem:inc-finite-reduction`.
Countable natural alphabets are the specialization needed here.
-/
def kernelContractProjection : Prop :=
  ∀ {S : Type} [Fintype S] {J k : ℕ} (F : ReadField S J k)
    (P : S → DiscreteDistribution (Fin k → ℕ))
    (q : S → Fin k → DiscreteDistribution ℕ)
    (A : S → Fin k → ℕ → Finset (Fin J)),
    isListProjection F P q A →
    (∀ s, Summable (klSummand (P s).mass (productMass (q s)))) →
    (∀ s x, (P s).mass x ≠ 0 → ∀ i, (q s i).mass (x i) ≠ 0) →
    (∀ s, F.KL s ≤ discreteKL (P s).mass (productMass (q s))) ∧
    (∀ s i a, F.referenceHitMass s i a =
      ∑' y, if a ∈ A s i y then (q s i).mass y else 0)

/-- Lemma F.6 `lem:model`, specialized to (3.33) and the full candidate
set.
-/
def modelLemma26 : Prop :=
  ∃ Y0 : ℝ, 1 ≤ Y0 ∧ ∀ Y : ℝ, Y0 ≤ Y →
    ∀ s : Fin (PaperParameter.Q Y), Nonempty (PaperParameter.ModelCoupling Y s)

/-- An alternative general input form of Lemma, with one color and
restricted to nonnegative shifts. Both thresholds are uniform in the
modulus, shifts, prime subset and initial class. This form is not an
additional hypothesis of the existing endpoints: the adapter derives
`modelLemma26` from it. The actual sieve theorem remains separate.
-/
def modelLemma26Uniform : Prop :=
  ∃ N0 xi0 : ℝ, 2 ≤ N0 ∧ 2 ≤ xi0 ∧
    ∀ N xi : ℝ, N0 ≤ N → xi0 ≤ xi → xi ≤ 2 * Real.log (Real.log N) →
      ∀ Q : ℕ, 0 < Q → (Q : ℝ) ≤ N ^ (1 / 8 : ℝ) →
        ∀ T P : Finset ℕ, (T.card : ℝ) ≤ xi ^ 3 →
          (∀ t ∈ T, ∀ u ∈ T, |(t : ℝ) - u| < xi ^ 12) →
          (∀ p ∈ P, p.Prime ∧ xi ^ 12 < (p : ℝ) ∧
            (p : ℝ) ≤ N ^ ((xi ^ 4)⁻¹) ∧ p.Coprime Q) →
          ∀ s : Fin Q, Nonempty (ModelImport.CountCoupling N xi Q T P s)

/-- Lemma A.5 `lem:erdos`. Its statement is established without an
additional mathematical assumption by `divisor_density_lemma_a5` in the
divisor density conclusion module. The lcm of 1 through D is the
chosen common period. -/
def divisorDensityLemmaA5 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ D : ℕ, 3 ≤ D →
    divisorDensity D ≤ C * (Real.log D) ^ (-1 / 16 : ℝ)

/-- (3.32), `eq:arith-prime-moment`, uniform in the prime subset.
The statement is established by `moment332` without additional
mathematical assumptions. -/
def Moment332 : Prop :=
  ∀ z : ℝ, 1 < z → z < 2 → ∃ C : ℝ, 0 < C ∧
    ∀ (A : Set ℕ) (v : ℝ), 2 ≤ v →
      (∑ n ∈ Finset.Icc 1 ⌊v⌋₊, z ^ OmegaIn A n) ≤
        C * v * Real.exp ((z - 1) *
          ∑ p ∈ (⌊v⌋₊).primesLE.filter (fun p => p ∈ A), (p : ℝ)⁻¹)

end LambertDigits.Arithmetic.Model
