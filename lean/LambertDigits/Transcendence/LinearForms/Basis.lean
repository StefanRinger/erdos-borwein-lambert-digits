import LambertDigits.Transcendence.LinearForms.DyadicClosure
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Order.Floor.Semiring

/-! # Exact data of the two-dimensional CW route

The open standard steps appear separately in `Assumptions.lean`. Only algebraic data, Feldman jets, and finite support conditions are
defined here.
-/

noncomputable section

open scoped BigOperators

namespace LambertDigits.Transcendence.LinearForms

/-- A fixed positive algebraic-integer pair with quadratic Kummer
independence over a fixed real number field. The structure does not
assert existence of such a pair. -/
structure BakerPair where
  K : Subfield ℝ
  numberField : NumberField K
  u : K
  v : K
  u_integral : IsIntegral ℤ (u : ℝ)
  v_integral : IsIntegral ℤ (v : ℝ)
  u_gt_one : 1 < (u : ℝ)
  v_gt_one : 1 < (v : ℝ)
  degree : ℕ
  degree_pos : 0 < degree
  degree_eq : Module.finrank ℚ K = degree
  root_independent : LinearIndependent K (fun e : Fin 2 × Fin 2 =>
    Real.sqrt (u : ℝ) ^ (e.1 : ℕ) * Real.sqrt (v : ℝ) ^ (e.2 : ℕ))

attribute [instance] BakerPair.numberField

/-- Only finite integer parameters, with no Baker input. -/
structure CWParameters where
  R : ℕ
  M : ℕ
  L : ℕ
  S : ℕ
  T : ℕ
  last : ℕ

/-- The specified parameter choice. Only R and S grow with log B. -/
def cwParameters (d ν : ℕ) (B : ℝ) : CWParameters where
  R := ⌈(ν : ℝ) * (1 + Real.log B)⌉₊
  M := 12 * d * ν ^ 5
  L := ν ^ 4
  S := ⌈(ν : ℝ) ^ 2 * (1 + Real.log B)⌉₊
  T := ν ^ 6
  last := Nat.log 2 (ν ^ 6 - 1)

def cwScale (ν n : ℕ) (B : ℝ) : ℝ := (ν : ℝ) ^ n * (1 + Real.log B)

/-- Exactly the finite parameter conditions used in the conclusion. -/
structure CWParameterFacts (P : CWParameters) : Prop where
  R_pos : 0 < P.R
  M_pos : 0 < P.M
  S_pos : 0 < P.S
  T_pos : 0 < P.T
  last_lt : 2 ^ P.last < P.T
  support_ends : P.L < 2 ^ P.last
  roots_exceed_degree : P.R * P.M < (2 ^ P.last * P.S) / 2

abbrev CWCoefficients (P : CWParameters) :=
  (Fin P.R × Fin P.M) → Fin (P.L + 1) → Fin (P.L + 1) → ℤ

def cwNonzero (P : CWParameters) (c : CWCoefficients P) : Prop :=
  ∃ t i j, c t i j ≠ 0

def cwSupport (P : CWParameters) (J : ℕ) (c : CWCoefficients P) : Prop :=
  ∀ (t : Fin P.R × Fin P.M) (i j : Fin (P.L + 1)),
    P.L < (i : ℕ) * 2 ^ J ∨ P.L < (j : ℕ) * 2 ^ J → c t i j = 0

def cwCoefficientBound (P : CWParameters) (c : CWCoefficients P) (K : ℝ) : Prop :=
  ∀ t i j, |(c t i j : ℝ)| ≤ K

def cwLinearForm (b : BakerPair) (p : ℤ) (q : ℕ) : ℝ :=
  (q : ℝ) * Real.log (b.v : ℝ) - (p : ℝ) * Real.log (b.u : ℝ)

/-- The actual real algebraic jet; on the half-lattice it lies
in the fixed field K(√u,√v). The coefficients remain rational integers. -/
def cwJet (b : BakerPair) (P : CWParameters) (p : ℤ) (q J r k : ℕ)
    (c : CWCoefficients P) (z : ℝ) : ℝ :=
  ((2 : ℝ) ^ (J * r))⁻¹ *
    ∑ t, ∑ i, ∑ j, (c t i j : ℝ) *
      ((((Polynomial.derivative^[r])
          (dyadicFeldmanBasis (F := ℝ) P.R P.M t)).eval (z / (2 : ℝ) ^ J)) *
        (((i : ℕ) : ℝ) + ((j : ℕ) : ℝ) * ((p : ℝ) / (q : ℝ))) ^ k *
        Real.exp ((((i : ℕ) : ℝ) * Real.log (b.u : ℝ) +
          ((j : ℕ) : ℝ) * Real.log (b.v : ℝ)) * z))

def cwIntegerJets (b : BakerPair) (P : CWParameters) (p : ℤ) (q J : ℕ)
    (c : CWCoefficients P) : Prop :=
  ∀ r k s : ℕ, (r + k) * 2 ^ J < P.T → s < 2 ^ J * P.S → Odd s →
    cwJet b P p q J r k c (s : ℝ) = 0

def cwHalfIntegerJets (b : BakerPair) (P : CWParameters) (p : ℤ) (q J : ℕ)
    (c : CWCoefficients P) : Prop :=
  ∀ r k s : ℕ, (r + k) * 2 ^ (J + 1) < P.T →
    s < 2 ^ (J + 1) * P.S → Odd s →
    cwJet b P p q J r k c ((s : ℝ) / 2) = 0

end LambertDigits.Transcendence.LinearForms
