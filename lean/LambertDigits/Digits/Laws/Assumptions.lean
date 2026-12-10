import LambertDigits.Digits.Laws.Arithmetic
import LambertDigits.Digits.Laws.NormalFourier
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! All named external assumptions of this library occur here as `Prop`.
The four hit-count laws are the two stated forms, each for its own map.
The mark assumption relates its parameters to actual natural densities.

Finiteness of every fiber is an established arithmetic theorem.
In particular, the definitions count all sources, not a selection.
-/

open Finset Filter MeasureTheory
open scoped Topology

namespace LambertDigits.Digits.Laws

noncomputable section

/-- Odd residue classes with their canonical representative in `[0,2^R)`. -/
abbrev OddResidue (R : ℕ) := {γ : Fin (2 ^ R) // Odd γ.val}

/-- All sources of the unmarked height `a`. -/
def sourcesMinus (a : ℕ) : Finset ℕ := (finite_fiber_hMinus a).toFinset

/-- All sources of the marked height `a`, retaining the marks. -/
def sourcesTau (a : ℕ) : Finset ℕ := (finite_fiber_hTau a).toFinset

@[simp] theorem mem_sourcesMinus {n a : ℕ} :
    n ∈ sourcesMinus a ↔ 1 ≤ n ∧ hMinus n = a := by
  simp [sourcesMinus]

@[simp] theorem mem_sourcesTau {n a : ℕ} :
    n ∈ sourcesTau a ↔ 1 ≤ n ∧ hTau n = a := by
  simp [sourcesTau]

/-- `N_j(m)`, with all preimages of height `m+j`. -/
def hitMinus (j m : ℕ) : ℕ := (sourcesMinus (m + j)).card

/-- `N_{j,γ}(m)` for the fixed mark modulus `2^R`. -/
def hitTau (R j : ℕ) (γ : OddResidue R) (m : ℕ) : ℕ :=
  ((sourcesTau (m + j)).filter (fun n => markU n % 2 ^ R = γ.val.val)).card

/-- Explicit finiteness of fibers, also after restriction to one mark. -/
theorem finite_marked_fiber (R j m : ℕ) (γ : OddResidue R) :
    Set.Finite {n : ℕ | 1 ≤ n ∧ hTau n = m + j ∧
      markU n % 2 ^ R = γ.val.val} := by
  apply (finite_fiber_hTau (m + j)).subset
  intro n hn
  exact ⟨hn.1, hn.2.1⟩

/-- The convention `exp(i θ)` used in the interface. -/
def expI (θ : ℝ) : ℂ := Complex.exp ((θ : ℂ) * Complex.I)

/-- The characteristic test of the first `R` unmarked columns. -/
def testMinus (R : ℕ) (θ : Fin R → ℝ) (m : ℕ) : ℂ :=
  expI (∑ j : Fin R, θ j * (hitMinus (j.val + 1) m : ℝ))

/-- The characteristic test of all columns and all odd marks. -/
def testTau (R : ℕ) (θ : Fin R → OddResidue R → ℝ) (m : ℕ) : ℂ :=
  expI (∑ j : Fin R, ∑ γ : OddResidue R,
    θ j γ * (hitTau R (j.val + 1) γ m : ℝ))

def poissonMinus (R : ℕ) (θ : Fin R → ℝ) : ℂ :=
  ∏ j : Fin R, Complex.exp (expI (θ j) - 1)

/-- The density family alone makes no assertion about existence. -/
abbrev MarkDensity := (R : ℕ) → OddResidue R → ℝ

def poissonTau (π : MarkDensity) (R : ℕ)
    (θ : Fin R → OddResidue R → ℝ) : ℂ :=
  ∏ j : Fin R, ∏ γ : OddResidue R,
    Complex.exp ((π R γ : ℂ) * (expI (θ j γ) - 1))

/-- The dyadic scale average, with real scale and exact endpoints. -/
def scaleMean (a : ℕ → ℂ) (Y : ℝ) : ℂ :=
  (∑ m ∈ Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊, a m) / (Y : ℂ)

/-- A measurable scale set whose exception is logarithmically negligible
at every real endpoint. Paper Lemma / interfaces the relevant section.
-/
def LogFullScaleSet (𝒴 : Set ℝ) : Prop :=
  MeasurableSet 𝒴 ∧ 𝒴 ⊆ Set.Ici 2 ∧
  Tendsto (fun X : ℝ =>
    (∫ Y in Set.Icc 2 X \ 𝒴, (1 / Y : ℝ)) / Real.log X)
    atTop (𝓝 0)

/-- Unmarked S-T, scale form. Paper Theorem 3.8 (`thm:binhit`).
-/
def hitLawMinusScales : Prop :=
  ∃ 𝒴 : Set ℝ, LogFullScaleSet 𝒴 ∧
    ∀ R : ℕ, 1 ≤ R → ∀ θ : Fin R → ℝ,
      Tendsto (scaleMean (testMinus R θ)) (atTop ⊓ 𝓟 𝒴)
        (𝓝 (poissonMinus R θ))

/-- Unmarked S-T, logarithmic form. Paper Theorem and Corollary.
-/
def hitLawMinusLog : Prop :=
  ∀ R : ℕ, 1 ≤ R → ∀ θ : Fin R → ℝ,
    Tendsto (logMeanReal (testMinus R θ)) atTop (𝓝 (poissonMinus R θ))

/-- Marked S-T, scale form. Paper Theorem 3.8 (`thm:binhit`).
-/
def hitLawTauScales (π : MarkDensity) : Prop :=
  ∃ 𝒴 : Set ℝ, LogFullScaleSet 𝒴 ∧
    ∀ R : ℕ, 1 ≤ R → ∀ θ : Fin R → OddResidue R → ℝ,
      Tendsto (scaleMean (testTau R θ)) (atTop ⊓ 𝓟 𝒴)
        (𝓝 (poissonTau π R θ))

/-- Marked S-T, logarithmic form. Paper Theorem and Corollary.
-/
def hitLawTauLog (π : MarkDensity) : Prop :=
  ∀ R : ℕ, 1 ≤ R → ∀ θ : Fin R → OddResidue R → ℝ,
    Tendsto (logMeanReal (testTau R θ)) atTop (𝓝 (poissonTau π R θ))

/-- The natural density of the actual source marks. Paper Lemma 3.2
(`lem:res-local-densities`); elementary existence and uniqueness are
established in the mark density existence module.
This does not assume natural hit frequencies or digit frequencies.
-/
def marksDensities (π : MarkDensity) : Prop :=
  ∀ R : ℕ, 1 ≤ R → ∀ γ : OddResidue R,
    Tendsto (fun N : ℕ =>
      (((Icc 1 N).filter (fun n => markU n % 2 ^ R = γ.val.val)).card : ℝ) / N)
      atTop (𝓝 (π R γ))

end
end LambertDigits.Digits.Laws
