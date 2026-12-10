import LambertDigits.Foundations.Canonical.Arithmetic_Model.Endpoints
import LambertDigits.Digits.Laws.MarksDensitiesExistence

/-! This file specifies the vanishing positive collision excess
averaged over the scales `D(Y)·Y/d`, on a logarithmically full set of scales
(paper: Proposition 3.6, `eq:res-excess`, `eq:res-absolute-excess`).

The definitions used are:
`LambertDigits.Digits.Laws.hTau`, `LambertDigits.Digits.Laws.markU`, `LambertDigits.Digits.Laws.OddResidue`,
`LambertDigits.Digits.Laws.MarkDensity`, `LambertDigits.Digits.Laws.LogFullScaleSet`,
`LambertDigits.Arithmetic.Model.Cplus`, `LambertDigits.Arithmetic.Model.Cminus`,
`LambertDigits.Arithmetic.Model.PaperParameter.D`, `LambertDigits.Arithmetic.Model.PaperArray.fullWords`.
-/

open Filter Finset
open scoped BigOperators Topology Classical

namespace LambertDigits.Sieve.Shared

noncomputable section

/-- Unordered source pairs of equal height under `hTau`, both with mark `γ`
modulo `2^R`. Each pair is counted once, using the strict order on sources. -/
def tauCollisionPairs (R : ℕ) (γ : LambertDigits.Digits.Laws.OddResidue R) (S : Finset ℕ) :
    Finset (ℕ × ℕ) :=
  (S ×ˢ S).filter fun p =>
    p.1 < p.2 ∧ LambertDigits.Digits.Laws.hTau p.1 = LambertDigits.Digits.Laws.hTau p.2 ∧
      LambertDigits.Digits.Laws.markU p.1 % 2 ^ R = γ.val.val ∧
      LambertDigits.Digits.Laws.markU p.2 % 2 ^ R = γ.val.val

/-- `C_γ(u)` for `h_τ`: sources in `(⌊u⌋, ⌊2u⌋]`, normalized by `u`.
The convention is the same as for `LambertDigits.Arithmetic.Model.Cplus` and `LambertDigits.Arithmetic.Model.Cminus`.
-/
def Ctau (R : ℕ) (γ : LambertDigits.Digits.Laws.OddResidue R) (u : ℝ) : ℝ :=
  ((tauCollisionPairs R γ (Ioc ⌊u⌋₊ ⌊2 * u⌋₊)).card : ℝ) / u

/-- `Ex_R(Y)` for `h_τ`: mean positive excess over `D/2 < d ≤ D`.
The target for each mark is `Γ_γ = π_γ² / 2` (the case r = t = 1). -/
def excessTau (π : LambertDigits.Digits.Laws.MarkDensity) (R : ℕ) (Y : ℝ) : ℝ :=
  (∑ d ∈ LambertDigits.Arithmetic.Model.PaperArray.fullWords Y, ∑ γ : LambertDigits.Digits.Laws.OddResidue R,
      max 0 (Ctau R γ ((LambertDigits.Arithmetic.Model.PaperParameter.D Y : ℝ) * Y / d) - (π R γ) ^ 2 / 2)) /
    ((LambertDigits.Arithmetic.Model.PaperArray.fullWords Y).card : ℝ)

/-- Proposition for `h_τ`: one set of scales for all mark moduli.
-/
def hasVanishingTauExcess (π : LambertDigits.Digits.Laws.MarkDensity) : Prop :=
  ∃ 𝒴 : Set ℝ, LambertDigits.Digits.Laws.LogFullScaleSet 𝒴 ∧
    ∀ R : ℕ, 1 ≤ R → Tendsto (excessTau π R) (atTop ⊓ 𝓟 𝒴) (𝓝 0)

/-- `Ex(Y)` for `n − ω(n)`, with target value 1/2. -/
def excessMinus (Y : ℝ) : ℝ :=
  (∑ d ∈ LambertDigits.Arithmetic.Model.PaperArray.fullWords Y,
      max 0 (LambertDigits.Arithmetic.Model.Cminus ((LambertDigits.Arithmetic.Model.PaperParameter.D Y : ℝ) * Y / d) - 1 / 2)) /
    ((LambertDigits.Arithmetic.Model.PaperArray.fullWords Y).card : ℝ)

/-- Proposition for `n − ω(n)`.
-/
def hasVanishingMinusExcess : Prop :=
  ∃ 𝒴 : Set ℝ, LambertDigits.Digits.Laws.LogFullScaleSet 𝒴 ∧
    Tendsto excessMinus (atTop ⊓ 𝓟 𝒴) (𝓝 0)

/-- `Ex(Y)` for `n + ω(n)`, with target value 1/2. -/
def excessPlus (Y : ℝ) : ℝ :=
  (∑ d ∈ LambertDigits.Arithmetic.Model.PaperArray.fullWords Y,
      max 0 (LambertDigits.Arithmetic.Model.Cplus ((LambertDigits.Arithmetic.Model.PaperParameter.D Y : ℝ) * Y / d) - 1 / 2)) /
    ((LambertDigits.Arithmetic.Model.PaperArray.fullWords Y).card : ℝ)

/-- Proposition for `n + ω(n)`.
-/
def hasVanishingPlusExcess : Prop :=
  ∃ 𝒴 : Set ℝ, LambertDigits.Digits.Laws.LogFullScaleSet 𝒴 ∧
    Tendsto excessPlus (atTop ⊓ 𝓟 𝒴) (𝓝 0)

end
end LambertDigits.Sieve.Shared
