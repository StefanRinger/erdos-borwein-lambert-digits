import LambertDigits.Additive.Model.Definitions
import LambertDigits.Foundations.Canonical.PrimeInputs.Assumptions

/-! `tameNonvalues` and `tamePoisson` are the two allowed interfaces for each
function. The other propositions document the elementary part that was
initially open. A theorem still assuming such a part is only a conditional
assembly statement. In particular, renaming a target as a proof obligation
does not constitute mathematical progress.
-/

noncomputable section
open Filter Finset
open scoped BigOperators Topology Classical

namespace LambertDigits.Additive.Model

/-- Exactly (3.89), with all real scales and a function-dependent threshold. -/
def tameNonvalues (f : ℕ → ℕ) : Prop :=
  dyadicLowerBound f (Real.exp (-1))

/-- Exactly (3.90), for each fixed hit count. -/
def tamePoisson (f : ℕ → ℕ) : Prop :=
  ∀ k : ℕ, Tendsto (logFrequency f k) atTop
    (𝓝 (Real.exp (-1) / (Nat.factorial k : ℝ)))

def allTameNonvalues : Prop :=
  ∀ f : ℕ → ℕ, Class f → tame f → tameNonvalues f

def allTamePoisson : Prop :=
  LambertDigits.PrimeInputs.TaoTeraevainen31ii → LambertDigits.PrimeInputs.SiegelWalfisz →
    LambertDigits.PrimeInputs.khaleZeroFree →
      ∀ f : ℕ → ℕ, Class f → tame f → tamePoisson f

def intersectionTame (w : ℕ → ℕ) : Prop :=
  ∀ P k : ℕ, 2 ≤ P → 1 ≤ k → Class (truncation w P k) ∧ tame (truncation w P k)

def lemma340Statement (w : ℕ → ℕ) (P k : ℕ) : Prop :=
  Class (truncation w P k) ∧
  (∀ p v : ℕ, p.Prime → 1 ≤ v →
    truncation w P k (p ^ v) ≤ intersectionConstant w P k) ∧
  tame (truncation w P k) ∧
  (∀ n : ℕ, n ≠ 0 → ¬ Wild P k n → w n = truncation w P k n) ∧
  (∀ x : ℝ, 1 ≤ x →
    (LambertDigits.Arithmetic.Model.prefixCount (Wild P k) x : ℝ) ≤ x * Delta P k) ∧
  (∀ Y : ℝ, 1 ≤ Y →
    (Vdyadic (truncation w P k) Y : ℝ) - 2 * Y * Delta P k ≤ (Vdyadic w Y : ℝ)) ∧
  (∀ x : ℝ, 1 ≤ x →
    (LambertDigits.Arithmetic.Model.prefixCount (fun m => H w m ≠ H (truncation w P k) m) x : ℝ) ≤
      2 * x * Delta P k)

def nonvaluesViaTruncation (w : ℕ → ℕ) : Prop :=
  (∀ P k : ℕ, 2 ≤ P → 1 ≤ k → tameNonvalues (truncation w P k)) →
    tameNonvalues w

def multiplePositive (w : ℕ → ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ x0 : ℝ, 1 ≤ x0 ∧
    ∀ x : ℝ, x0 ≤ x → c * x ≤ (Mtwo w x : ℝ)

def multipleFromNonvalues (w : ℕ → ℕ) : Prop :=
  globalLowerBound w (Real.exp (-1)) → multiplePositive w

def poissonViaTruncation (w : ℕ → ℕ) : Prop :=
  (∀ P k : ℕ, 2 ≤ P → 1 ≤ k → tamePoisson (truncation w P k)) → tamePoisson w

def negativeCounterexample : Prop :=
  ∃ w : ℕ → ℤ, LambertDigits.Averages.IsArithmeticAdditive w ∧
    (∀ p : ℕ, p.Prime → w p = 1) ∧
    ∀ i : ℕ, 1 ≤ i → ∃ n : ℕ, 1 ≤ n ∧ (n : ℤ) + w n = (i : ℤ)

def sharpnessFromPoisson (w : ℕ → ℕ) : Prop :=
  tamePoisson w → ∀ c : ℝ, dyadicLowerBound w c → c ≤ Real.exp (-1)

def collisionStatement (w : ℕ → ℕ) : Prop :=
  (∀ ε : ℝ, 0 < ε → ∃ x0 : ℝ, 1 ≤ x0 ∧
    ∀ x : ℝ, x0 ≤ x → (Real.exp (-1) - ε) * x ≤ (repeatedSources w x : ℝ)) ∧
  (∀ ε : ℝ, 0 < ε → ∃ N0 : ℕ, 1 ≤ N0 ∧
    ∀ N : ℕ, N0 ≤ N → (2 * Real.exp (-1) - ε) * N ≤ (G w N : ℝ))

def collisionsFromNonvalues (w : ℕ → ℕ) : Prop :=
  globalLowerBound w (Real.exp (-1)) → collisionStatement w

end LambertDigits.Additive.Model
