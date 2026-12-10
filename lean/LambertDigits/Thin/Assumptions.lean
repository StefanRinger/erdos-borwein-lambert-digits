import LambertDigits.Thin.Parameter
import LambertDigits.Thin.RankinDefinitions

/-! # Named lemma statements for Subsection 9.5

These definitions are propositions, not axioms. Both originally open
paper obligations are now fully proved: `LambertDigits.Thin.lemma_9_11` and
`LambertDigits.Thin.lemma_9_13`. The definitions remain as unchanged, inspectable
contracts for the actual paper lemmas. No open assumption remains in
this file.
-/

noncomputable section
open Finset
open scoped BigOperators Topology Classical

namespace LambertDigits.Thin
open LambertDigits.Applications.Classical

/-- Actual vanishing of the slices at a fixed external scale Y.
The quantified scale is real; m, p, and v are natural numbers. The exponent
v is positive, and the factorization equality encodes p^v ∥ m. -/
def SliceVanishing (B q : ℕ) (c : ℕ → ℤ) : Prop :=
  ∃ Y₀ : ℝ, 1 ≤ Y₀ ∧ ∀ Y : ℝ, Y₀ ≤ Y → ∀ m p v : ℕ,
    1 ≤ m → (m : ℝ) ≤ Y → p.Prime → 1 ≤ v → m.factorization p = v →
    32 * sliceWindowLength B q (∑' a : ℕ, |(c a : ℝ)| / a) Y ≤ p ^ v →
    sliceSum c p v m = 0

/-- Lemma (slices). The proof does not need infinite support;
this is the corresponding stronger version, also valid for finite sequences.
-/
def Lemma911 : Prop :=
  ∀ (B q : ℕ) (r : ℤ) (c : ℕ → ℤ),
    2 ≤ B → 1 ≤ q → IsThin c →
    lambertSeries B c = (r : ℝ) / (q : ℝ) → SliceVanishing B q c

/-- Lemma (thin supports), with exactly the exponent 1/10 from (9.8).
`supportCount` counts only positive indices, so c 0 causes no problem.
-/
def Lemma913 : Prop :=
  ∀ (B : ℕ) (c : ℕ → ℤ), 2 ≤ B → IsThin c →
    Set.Infinite {a : ℕ | c a ≠ 0} → HasSparseSupport {a : ℕ | c a ≠ 0} →
    Irrational (lambertSeries B c)

end LambertDigits.Thin
