import LambertDigits.Additive.PrimePreservingTruncation
import LambertDigits.Additive.Model.FiberComparison

/-! # Exact truncation transfer for the bounded-prime-value extension

The original wild-source error is unchanged. The existing generic fibre
comparison is applied to the new, actually prime-preserving truncation.
-/

noncomputable section
open LambertDigits.Arithmetic.Model LambertDigits.Additive.Model

namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)),
the prime-preserving truncation satisfies the existing tame-growth interface. -/
theorem primePreservingTruncationTame (w : ℕ → ℕ) (C P k : ℕ)
    (hC : ∀ p : ℕ, p.Prime → w p ≤ C) :
    tame (primePreservingTruncation w P k) :=
  ⟨primePreservingBound w C P k, (primePreservingBoundLower w C P k).1,
    primePreservingTruncationLinearBound w C P k hC⟩

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)),
the actual truncated source value is bounded by the stated fixed multiple
of its total prime-factor count. -/
theorem primePreservingTruncationGrowth (w : ℕ → ℕ) (C P k : ℕ)
    (hC : ∀ p : ℕ, p.Prime → w p ≤ C) {n : ℕ} (hn : n ≠ 0) :
    primePreservingTruncation w P k n ≤
      primePreservingBound w C P k * ArithmeticFunction.cardFactors n :=
  additive.le_mul_cardFactors (primePreservingTruncationAdditive w P k)
    (primePreservingTruncationLinearBound w C P k hC) hn

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)),
the dyadic nonvalue count pays exactly the original wild-source error
when this genuine prime-preserving truncation is removed. -/
theorem primePreservingTruncationVoidTransfer {w : ℕ → ℕ} (hw : additive w)
    (P k : ℕ) {Y : ℝ} (hY : 1 ≤ Y) :
    (Vdyadic (primePreservingTruncation w P k) Y : ℝ) - 2 * Y * Delta P k ≤
      (Vdyadic w Y : ℝ) :=
  Vdyadic_compare_of_agree_off_wild w (primePreservingTruncation w P k) P k
    (fun _ hn hgood => primePreservingTruncationAgrees hw P k hn hgood) hY

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)),
the complete representation counts differ only at the two images of the
original wild sources, with the same explicit truncation error. -/
theorem primePreservingTruncationCountTransfer {w : ℕ → ℕ} (hw : additive w)
    (P k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (prefixCount (fun m => H w m ≠ H (primePreservingTruncation w P k) m) x : ℝ) ≤
      2 * x * Delta P k :=
  H_disagreement_prefix_le w (primePreservingTruncation w P k) P k
    (fun _ hn hgood => primePreservingTruncationAgrees hw P k hn hgood) hx

end LambertDigits.Additive
