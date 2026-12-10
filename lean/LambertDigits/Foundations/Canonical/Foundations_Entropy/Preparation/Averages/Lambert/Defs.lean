import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Basic.Digits
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Order.Filter.AtTopBot.Basic

/-! # Lambert series, empirical word laws and logarithmic normality

Definitions used in the statements of the relevant section of the paper.

* `lambert B c = ∑_{q ≥ 2} c_q / (B^q - 1)` (weighted Lambert series, the relevant section), with the
  rational truncation `lambertTrunc B c M = ∑_{2 ≤ q ≤ M} c_q/(B^q-1)` and
  `lambertDelta c M = 4 ∑_{q > M} |c_q|/q` (the paper's `δ(M)`).
* `primeLambert B P = ∑_{p ∈ P} 1/(B^p - 1)`.
* `dyadicFreq B R α N v` is the mass `ν_N(α)` gives to the `R`-cylinder with code `v`,
  i.e. the fraction of `m ∈ (N, 2N]` whose `R`-word at position `m` has code `v`.
* `prefFreq B R α X v` is the same for the logarithmic prefix measure `μ_X^pref(α)`
  (weights `1/m` on `1 ≤ m ≤ X`, normalised).
* `blockEntropy B R μ = H_R` in bits of a law `μ` on the `B^R` codes.
* `IsLogNormal b α`: every word of length `K` has logarithmic density `b^{-K}`, in the same cylinder formulation as `PrimeGapNormality.BFree.IsNormal`.
-/

open Finset Filter Topology

namespace LambertDigits.Averages

open PrimeGapNormality.BFree

/-! ### Lambert series -/

/-- The term `c_q/(B^q - 1)` for `q ≥ 2` (and `0` for `q < 2`). -/
noncomputable def lambertTerm (B : ℕ) (c : ℕ → ℤ) (q : ℕ) : ℝ :=
  if 2 ≤ q then (c q : ℝ) / ((B : ℝ) ^ q - 1) else 0

/-- `β = ∑_{q ≥ 2} c_q/(B^q - 1)`. -/
noncomputable def lambert (B : ℕ) (c : ℕ → ℤ) : ℝ := ∑' q, lambertTerm B c q

/-- Rational truncation `β^{(≤ M)} = ∑_{2 ≤ q ≤ M} c_q/(B^q - 1)`. -/
noncomputable def lambertTrunc (B : ℕ) (c : ℕ → ℤ) (M : ℕ) : ℝ :=
  ∑ q ∈ range (M + 1), lambertTerm B c q

/-- `δ(M) = 4 ∑_{q > M} |c_q|/q`. -/
noncomputable def lambertDelta (c : ℕ → ℤ) (M : ℕ) : ℝ :=
  4 * ∑' q : ℕ, if M < q then |(c q : ℝ)| / q else 0

/-- The prime Lambert series `α_{P,B} = ∑_{p ∈ P} 1/(B^p - 1)`. -/
noncomputable def primeLambert (B : ℕ) (P : Set ℕ) : ℝ :=
  ∑' p : ℕ, P.indicator (fun p : ℕ => (1 : ℝ) / ((B : ℝ) ^ p - 1)) p

/-! ### Empirical word laws -/

/-- Positions `m ∈ (N, 2N]` of the dyadic measure `ν_N`. -/
noncomputable def dyadicSet (N : ℝ) : Finset ℕ := Ioc ⌊N⌋₊ ⌊2 * N⌋₊

/-- `ν_N(α)` of the `R`-cylinder with code `v`. -/
noncomputable def dyadicFreq (B R : ℕ) (α N : ℝ) (v : ℕ) : ℝ :=
  (((dyadicSet N).filter fun m => wordCode B R ((B : ℝ) ^ m * α) = v).card : ℝ) /
    (dyadicSet N).card

/-- `μ_X^pref(α)` of the `R`-cylinder with code `v`. -/
noncomputable def prefFreq (B R : ℕ) (α : ℝ) (X : ℕ) (v : ℕ) : ℝ :=
  (∑ m ∈ (Icc 1 X).filter (fun m => wordCode B R ((B : ℝ) ^ m * α) = v), (1 : ℝ) / m) /
    ∑ m ∈ Icc 1 X, (1 : ℝ) / m

/-- Shannon entropy in bits of a law on the codes `{0, …, B^R - 1}`. -/
noncomputable def blockEntropy (B R : ℕ) (μ : ℕ → ℝ) : ℝ :=
  (∑ v ∈ range (B ^ R), Real.negMulLog (μ v)) / Real.log 2

/-! ### Logarithmic normality -/

open Classical in
/-- **Logarithmic normality** in base `b`: for every word length `K` and code `v < b^K`,
`(1/log X) ∑_{1 ≤ m ≤ X, (z_{m+1},…,z_{m+K}) = v} 1/m → b^{-K}`.
The cylinder condition `fract (b^m α) ∈ digitCylinder b K v` is exactly
"the `K`-word at position `m` has code `v`" (`fract_mem_digitCylinder_iff`). -/
def IsLogNormal (b : ℕ) (α : ℝ) : Prop :=
  ∀ K v : ℕ, v < b ^ K →
    Tendsto (fun X : ℕ =>
      (∑ m ∈ (Icc 1 X).filter (fun m => Int.fract ((b : ℝ) ^ m * α) ∈ digitCylinder b K v),
          (1 : ℝ) / m) / Real.log X)
      atTop (𝓝 ((b : ℝ) ^ K)⁻¹)

/-! ### Elementary facts -/

/-- Lower bound for the number of positions in the dyadic law of the relevant section.
-/
theorem dyadicSet_card_ge {N : ℝ} (hN : 1 ≤ N) : N - 1 ≤ ((dyadicSet N).card : ℝ) := by
  unfold dyadicSet
  rw [Nat.card_Ioc]
  have h1 : (⌊N⌋₊ : ℝ) ≤ N := Nat.floor_le (by linarith)
  have h2 : 2 * N - 1 < (⌊2 * N⌋₊ : ℝ) := by
    have := Nat.lt_floor_add_one (2 * N)
    linarith
  have hle : ⌊N⌋₊ ≤ ⌊2 * N⌋₊ := Nat.floor_le_floor (by linarith)
  rw [Nat.cast_sub hle]
  linarith

/-- The dyadic law of the relevant section has at least one sampled position when `N ≥ 1`.
-/
theorem dyadicSet_nonempty {N : ℝ} (hN : 1 ≤ N) : (dyadicSet N).Nonempty := by
  have h1 : (⌊N⌋₊ : ℝ) ≤ N := Nat.floor_le (by linarith)
  have h2 : ⌊N⌋₊ + 1 ≤ ⌊2 * N⌋₊ := by
    apply Nat.le_floor
    push_cast
    linarith
  exact ⟨⌊N⌋₊ + 1, by
    unfold dyadicSet
    rw [mem_Ioc]
    omega⟩

/-- Every position in the dyadic law of the relevant section is at most its upper endpoint.
-/
theorem dyadicSet_le {N : ℝ} (hN : 0 ≤ N) {m : ℕ} (hm : m ∈ dyadicSet N) :
    (m : ℝ) ≤ 2 * N := by
  unfold dyadicSet at hm
  rw [mem_Ioc] at hm
  exact (Nat.cast_le.2 hm.2).trans (Nat.floor_le (by linarith))

/-- Positions in the dyadic law of the relevant section are positive, even without a sign assumption on `N`.
-/
theorem one_le_of_mem_dyadicSet {N : ℝ} {m : ℕ} (hm : m ∈ dyadicSet N) : 1 ≤ m := by
  unfold dyadicSet at hm
  rw [mem_Ioc] at hm
  omega

end LambertDigits.Averages
