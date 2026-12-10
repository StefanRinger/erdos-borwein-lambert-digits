import LambertDigits.Additive.Model.TExcess
import LambertDigits.Additive.Model.TFirstMoment
import LambertDigits.Additive.Model.TConstant

/-!
# Two representations from the T-moments

This short adapter combines the density of T, the logarithmic source
boundary, the nonvalue bound already obtained, and Cauchy--Schwarz.
The two inputs for moment and density are supplied by their actual
proofs in `TMultiple`.
-/

noncomputable section
open Filter Finset
open scoped BigOperators Topology Classical

namespace LambertDigits.Additive.Model

theorem multiple_from_t_moments {w : ℕ → ℕ} (hw : Class w)
    (hT : Tendsto (fun N : ℕ => (Tcount N : ℝ) / N) atTop
      (𝓝 (7 / Real.pi ^ 2)))
    (hmoment : ∃ C : ℝ, 0 < C ∧ ∃ N0 : ℕ, 1 ≤ N0 ∧ ∀ N : ℕ, N0 ≤ N →
      (∑ m ∈ Icc 1 N, (HT w m : ℝ) ^ 2) ≤ C * N) :
    multipleFromNonvalues w := by
  intro hglobal
  let gap : ℝ := 7 / Real.pi ^ 2 - 1 + Real.exp (-1)
  have hgap : 0 < gap := T_surplus_pos
  have hε : 0 < gap / 4 := by positivity
  obtain ⟨NF, hNF, hfirst⟩ := sum_HT_eventually_lower hw hT hε
  obtain ⟨xV, _hxV, hvoid⟩ := hglobal (gap / 4) hε
  have hexcess : ∃ δ : ℝ, 0 < δ ∧ ∃ N0 : ℕ, 1 ≤ N0 ∧
      ∀ N : ℕ, N0 ≤ N → δ * N ≤ ∑ m ∈ Icc 1 N, ((HT w m - 1 : ℕ) : ℝ) := by
    refine ⟨gap / 2, by positivity, max NF ⌈xV⌉₊,
      hNF.trans (le_max_left _ _), ?_⟩
    intro N hN
    have hFN : NF ≤ N := (le_max_left _ _).trans hN
    have hVN : xV ≤ (N : ℝ) := (Nat.le_ceil xV).trans (by
      exact_mod_cast (le_max_right NF ⌈xV⌉₊).trans hN)
    have hf := hfirst N hFN
    have hv := hvoid (N : ℝ) hVN
    have haccount := sum_le_excess_add_sub_V w (HT w) (HT_le_H w) N
    dsimp [gap] at *
    nlinarith
  exact multiple_positive_of_nat w
    (multi_linear_of_excess_secondMoment (HT w) (H w) (HT_le_H w) hexcess hmoment)

#print axioms multiple_from_t_moments

end LambertDigits.Additive.Model
