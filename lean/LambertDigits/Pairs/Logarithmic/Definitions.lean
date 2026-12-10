import LambertDigits.Arithmetic.Model.Foundations
import LambertDigits.Arithmetic.Model.MinusFoundations
import LambertDigits.Digits.Laws.Assumptions
import Mathlib.Data.EReal.Basic

/-! Sources start at 1. For `N1`, only the counted
source is bounded; its other partner may exceed x. Pair counts are
unordered and contain no diagonal.
-/

noncomputable section
open Filter Finset MeasureTheory
open scoped BigOperators Topology Classical

namespace LambertDigits.Pairs.Logarithmic

/-- The existing unordered pair count for the plus case, unchanged. -/
abbrev N2 (x : ℝ) : ℕ := LambertDigits.Arithmetic.Model.F x

/-- The same cumulative convention for n - ω(n). -/
abbrev N2minus (x : ℝ) : ℕ := LambertDigits.Arithmetic.Model.Fminus x

/-- Sources up to x whose height has another positive source.
The existential quantifier over the partner explicitly has no upper bound. -/
def N1 (x : ℝ) : ℕ :=
  LambertDigits.Arithmetic.Model.prefixCount
    (fun n => ∃ m : ℕ, 1 ≤ m ∧ m ≠ n ∧ LambertDigits.Arithmetic.Model.hPlus m = LambertDigits.Arithmetic.Model.hPlus n) x

/-- Heights up to x with exactly k positive sources. -/
def Sk (k : ℕ) (x : ℝ) : ℕ :=
  LambertDigits.Arithmetic.Model.prefixCount (fun m => LambertDigits.Arithmetic.Model.Hplus m = k) x

/-- The nonnegative boundary loss in the N1 identity. -/
def D (x : ℝ) : ℕ :=
  LambertDigits.Arithmetic.Model.prefixCount
    (fun n => x < (LambertDigits.Arithmetic.Model.hPlus n : ℝ) ∧
      LambertDigits.Arithmetic.Model.Hplus (LambertDigits.Arithmetic.Model.hPlus n) = 1) x

def poissonWeight (k : ℕ) : ℝ := Real.exp (-1) / (k.factorial : ℝ)

/-- One measurable exceptional set of real scales. -/
def logThin (E : Set ℝ) : Prop :=
  MeasurableSet E ∧ E ⊆ Set.Ici 2 ∧
    Tendsto (fun X : ℝ =>
      (∫ x in Set.Icc 2 X ∩ E, (1 / x : ℝ)) / Real.log X) atTop (𝓝 0)

/-- Joint convergence of all counts named in the corollary. -/
def asymptoticsOn (l : Filter ℝ) : Prop :=
  Tendsto (fun x : ℝ => (N1 x : ℝ) / x) l (𝓝 (1 - Real.exp (-1))) ∧
  Tendsto (fun x : ℝ => (N2 x : ℝ) / x) l (𝓝 (1 / 2)) ∧
  ∀ k : ℕ, Tendsto (fun x : ℝ => (Sk k x : ℝ) / x) l (𝓝 (poissonWeight k))

/-- The mathematical upper-limsup hypothesis of Corollary.
The extended real range prevents a hidden prior boundedness assumption
and thus an unnecessary EPS-III input.
-/
def upperPairBound : Prop :=
  Filter.limsup (fun x : ℝ => (((N2 x : ℝ) / x) : EReal)) atTop ≤
    ((1 / 2 : ℝ) : EReal)

theorem N2_eq_F (x : ℝ) : N2 x = LambertDigits.Arithmetic.Model.F x := rfl

theorem Sk_zero_eq_V (x : ℝ) : Sk 0 x = LambertDigits.Arithmetic.Model.V x := rfl

theorem N1_mono {x y : ℝ} (hxy : x ≤ y) : N1 x ≤ N1 y :=
  LambertDigits.Arithmetic.Model.prefixCount_mono _ hxy

theorem N2_mono {x y : ℝ} (hxy : x ≤ y) : N2 x ≤ N2 y := by
  apply Finset.card_le_card
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
  have hf := Nat.floor_mono hxy
  exact ⟨⟨⟨hp.1.1.1, hp.1.1.2.trans hf⟩,
    ⟨hp.1.2.1, hp.1.2.2.trans hf⟩⟩, hp.2⟩

theorem N2minus_mono {x y : ℝ} (hxy : x ≤ y) : N2minus x ≤ N2minus y :=
  LambertDigits.Arithmetic.Model.Fminus_mono hxy

theorem Sk_mono (k : ℕ) {x y : ℝ} (hxy : x ≤ y) : Sk k x ≤ Sk k y :=
  LambertDigits.Arithmetic.Model.prefixCount_mono _ hxy

theorem Sk_le_floor (k : ℕ) (x : ℝ) : Sk k x ≤ ⌊x⌋₊ := by
  letI : DecidablePred (fun m => LambertDigits.Arithmetic.Model.Hplus m = k) :=
    fun m => Classical.propDecidable (LambertDigits.Arithmetic.Model.Hplus m = k)
  simpa [Sk, LambertDigits.Arithmetic.Model.prefixCount] using
    Finset.card_filter_le (Finset.Icc 1 ⌊x⌋₊) (fun m => LambertDigits.Arithmetic.Model.Hplus m = k)

theorem Sk_le (k : ℕ) {x : ℝ} (hx : 0 ≤ x) : (Sk k x : ℝ) ≤ x := by
  have h : (Sk k x : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast Sk_le_floor k x
  exact h.trans (Nat.floor_le hx)

end LambertDigits.Pairs.Logarithmic
