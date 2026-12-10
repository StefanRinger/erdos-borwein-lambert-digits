import LambertDigits.Divisors.ConditionalLimits
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-! # Fractional bounds for bilateral series and finite means

The natural-index fractional summability theorem from the paper's
existing transfer proof is reused on the two halves of the integers.
-/

noncomputable section
open Finset Filter
open scoped Classical BigOperators Topology

namespace LambertDigits.Divisors

/-- `eq:pisot-trace-filter`: fractional summability on the
integers implies ordinary summability, by the two natural-index halves.
-/
theorem summable_of_summable_fractional_int (f : ℤ → ℝ)
    (hf0 : ∀ i, 0 ≤ f i) {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hs : Summable (fun i => (f i) ^ α)) : Summable f := by
  apply Summable.of_nat_of_neg_add_one
  · exact LambertDigits.Digits.Foundation.Resonant.summable_of_summable_fractional
      (fun n => f (n : ℤ)) (fun n => hf0 _) hα hα1
      (hs.comp_injective Nat.cast_injective)
  · have hinj : Function.Injective (fun n : ℕ => -((n : ℤ) + 1)) := by
      intro a b hab
      change -((a : ℤ) + 1) = -((b : ℤ) + 1) at hab
      omega
    exact LambertDigits.Digits.Foundation.Resonant.summable_of_summable_fractional
      (fun n => f (-((n : ℤ) + 1))) (fun n => hf0 _) hα hα1
      (hs.comp_injective hinj)

/-- `eq:pisot-trace-filter`: an absolutely summable bilateral
series obeys the same fractional subadditivity as its finite sums.
-/
theorem abs_tsum_rpow_le_int (f : ℤ → ℝ) {α : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1)
    (hs : Summable (fun i => |f i| ^ α)) :
    |∑' i, f i| ^ α ≤ ∑' i, |f i| ^ α := by
  have habs : Summable (fun i => |f i|) :=
    summable_of_summable_fractional_int (fun i => |f i|)
      (fun i => abs_nonneg _) hα hα1 hs
  have hf : Summable f := by
    apply Summable.of_norm
    simpa only [Real.norm_eq_abs] using habs
  have hl : Tendsto (fun s : Finset ℤ => |∑ i ∈ s, f i| ^ α)
      atTop (𝓝 (|∑' i, f i| ^ α)) :=
    ((Real.continuous_rpow_const hα.le).tendsto _).comp
      (continuous_abs.tendsto _ |>.comp hf.hasSum)
  apply le_of_tendsto_of_tendsto hl hs.hasSum
  apply Eventually.of_forall
  intro s
  exact (Real.rpow_le_rpow (abs_nonneg _) (abs_sum_le_sum_abs _ _) hα.le).trans
    (LambertDigits.Digits.Foundation.Resonant.finite_sum_rpow_le s (fun i => |f i|)
      (fun i => abs_nonneg _) hα hα1)

/-- `eq:pisot-trace-filter`: fractional dominated convergence
for bilateral real series, with a single summable domination sequence.
-/
theorem tendsto_tsum_of_dominated_fractional_int
    {F : ℕ → ℤ → ℝ} {f B : ℤ → ℝ} {α : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) (hB0 : ∀ i, 0 ≤ B i)
    (hB : Summable B) (hlim : ∀ i, Tendsto (fun R => F R i) atTop (𝓝 (f i)))
    (hbound : ∀ R i, |F R i| ^ α ≤ B i) :
    Tendsto (fun R => ∑' i, F R i) atTop (𝓝 (∑' i, f i)) := by
  let D : ℤ → ℝ := fun i => (B i) ^ α⁻¹
  have hD0 (i : ℤ) : 0 ≤ D i := Real.rpow_nonneg (hB0 i) _
  have hDp : Summable (fun i => (D i) ^ α) := by
    simpa only [D, Real.rpow_inv_rpow (hB0 _) hα.ne'] using hB
  have hD : Summable D :=
    summable_of_summable_fractional_int D hD0 hα hα1 hDp
  apply tendsto_tsum_of_dominated_convergence hD hlim
  apply Eventually.of_forall
  intro R i
  rw [Real.norm_eq_abs]
  exact (Real.le_rpow_inv_iff_of_pos (abs_nonneg _) (hB0 i) hα).mpr (hbound R i)

/-- `eq:pisot-residue-moment`: a finite mean commutes with
an absolutely summable series of real functions.
-/
theorem finiteMean_tsum {A I : Type*} (s : Finset A) (F : I → A → ℝ)
    (hs : ∀ z ∈ s, Summable (fun i => F i z)) :
    LambertDigits.Thin.finiteMean s (fun z => ∑' i, F i z) =
      ∑' i, LambertDigits.Thin.finiteMean s (F i) := by
  unfold LambertDigits.Thin.finiteMean
  rw [← Summable.tsum_finsetSum hs, tsum_div_const]

/-- `eq:pisot-residue-moment`: the whole bilateral filter
has a mean fractional error bounded by the sum of its individual mean errors.
-/
theorem finiteMean_abs_tsum_rpow_le {A : Type*} (s : Finset A)
    (F : ℤ → A → ℝ) {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hs : ∀ z ∈ s, Summable (fun i => |F i z| ^ α)) :
    LambertDigits.Thin.finiteMean s (fun z => |∑' i, F i z| ^ α) ≤
      ∑' i, LambertDigits.Thin.finiteMean s (fun z => |F i z| ^ α) := by
  calc
    _ ≤ LambertDigits.Thin.finiteMean s (fun z => ∑' i, |F i z| ^ α) :=
      LambertDigits.Thin.finiteMean_mono s (fun z hz => abs_tsum_rpow_le_int
        (fun i => F i z) hα hα1 (hs z hz))
    _ = _ := finiteMean_tsum s (fun i z => |F i z| ^ α) hs

end LambertDigits.Divisors

#print axioms LambertDigits.Divisors.summable_of_summable_fractional_int
#print axioms LambertDigits.Divisors.abs_tsum_rpow_le_int
#print axioms LambertDigits.Divisors.tendsto_tsum_of_dominated_fractional_int
#print axioms LambertDigits.Divisors.finiteMean_tsum
#print axioms LambertDigits.Divisors.finiteMean_abs_tsum_rpow_le
