import LambertDigits.Digits.Laws.ScalesSelection
import LambertDigits.Digits.Laws.MeanComparison
import LambertDigits.Arithmetic.Model.Globalization

/-!
# Natural prefix density from all dyadic intervals

Counting uses the actual positions 1≤m≤floor X. The geometric reconstruction
theorem holds for every predicate; the existing Cesàro endpoint adapter
then also gives the prefix convention m<N.
-/

noncomputable section
open Finset Filter LambertDigits.Digits.Laws
open scoped BigOperators Topology Classical

namespace LambertDigits.Correlation.Natural

/-- The natural prefix frequency of an arbitrary predicate on positive positions. -/
def natFrequencyReal (p : ℕ → Prop) (X : ℝ) : ℝ :=
  (LambertDigits.Arithmetic.Model.prefixCount p X : ℝ) / X

/-- The natural frequency of the canonical word code, at real prefix endpoints. -/
def natWordFrequencyReal (B R : ℕ) (α : ℝ) (v : ℕ) (X : ℝ) : ℝ :=
  natFrequencyReal (fun m => LambertDigits.Digits.Foundation.BinaryObstruction.wordAt B R α m = v) X

/-- The trivial prefix bound controls the geometric remainder. -/
theorem natFrequencyReal_bounds (p : ℕ → Prop) {X : ℝ} (hX : 0 < X) :
    0 ≤ natFrequencyReal p X ∧ natFrequencyReal p X ≤ 1 := by
  have hcard : LambertDigits.Arithmetic.Model.prefixCount p X ≤ ⌊X⌋₊ := by
    simpa only [LambertDigits.Arithmetic.Model.prefixCount, Nat.card_Icc, Nat.add_sub_cancel] using
      (Finset.card_filter_le (Finset.Icc 1 ⌊X⌋₊) p)
  have hreal : (LambertDigits.Arithmetic.Model.prefixCount p X : ℝ) ≤ X :=
    (Nat.cast_le.mpr hcard).trans (Nat.floor_le hX.le)
  exact ⟨div_nonneg (Nat.cast_nonneg _) hX.le, (div_le_one hX).mpr hreal⟩

/-- An ordinary dyadic limit at all real scales gives ordinary prefix
density. Only a bounded indicator count is used. -/
theorem natFrequencyReal_tendsto_of_dyadic (p : ℕ → Prop) (a : ℝ)
    (h : Tendsto (fun Y : ℝ => (LambertDigits.Arithmetic.Model.dyadicCount p Y : ℝ) / Y)
      atTop (𝓝 a)) :
    Tendsto (natFrequencyReal p) atTop (𝓝 a) := by
  let f : ℝ → ℝ := fun X => natFrequencyReal p X - a
  have hb : ∀ᶠ X : ℝ in atTop, |f X| ≤ 1 + |a| := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
    have hbound := natFrequencyReal_bounds p hX
    calc
      |f X| ≤ |natFrequencyReal p X| + |a| := abs_sub _ _
      _ ≤ 1 + |a| := by rw [abs_of_nonneg hbound.1]; exact add_le_add hbound.2 le_rfl
  have hs : Tendsto (fun X : ℝ => (1 / 2 : ℝ) * X) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  have hd0 := ((h.comp hs).sub_const a).const_mul (1 / 2 : ℝ)
  have hd : Tendsto (fun X : ℝ => f X - (1 / 2 : ℝ) * f ((1 / 2 : ℝ) * X))
      atTop (𝓝 0) := by
    have hd0' : Tendsto (fun X : ℝ => (1 / 2 : ℝ) *
        ((LambertDigits.Arithmetic.Model.dyadicCount p ((1 / 2 : ℝ) * X) : ℝ) / ((1 / 2 : ℝ) * X) - a))
        atTop (𝓝 0) := by simpa only [sub_self, mul_zero, Function.comp_apply] using hd0
    apply hd0'.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
    have hinc : (LambertDigits.Arithmetic.Model.prefixCount p ((1 / 2 : ℝ) * X) : ℝ) +
        (LambertDigits.Arithmetic.Model.dyadicCount p ((1 / 2 : ℝ) * X) : ℝ) =
        (LambertDigits.Arithmetic.Model.prefixCount p X : ℝ) := by
      have he := LambertDigits.Arithmetic.Model.prefixCount_add_dyadicCount p ((1 / 2 : ℝ) * X)
        (by positivity)
      rw [show (2 : ℝ) * ((1 / 2 : ℝ) * X) = X by ring] at he
      exact_mod_cast he
    dsimp only [f, natFrequencyReal]
    rw [← hinc]
    field_simp [hX.ne']
    <;> ring
  have hz : Tendsto f atTop (𝓝 0) :=
    tendsto_zero_of_geometric_difference f (C := 1 + |a|)
      (by positivity) (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) hb hd
  have hz' := hz.add_const a
  simpa only [f, sub_add_cancel, zero_add] using hz'

/-- The prefix convention `m < N` has the same limit. The existing
bounded Cesàro endpoint adapter removes the two boundary positions before
the real indicator counts are recovered. -/
theorem natFrequency_range_tendsto_of_natFrequencyReal
    (p : ℕ → Prop) (c : ℝ)
    (h : Tendsto (natFrequencyReal p) atTop (𝓝 c)) :
    Tendsto (fun N : ℕ => (((range N).filter p).card : ℝ) / N)
      atTop (𝓝 c) := by
  let f : ℕ → ℂ := fun n => if p n then 1 else 0
  have hsum (S : Finset ℕ) : ((S.filter p).card : ℂ) = ∑ n ∈ S, f n := by
    simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, f]
  have hf : ∀ n : ℕ, ‖f n‖ ≤ 1 := by
    intro n
    by_cases hn : p n <;> simp [f, hn]
  have hfrom : Tendsto (cesaroMeanFromOne f) atTop (𝓝 (c : ℂ)) := by
    have hNat := h.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    have hComplex := tendsto_ofReal_iff.mpr hNat
    change Tendsto (fun N : ℕ => (∑ n ∈ Icc 1 N, f n) / (N : ℂ))
      atTop (𝓝 (c : ℂ))
    simpa only [Function.comp_apply, cesaroMeanFromOne, natFrequencyReal,
      LambertDigits.Arithmetic.Model.prefixCount, Nat.floor_natCast, Complex.ofReal_div,
      Complex.ofReal_natCast, hsum] using hComplex
  have hRange := (cesaroMeanFromOne_tendsto_iff f hf).mp hfrom
  change Tendsto (fun N : ℕ => (∑ n ∈ range N, f n) / (N : ℂ))
    atTop (𝓝 (c : ℂ)) at hRange
  apply tendsto_ofReal_iff.mp
  simpa only [cesaroMean, Complex.ofReal_div, Complex.ofReal_natCast, hsum] using hRange

#print axioms natFrequencyReal_bounds
#print axioms natFrequencyReal_tendsto_of_dyadic
#print axioms natFrequency_range_tendsto_of_natFrequencyReal

end LambertDigits.Correlation.Natural
