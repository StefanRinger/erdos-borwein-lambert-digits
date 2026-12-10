import LambertDigits.Certificates.E2CompoundComparison

/-!
# Finite lower weights under the actual product laws

These theorems connect positive rational computation certificates to
actual mark, column, and carry probabilities. Truncated mass is only
discarded, never renormalized.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators

namespace LambertDigits.Certificates

noncomputable section

/-- A finite sum of pointwise lower weights is bounded by the actual product event. -/
theorem finiteProduct_weighted_event_le (ρ : Measure ℕ) [IsProbabilityMeasure ρ]
    (J K : ℕ) (w : Fin (K + 1) → ℝ)
    (hw0 : ∀ s, 0 ≤ w s) (hw : ∀ s, w s ≤ ρ.real {s.val})
    (P : (Fin J → ℕ) → Prop) [DecidablePred P] :
    (∑ a : Fin J → Fin (K + 1),
      if P (boundedColumnVector a) then ∏ j : Fin J, w (a j) else 0) ≤
      (finiteColumnLaw ρ J).real {a | P a} := by
  classical
  let t : Finset (Fin J → ℕ) := Finset.univ.image (@boundedColumnVector J K)
  let s := t.filter P
  have hsum : (finiteColumnLaw ρ J).real s =
      ∑ a : Fin J → Fin (K + 1),
        if P (boundedColumnVector a) then ∏ j : Fin J, ρ.real {(a j).val} else 0 := by
    calc
      _ = ∑ a ∈ s, (finiteColumnLaw ρ J).real {a} :=
        (sum_measureReal_singleton s).symm
      _ = ∑ a ∈ t, if P a then (finiteColumnLaw ρ J).real {a} else 0 := by
        rw [Finset.sum_filter]
      _ = ∑ a : Fin J → Fin (K + 1),
          if P (boundedColumnVector a) then
            (finiteColumnLaw ρ J).real {boundedColumnVector a} else 0 := by
        dsimp only [t]
        rw [Finset.sum_image]
        exact fun a _ b _ h => boundedColumnVector_injective J K h
      _ = _ := by simp only [finiteColumnLaw_real_singleton, boundedColumnVector]
  calc
    _ ≤ ∑ a : Fin J → Fin (K + 1),
        if P (boundedColumnVector a) then ∏ j : Fin J, ρ.real {(a j).val} else 0 := by
      apply Finset.sum_le_sum
      intro a _
      split_ifs
      · exact Finset.prod_le_prod₀ (fun j _ => hw0 (a j)) (fun j _ => hw (a j))
      · exact le_rfl
    _ = (finiteColumnLaw ρ J).real s := hsum.symm
    _ ≤ _ := measureReal_mono fun a ha => (Finset.mem_filter.mp ha).2

theorem prefixCarryEvenProbability_lower_of_column_weights
    (ρ : Measure ℕ) [IsProbabilityMeasure ρ] (J K : ℕ) (w : Fin (K + 1) → ℝ)
    (hw0 : ∀ s, 0 ≤ w s) (hw : ∀ s, w s ≤ ρ.real {s.val}) :
    (∑ a : Fin J → Fin (K + 1),
      if carryNat J (boundedColumnVector a) % 2 = 0 then
        ∏ j : Fin J, w (a j) else 0) ≤ prefixCarryEvenProbability ρ J :=
  finiteProduct_weighted_event_le ρ J K w hw0 hw (fun a => carryNat J a % 2 = 0)

/-- Retained odd mass is subtracted from one without any renormalization. -/
theorem prefixCarryEvenProbability_upper_of_column_odd_weights
    (ρ : Measure ℕ) [IsProbabilityMeasure ρ] (J K : ℕ) (w : Fin (K + 1) → ℝ)
    (hw0 : ∀ s, 0 ≤ w s) (hw : ∀ s, w s ≤ ρ.real {s.val}) :
    prefixCarryEvenProbability ρ J ≤ 1 -
      (∑ a : Fin J → Fin (K + 1),
        if carryNat J (boundedColumnVector a) % 2 ≠ 0 then
          ∏ j : Fin J, w (a j) else 0) := by
  have h := finiteProduct_weighted_event_le ρ J K w hw0 hw
    (fun a => carryNat J a % 2 ≠ 0)
  have hc : {a : Fin J → ℕ | carryNat J a % 2 ≠ 0} =
      {a : Fin J → ℕ | carryNat J a % 2 = 0}ᶜ := rfl
  rw [hc, probReal_compl_eq_one_sub MeasurableSet.of_discrete] at h
  change _ ≤ 1 - prefixCarryEvenProbability ρ J at h
  linarith

theorem compoundPoissonLaw_real_singleton_eq_integral
    (ν : Measure ℕ) [IsProbabilityMeasure ν] (y : ℕ) :
    (LambertDigits.Digits.Laws.compoundPoissonLaw ν).real {y} =
      ∫ n : ℕ, (finiteColumnLaw ν n).real {a | (∑ j : Fin n, a j) = y}
        ∂LambertDigits.Digits.Laws.poissonOne := by
  have hi := compoundPoissonLaw_integral_unitTest ν
    (fun z => if z = y then (1 : ℝ) else 0) (fun z => by split_ifs <;> norm_num)
  have hleft : (∫ z : ℕ, (if z = y then 1 else 0 : ℝ)
        ∂LambertDigits.Digits.Laws.compoundPoissonLaw ν) =
      (LambertDigits.Digits.Laws.compoundPoissonLaw ν).real {y} := by
    simpa only [Set.indicator, Set.mem_singleton_iff, Pi.one_apply] using
      integral_indicator_one (μ := LambertDigits.Digits.Laws.compoundPoissonLaw ν) (measurableSet_singleton y)
  have hright (n : ℕ) :
      (∫ a : Fin n → ℕ, (if (∑ j, a j) = y then 1 else 0 : ℝ)
        ∂finiteColumnLaw ν n) =
      (finiteColumnLaw ν n).real {a | (∑ j : Fin n, a j) = y} := by
    simpa only [Set.indicator, Set.mem_ofPred_eq, Pi.one_apply] using
      integral_indicator_one (μ := finiteColumnLaw ν n)
        (MeasurableSet.of_discrete : MeasurableSet {a : Fin n → ℕ | (∑ j, a j) = y})
  simpa only [hleft, hright] using hi

/-- Conditioning on at most `M` jumps and retaining finite jump weights gives a lower mass. -/
theorem compoundPoissonLaw_singleton_lower_of_weights
    (ν : Measure ℕ) [IsProbabilityMeasure ν] (K M y : ℕ)
    (w : Fin (K + 1) → ℝ) (hw0 : ∀ s, 0 ≤ w s)
    (hw : ∀ s, w s ≤ ν.real {s.val}) (L : ℝ)
    (hL : L ≤ Real.exp (-1)) :
    (∑ k ∈ Finset.range (M + 1), L / (k.factorial : ℝ) *
      ∑ a : Fin k → Fin (K + 1),
        if (∑ j : Fin k, (a j).val) = y then ∏ j : Fin k, w (a j) else 0) ≤
      (LambertDigits.Digits.Laws.compoundPoissonLaw ν).real {y} := by
  let g : ℕ → ℝ := fun k => (finiteColumnLaw ν k).real {a | (∑ j : Fin k, a j) = y}
  have hg0 (k : ℕ) : 0 ≤ g k := measureReal_nonneg
  have hg1 (k : ℕ) : g k ≤ 1 := measureReal_le_one
  have hgi : Integrable g LambertDigits.Digits.Laws.poissonOne :=
    integrable_unitTest _ g (measurable_of_countable _) (fun k => ⟨hg0 k, hg1 k⟩)
  calc
    _ ≤ ∑ k ∈ Finset.range (M + 1), LambertDigits.Digits.Laws.poissonOne.real {k} * g k := by
      apply Finset.sum_le_sum
      intro k _
      have hcount : L / (k.factorial : ℝ) ≤ LambertDigits.Digits.Laws.poissonOne.real {k} := by
        rw [poissonOne_real_singleton]
        exact div_le_div_of_nonneg_right hL (Nat.cast_nonneg _)
      have hprod := finiteProduct_weighted_event_le ν k K w hw0 hw
        (fun a => (∑ j : Fin k, a j) = y)
      have hpos : 0 ≤ ∑ a : Fin k → Fin (K + 1),
          if (∑ j : Fin k, (a j).val) = y then ∏ j : Fin k, w (a j) else 0 := by
        apply Finset.sum_nonneg
        intro a _
        split_ifs
        · exact Finset.prod_nonneg fun j _ => hw0 (a j)
        · exact le_rfl
      exact mul_le_mul hcount hprod hpos measureReal_nonneg
    _ = ∫ k in (Finset.range (M + 1) : Set ℕ), g k ∂LambertDigits.Digits.Laws.poissonOne := by
      simpa only [smul_eq_mul] using (setIntegral_finset (Finset.range (M + 1))
        hgi.integrableOn).symm
    _ ≤ ∫ k, g k ∂LambertDigits.Digits.Laws.poissonOne :=
      setIntegral_le_integral hgi (Eventually.of_forall hg0)
    _ = _ := (compoundPoissonLaw_real_singleton_eq_integral ν y).symm

end
end LambertDigits.Certificates

#check @LambertDigits.Certificates.finiteProduct_weighted_event_le
#print axioms LambertDigits.Certificates.finiteProduct_weighted_event_le
#check @LambertDigits.Certificates.prefixCarryEvenProbability_lower_of_column_weights
#print axioms LambertDigits.Certificates.prefixCarryEvenProbability_lower_of_column_weights
#check @LambertDigits.Certificates.prefixCarryEvenProbability_upper_of_column_odd_weights
#print axioms LambertDigits.Certificates.prefixCarryEvenProbability_upper_of_column_odd_weights
#check @LambertDigits.Certificates.compoundPoissonLaw_singleton_lower_of_weights
#print axioms LambertDigits.Certificates.compoundPoissonLaw_singleton_lower_of_weights
