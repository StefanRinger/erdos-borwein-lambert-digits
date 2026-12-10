import LambertDigits.Pisot.Transfer.CubeMassEntropy

/-!
# Entropy of a finite observation relative to a comparison partition

For each comparison cell and coordinate, a reference row is chosen:
a point mass if the label is determined, otherwise the uniform distribution.
The product of these rows is a normalized reference distribution for
the full block. The existing conditional cross-entropy inequality gives
the comparison without an additional binary error term.

Every statement in this file concerns finite observations. Geometry
and averaging over cube placements are needed only when applying them.
-/

noncomputable section
open Finset Real MeasureTheory
open scoped Classical

namespace LambertDigits.Entropy

/-- The block comparison in nats. Good comparison cells determine the
corresponding label; only the mass of bad cells pays for the alphabet.
Determination is needed only at positively weighted sample points. -/
theorem sample_entropy_le_partition_add_bad_nat
    {ι α β κ : Type*} [Fintype α] [Nonempty α] [Fintype κ]
    [DecidableEq α] [DecidableEq β]
    (S : LambertDigits.Digits.Foundation.EntropyTransfer.Sample ι) (U : ι → κ → α) (V : ι → β)
    (Bad : β → κ → Prop) (rep : β → κ → α)
    (hgood : ∀ i ∈ S.s, 0 < S.w i → ∀ k, ¬Bad (V i) k → U i k = rep (V i) k) :
    S.H U ≤ S.H V + Real.log (Fintype.card α) *
      ∑ k, ∑ i ∈ S.s with Bad (V i) k, S.w i := by
  classical
  have hc : (0 : ℝ) < Fintype.card α := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card α)
  let row : β → κ → α → ℝ := fun v k a =>
    if Bad v k then (Fintype.card α : ℝ)⁻¹ else if a = rep v k then 1 else 0
  let R : β → (κ → α) → ℝ := fun v w => ∏ k, row v k (w k)
  have hrow_nonneg (v : β) (k : κ) (a : α) : 0 ≤ row v k a := by
    dsimp only [row]
    split_ifs <;> positivity
  have hrow_sum (v : β) (k : κ) : (∑ a, row v k a) = 1 := by
    by_cases h : Bad v k
    · simp only [row, if_pos h, sum_const, card_univ, nsmul_eq_mul]
      exact mul_inv_cancel₀ hc.ne'
    · simp [row, h]
  have hR_nonneg (v : β) (w : κ → α) : 0 ≤ R v w :=
    prod_nonneg (fun k _ => hrow_nonneg v k (w k))
  have hR_sum (v : β) : (∑ w, R v w) = 1 := by
    dsimp only [R]
    rw [← Fintype.prod_sum]
    simp only [hrow_sum, prod_const_one]
  have hrow_pos (i : ι) (hi : i ∈ S.s) (hwi : 0 < S.w i) (k : κ) :
      0 < row (V i) k (U i k) := by
    by_cases h : Bad (V i) k
    · simp only [row, if_pos h]
      exact inv_pos.mpr hc
    · simp only [row, if_neg h, hgood i hi hwi k h, if_true, zero_lt_one]
  have hR_pos (i : ι) (hi : i ∈ S.s) (hwi : 0 < S.w i) :
      0 < R (V i) (U i) :=
    prod_pos (fun k _ => hrow_pos i hi hwi k)
  have hrow_log (i : ι) (hi : i ∈ S.s) (hwi : 0 < S.w i) (k : κ) :
      -Real.log (row (V i) k (U i k)) =
        if Bad (V i) k then Real.log (Fintype.card α) else 0 := by
    by_cases h : Bad (V i) k
    · simp [row, h, Real.log_inv]
    · simp [row, h, hgood i hi hwi k h]
  have hterm (i : ι) (hi : i ∈ S.s) :
      S.w i * (-Real.log (R (V i) (U i))) =
        ∑ k, if Bad (V i) k then S.w i * Real.log (Fintype.card α) else 0 := by
    rcases (S.w_nonneg i hi).eq_or_lt with hz | hwi
    · simp [← hz]
    · dsimp only [R]
      rw [Real.log_prod (fun k _ => (hrow_pos i hi hwi k).ne'),
        ← sum_neg_distrib, mul_sum]
      apply sum_congr rfl
      intro k _
      rw [hrow_log i hi hwi k]
      split_ifs <;> simp
  have hcost : S.expectation (fun i => -Real.log (R (V i) (U i))) =
      Real.log (Fintype.card α) * ∑ k, ∑ i ∈ S.s with Bad (V i) k, S.w i := by
    unfold LambertDigits.Digits.Foundation.EntropyTransfer.Sample.expectation
    calc
      _ = ∑ i ∈ S.s, ∑ k,
          if Bad (V i) k then S.w i * Real.log (Fintype.card α) else 0 :=
        sum_congr rfl hterm
      _ = ∑ k, ∑ i ∈ S.s,
          if Bad (V i) k then S.w i * Real.log (Fintype.card α) else 0 := sum_comm
      _ = _ := by
        simp only [sum_filter, mul_sum, mul_ite, mul_zero]
        apply sum_congr rfl
        intro k _
        apply sum_congr rfl
        intro i _
        split_ifs <;> ring
  have hcross := S.conditional_crossEntropy_ge V U R hR_nonneg
    (fun v => (sum_le_sum_of_subset_of_nonneg (subset_univ (S.s.image U))
      (fun w _ _ => hR_nonneg v w)).trans_eq (hR_sum v)) hR_pos
  rw [hcost] at hcross
  exact (S.H_le_of_determined U (fun i => (V i, U i))
    (fun _ _ _ _ h => congrArg Prod.snd h)).trans hcross

/-- The bit formulation on the existing finite `Sample` API. -/
theorem sample_entropy_le_partition_add_bad
    {ι α β κ : Type*} [Fintype α] [Nonempty α] [Fintype κ]
    [DecidableEq α] [DecidableEq β]
    (S : LambertDigits.Averages.Sample ι) (U : ι → κ → α) (V : ι → β)
    (Bad : β → κ → Prop) (rep : β → κ → α)
    (hgood : ∀ i ∈ S.s, 0 < S.w i → ∀ k, ¬Bad (V i) k → U i k = rep (V i) k) :
    S.H U ≤ S.H V + Real.logb 2 (Fintype.card α) *
      ∑ k, ∑ i ∈ S.s with Bad (V i) k, S.w i := by
  classical
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hnat := sample_entropy_le_partition_add_bad_nat (LambertDigits.Foundations.Entropy.probeInNat S)
    U V Bad rep hgood
  simp only [LambertDigits.Foundations.Entropy.probeInNat_H] at hnat
  change S.H U * Real.log 2 ≤ S.H V * Real.log 2 + Real.log (Fintype.card α) *
    ∑ k, ∑ i ∈ S.s with Bad (V i) k, S.w i at hnat
  apply le_of_mul_le_mul_right (a := Real.log 2) _ hlog
  calc
    S.H U * Real.log 2 ≤ S.H V * Real.log 2 + Real.log (Fintype.card α) *
        ∑ k, ∑ i ∈ S.s with Bad (V i) k, S.w i := hnat
    _ = (S.H V + Real.logb 2 (Fintype.card α) *
        ∑ k, ∑ i ∈ S.s with Bad (V i) k, S.w i) * Real.log 2 := by
      rw [Real.logb]
      field_simp

/-- Exact transport of the finite block comparison to measurable finite
observations of an arbitrary probability measure. -/
theorem observationEntropy_le_partition_add_bad
    {X α β κ : Type*} [MeasurableSpace X] [Fintype α] [Nonempty α]
    [Fintype β] [Fintype κ]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    (ν : ProbabilityMeasure X) (U : X → κ → α) (V : X → β)
    (hU : Measurable U) (hV : Measurable V)
    (Bad : β → κ → Prop) (rep : β → κ → α)
    (hgood : ∀ x k, ¬Bad (V x) k → U x k = rep (V x) k) :
    LambertDigits.Pisot.Transfer.probabilityObservationEntropy ν U ≤
      LambertDigits.Pisot.Transfer.probabilityObservationEntropy ν V + Real.logb 2 (Fintype.card α) *
        ∑ k, (ν : Measure X).real {x | Bad (V x) k} := by
  classical
  let F : X → β × (κ → α) := fun x => (V x, U x)
  have hF : Measurable F := hV.prodMk hU
  let S := LambertDigits.Pisot.Transfer.probabilityObservationSample ν F hF
  have hsample_good : ∀ p ∈ S.s, 0 < S.w p → ∀ k,
      ¬Bad p.1 k → p.2 k = rep p.1 k := by
    intro p _ hp k hnot
    have hex : ∃ x, F x = p := by
      by_contra hn
      have he : F ⁻¹' {p} = ∅ := by
        ext x
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false,
          iff_false]
        exact fun hx => hn ⟨x, hx⟩
      have hz : S.w p = 0 := by
        change (ν : Measure X).real (F ⁻¹' {p}) = 0
        rw [he]
        simp
      exact (ne_of_gt hp) hz
    obtain ⟨x, rfl⟩ := hex
    exact hgood x k hnot
  have h := sample_entropy_le_partition_add_bad S Prod.snd Prod.fst Bad rep hsample_good
  have hUeq : S.H Prod.snd = LambertDigits.Pisot.Transfer.probabilityObservationEntropy ν U :=
    LambertDigits.Pisot.Transfer.probabilityObservationSample_H ν F hF Prod.snd
  have hVeq : S.H Prod.fst = LambertDigits.Pisot.Transfer.probabilityObservationEntropy ν V :=
    LambertDigits.Pisot.Transfer.probabilityObservationSample_H ν F hF Prod.fst
  have hmass (k : κ) : (∑ p ∈ S.s with Bad p.1 k, S.w p) =
      (ν : Measure X).real {x | Bad (V x) k} := by
    let B : β × (κ → α) → Bool := fun p => decide (Bad p.1 k)
    have hh := LambertDigits.Pisot.Transfer.probabilityObservationSample_law ν F hF B true
    change S.law B true = (ν : Measure X).real {x | B (F x) = true} at hh
    simpa only [LambertDigits.Averages.Sample.law, B, F, decide_eq_true_eq] using hh
  rw [hUeq, hVeq] at h
  simpa only [hmass] using h

/-- A2 as an abstract finite entropy theorem: if two points in the same
comparison cell have different labels at coordinate `k`, the first point
lies in `E k`. The full block then pays at most the sum of those event
masses times the alphabet entropy. Neither a growing constant per coordinate
nor independence is needed. -/
theorem observationEntropy_le_partition_add_exceptionMass
    {X α β κ : Type*} [MeasurableSpace X] [Fintype α] [Nonempty α]
    [Fintype β] [Fintype κ]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    (ν : ProbabilityMeasure X) (U : X → κ → α) (V : X → β)
    (hU : Measurable U) (hV : Measurable V) (E : κ → Set X)
    (hbad : ∀ x y k, V x = V y → U x k ≠ U y k → x ∈ E k) :
    LambertDigits.Pisot.Transfer.probabilityObservationEntropy ν U ≤
      LambertDigits.Pisot.Transfer.probabilityObservationEntropy ν V + Real.logb 2 (Fintype.card α) *
        ∑ k, (ν : Measure X).real (E k) := by
  classical
  let rep : β → κ → α := fun b k =>
    if h : ∃ x, V x = b then U (Classical.choose h) k else Classical.choice inferInstance
  let Bad : β → κ → Prop := fun b k =>
    ∃ x y, V x = b ∧ V y = b ∧ U x k ≠ U y k
  have hgood (x : X) (k : κ) (hnot : ¬Bad (V x) k) :
      U x k = rep (V x) k := by
    have hex : ∃ y, V y = V x := ⟨x, rfl⟩
    simp only [rep, dif_pos hex]
    by_contra hne
    exact hnot ⟨x, Classical.choose hex, rfl, Classical.choose_spec hex, hne⟩
  have hsub (k : κ) : {x | Bad (V x) k} ⊆ E k := by
    intro x hx
    obtain ⟨y, z, hy, hz, hyz⟩ := hx
    by_cases hxy : U x k = U y k
    · apply hbad x z k hz.symm
      intro hxz
      exact hyz (hxy.symm.trans hxz)
    · exact hbad x y k hy.symm hxy
  have hmass : (∑ k, (ν : Measure X).real {x | Bad (V x) k}) ≤
      ∑ k, (ν : Measure X).real (E k) :=
    sum_le_sum (fun k _ => measureReal_mono (hsub k))
  have hlog : 0 ≤ Real.logb 2 (Fintype.card α) :=
    Real.logb_nonneg one_lt_two (by
      exact_mod_cast (Nat.succ_le_iff.mpr (Fintype.card_pos : 0 < Fintype.card α)))
  exact (observationEntropy_le_partition_add_bad ν U V hU hV Bad rep hgood).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hmass hlog))

end LambertDigits.Entropy

#print axioms LambertDigits.Entropy.sample_entropy_le_partition_add_bad_nat
#print axioms LambertDigits.Entropy.sample_entropy_le_partition_add_bad

#print axioms LambertDigits.Entropy.observationEntropy_le_partition_add_bad
#print axioms LambertDigits.Entropy.observationEntropy_le_partition_add_exceptionMass
