import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.APSeriesNormality

/-!
# A common exceptional event for genuine ceiling dilations

The event is the literal union over all dilations in `(D/2,D]` of
exceptions evaluated at `ceil(n/d)`. Actual dyadic bounds at `floor(N/d)`
are transferred with the proved `3*d/N` boundary error. At `N=D*M` this
cost is at most `3/M` for each dilation. Uniform AP averaging is applied
once to the common event, so its boundary cost is only `Q/(D*M)`.

The finite tail specialization uses a half threshold. Its complement
therefore gives the strict small-tail inequality needed by the actual
infinite-series word theorem, including equality at the half threshold.
No model probability, entropy assumption, or independence is involved.
-/

namespace LambertDigits.Digits.Foundation.EntropyTransfer

open Finset Real Filter
open scoped Classical Topology
noncomputable section

/-- The genuine union over the actual dilation octave. -/
def commonCeilingEvent (D : ℕ) (E : ℕ → ℕ → Prop) (n : ℕ) : Prop :=
  ∃ d ∈ Ioc (D/2) D, E d (ceilIndex d n)

/-- A single tail function is tested at each actual ceiling index. -/
def commonCeilingTailEvent (tail : ℕ → ℝ) (D : ℕ) (δ : ℝ) (n : ℕ) : Prop :=
  commonCeilingEvent D (fun _ k => δ < tail k) n

/-- A finite union bound for actual dyadic means, including a zero dyad. -/
theorem dyadicMean_indicator_exists_le_sum {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (E : ι → ℕ → Prop) (N : ℕ) :
    dyadicMean N (fun n => if ∃ i ∈ s, E i n then 1 else 0) ≤
      ∑ i ∈ s, dyadicMean N (fun n => if E i n then 1 else 0) := by
  have hpoint (n : ℕ) :
      (if ∃ i ∈ s, E i n then (1 : ℝ) else 0) ≤
        ∑ i ∈ s, if E i n then (1 : ℝ) else 0 := by
    by_cases h : ∃ i ∈ s, E i n
    · rw [if_pos h]
      obtain ⟨i, hi, hE⟩ := h
      calc
        (1 : ℝ) = (if E i n then (1 : ℝ) else 0) := (if_pos hE).symm
        _ ≤ ∑ i ∈ s, if E i n then (1 : ℝ) else 0 :=
          single_le_sum (f := fun j => if E j n then (1 : ℝ) else 0)
            (fun j _ => by split <;> norm_num) hi
    · rw [if_neg h]
      exact sum_nonneg (fun i _ => by split <;> norm_num)
  calc
    dyadicMean N (fun n => if ∃ i ∈ s, E i n then 1 else 0) ≤
        (∑ n ∈ Ioc N (2*N), ∑ i ∈ s, if E i n then (1 : ℝ) else 0)/(N : ℝ) :=
      div_le_div_of_nonneg_right (sum_le_sum (fun n _ => hpoint n)) (Nat.cast_nonneg N)
    _ = ∑ i ∈ s, dyadicMean N (fun n => if E i n then 1 else 0) := by
      rw [sum_comm, sum_div]
      rfl

/-- Every individual dyadic bound is paid with its actual ceiling error. -/
theorem dyadicMean_commonCeilingEvent_le {D N : ℕ} (hDN : D ≤ N)
    (E : ℕ → ℕ → Prop) (u : ℕ → ℝ)
    (hbound : ∀ d ∈ Ioc (D/2) D,
      dyadicMean (N/d) (fun k => if E d k then 1 else 0) ≤ u d) :
    dyadicMean N (fun n => if commonCeilingEvent D E n then 1 else 0) ≤
      ∑ d ∈ Ioc (D/2) D, (u d+3*(d : ℝ)/(N : ℝ)) := by
  have hunion :
      dyadicMean N (fun n => if commonCeilingEvent D E n then 1 else 0) ≤
        ∑ d ∈ Ioc (D/2) D, dyadicMean N (fun n => if E d (ceilIndex d n) then 1 else 0) := by
    have h := dyadicMean_indicator_exists_le_sum (Ioc (D/2) D)
      (fun d n => E d (ceilIndex d n)) N
    convert h using 1
    congr 1
    funext n
    by_cases hn : ∃ d ∈ Ioc (D/2) D, E d (ceilIndex d n)
    · simp only [commonCeilingEvent,if_pos hn]
      exact if_pos hn
    · simp only [commonCeilingEvent,if_neg hn]
      exact if_neg hn
  apply hunion.trans
  apply sum_le_sum
  intro d hd
  have hd0 : 0 < d := by have := (mem_Ioc.mp hd).1; omega
  have hdN : d ≤ N := (mem_Ioc.mp hd).2.trans hDN
  have hc := abs_ceil_dyadicMean_sub_le hd0 hdN
    (fun k => if E d k then (1 : ℝ) else 0)
    (fun _ => by split <;> norm_num) (fun _ => by split <;> norm_num)
  have hupper := (abs_le.mp hc).2
  linarith [hbound d hd]

/-- The true floor scales of every octave dilation lie between M and 2M. -/
theorem octave_floor_scale_bounds {D M d : ℕ} (hM : 0 < M)
    (hd : d ∈ Ioc (D/2) D) : M ≤ D*M/d ∧ D*M/d ≤ 2*M := by
  have hd0 : 0 < d := by have := (mem_Ioc.mp hd).1; omega
  have hdD := (mem_Ioc.mp hd).2
  have hlo : M ≤ D*M/d := (Nat.le_div_iff_mul_le hd0).mpr (by
    simpa only [Nat.mul_comm] using Nat.mul_le_mul_right M hdD)
  have hD2d : D < 2*d := by have := (mem_Ioc.mp hd).1; omega
  have hmul : D*M < (2*M)*d := by
    have h := Nat.mul_lt_mul_of_pos_right hD2d hM
    convert h using 1 <;> ring
  exact ⟨hlo, ((Nat.div_lt_iff_lt_mul hd0).mpr hmul).le⟩

private theorem common_badProbability_nonneg (E : ℕ → ℕ → Prop) (N Q : ℕ) :
    0 ≤ averageAPBadProbability E N Q := by
  apply div_nonneg _ (Nat.cast_nonneg Q)
  exact sum_nonneg fun a _ => Resonant.apMean_nonneg
    (fun n _ => by split <;> norm_num)

/-- The common-event AP boundary term is paid exactly once. -/
theorem averageAPBadProbability_commonCeilingEvent_le {D M Q : ℕ}
    (hD : 1 ≤ D) (hM : 0 < M) (hQ : 0 < Q)
    (E : ℕ → ℕ → Prop) (u : ℝ)
    (hbound : ∀ d ∈ Ioc (D/2) D,
      dyadicMean (D*M/d) (fun k => if E d k then 1 else 0) ≤ u) :
    averageAPBadProbability (fun _ n => commonCeilingEvent D E n) (D*M) Q ≤
      ((Ioc (D/2) D).card : ℝ)*(u+3/(M : ℝ))+(Q : ℝ)/(D*M : ℕ) := by
  have hN : 0 < D*M := Nat.mul_pos hD hM
  have hDN : D ≤ D*M := by simpa using Nat.mul_le_mul_left D hM
  have hdyad := dyadicMean_commonCeilingEvent_le hDN E (fun _ => u) hbound
  have hsum : (∑ d ∈ Ioc (D/2) D, (u+3*(d : ℝ)/(D*M : ℕ))) ≤
      ((Ioc (D/2) D).card : ℝ)*(u+3/(M : ℝ)) := by
    calc
      _ ≤ ∑ _d ∈ Ioc (D/2) D, (u+3/(M : ℝ)) := by
        apply sum_le_sum
        intro d hd
        have hd0 : 0 < d := by have := (mem_Ioc.mp hd).1; omega
        have hc := moving_ceiling_discrepancy_le (L := 0) hD hM hd0 (mem_Ioc.mp hd).2
        have hc' : 3*(d : ℝ)/(D*M : ℕ) ≤ 3/(M : ℝ) := by
          simpa only [Nat.cast_zero,mul_zero,zero_div,add_zero] using hc
        exact add_le_add le_rfl hc'
      _ = _ := by simp only [sum_const,nsmul_eq_mul]
  have hclose := Resonant.dyadicMean_close_uniform_apMean hN hQ
    (fun n => if commonCeilingEvent D E n then (1 : ℝ) else 0)
    (fun _ _ => by split <;> norm_num) (fun _ _ => by split <;> norm_num)
  have heq : (1/(Q : ℝ))*(∑ a ∈ range Q, Resonant.apMean (D*M) Q a
        (fun n => if commonCeilingEvent D E n then (1 : ℝ) else 0)) =
      averageAPBadProbability (fun _ n => commonCeilingEvent D E n) (D*M) Q := by
    unfold averageAPBadProbability
    ring
  rw [heq] at hclose
  have hmix := (abs_le.mp hclose).1
  linarith

/-- Replacing the actual octave size by D uses only nonnegativity of u. -/
theorem averageAPBadProbability_commonCeilingEvent_le_D {D M Q : ℕ}
    (hD : 1 ≤ D) (hM : 0 < M) (hQ : 0 < Q)
    (E : ℕ → ℕ → Prop) (u : ℝ) (hu : 0 ≤ u)
    (hbound : ∀ d ∈ Ioc (D/2) D,
      dyadicMean (D*M/d) (fun k => if E d k then 1 else 0) ≤ u) :
    averageAPBadProbability (fun _ n => commonCeilingEvent D E n) (D*M) Q ≤
      (D : ℝ)*(u+3/(M : ℝ))+(Q : ℝ)/(D*M : ℕ) := by
  apply (averageAPBadProbability_commonCeilingEvent_le hD hM hQ E u hbound).trans
  apply add_le_add _ le_rfl
  apply mul_le_mul_of_nonneg_right _ (add_nonneg hu (by positivity))
  exact_mod_cast (show (Ioc (D/2) D).card ≤ D by rw [Nat.card_Ioc]; omega)

/-- Direct specialization for a literal tail and a uniform floor-scale bound. -/
theorem averageAPBadProbability_commonCeilingTailEvent_le {D M Q : ℕ}
    (hD : 1 ≤ D) (hM : 0 < M) (hQ : 0 < Q)
    (tail : ℕ → ℝ) (δ u : ℝ)
    (hbound : ∀ d ∈ Ioc (D/2) D,
      dyadicMean (D*M/d) (fun k => if δ < tail k then 1 else 0) ≤ u) :
    averageAPBadProbability (fun _ n => commonCeilingTailEvent tail D δ n) (D*M) Q ≤
      ((Ioc (D/2) D).card : ℝ)*(u+3/(M : ℝ))+(Q : ℝ)/(D*M : ℕ) :=
  averageAPBadProbability_commonCeilingEvent_le hD hM hQ (fun _ k => δ < tail k) u hbound

/-- Equality at the threshold is retained in the good event. -/
theorem commonCeilingTailEvent_good {tail : ℕ → ℝ} {D n : ℕ} {δ : ℝ}
    (hgood : ¬commonCeilingTailEvent tail D δ n) (d : ↥(Ioc (D/2) D)) :
    tail (ceilIndex d n) ≤ δ := by
  apply le_of_not_gt
  intro h
  exact hgood ⟨d,d.property,h⟩

/-- A half threshold supplies the strict bound required by the true word bridge. -/
theorem commonCeilingHalfTailEvent_good {tail : ℕ → ℝ} {B D L n : ℕ}
    (hB : 0 < B)
    (hgood : ¬commonCeilingTailEvent tail D (1/(2*(B : ℝ)^L)) n)
    (d : ↥(Ioc (D/2) D)) : tail (ceilIndex d n) < 1/(B : ℝ)^L := by
  apply (commonCeilingTailEvent_good hgood d).trans_lt
  have hp : (0 : ℝ) < (B : ℝ)^L := pow_pos (by exact_mod_cast hB) L
  exact one_div_lt_one_div_of_lt hp (by nlinarith)

/-- All-scale common exceptional mass from the actual numerical union budget. -/
theorem averageAPBadProbability_commonCeilingEvent_tendsto_zero
    (D Q : ℕ → ℕ) (E : ℕ → ℕ → ℕ → Prop) (u : ℕ → ℝ)
    (hD : ∀ᶠ M in atTop, 1 ≤ D M) (hQ : ∀ᶠ M in atTop, 0 < Q M)
    (hu : ∀ᶠ M in atTop, 0 ≤ u M)
    (hbound : ∀ᶠ M in atTop, ∀ d ∈ Ioc (D M/2) (D M),
      dyadicMean (D M*M/d) (fun k => if E M d k then 1 else 0) ≤ u M)
    (hbudget : Tendsto (fun M =>
      (D M : ℝ)*(u M+3/(M : ℝ))+(Q M : ℝ)/(D M*M : ℕ)) atTop (𝓝 0)) :
    Tendsto (fun M => averageAPBadProbability
      (fun _ n => commonCeilingEvent (D M) (E M) n) (D M*M) (Q M)) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall fun M => common_badProbability_nonneg _ _ _) _ hbudget
  filter_upwards [hD,hQ,hu,hbound,eventually_gt_atTop (0 : ℕ)] with M hDM hQM huM hbM hM
  exact averageAPBadProbability_commonCeilingEvent_le_D hDM hM hQM (E M) (u M) huM hbM

end
end LambertDigits.Digits.Foundation.EntropyTransfer
