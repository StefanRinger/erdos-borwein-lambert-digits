import LambertDigits.Probability.Count

/-! # Incidence accounting weighted by the target

Proposition, equation (3.50): the target weight of a landing
is already fixed by the source label. Sources here may be word-source
incidences `(d,j)`. A read offset serving several words is explicitly
not assigned a single common mark.
-/

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology

namespace LambertDigits.Poisson.Hits

/-- Weighted double counting between target lists and hit counts. -/
theorem weighted_hits_double_counting {J k : ℕ}
    (x : LambertDigits.Probability.path J k) (lam : Fin J → ℝ) :
    (∑ a, lam a * LambertDigits.Probability.N x a) = ∑ i, ∑ a ∈ x i, lam a := by
  simp only [LambertDigits.Probability.N, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp [LambertDigits.Probability.hits, mul_ite]

/-- Special case: every admissible landing of the same source carries
the same predetermined weight. The hypothesis is explicit for each source. -/
theorem weighted_hits_source_label {J k : ℕ}
    (x : LambertDigits.Probability.path J k) (lam : Fin J → ℝ) (gewicht : Fin k → ℝ)
    (hlabel : ∀ i a, a ∈ x i → lam a = gewicht i) :
    (∑ a, lam a * LambertDigits.Probability.N x a) =
      ∑ i, ((x i).card : ℝ) * gewicht i := by
  rw [weighted_hits_double_counting]
  apply sum_congr rfl
  intro i _
  calc
    (∑ a ∈ x i, lam a) = ∑ _a ∈ x i, gewicht i :=
      sum_congr rfl (fun a ha => hlabel i a ha)
    _ = _ := by simp

/-- The exact accounting for the actual path law. No comparison with
reference hit rates replaces the actual first moment. -/
theorem flambda_eq_incidence_mean {S : Type*} [Fintype S] {J k : ℕ}
    (F : LambertDigits.Probability.ReadField S J k) (lam : S → Fin J → ℝ) :
    F.Flambda lam =
      ∑ s, F.π s * LambertDigits.Probability.expectation (F.P s)
        (fun x => ∑ i, ∑ a ∈ x i, lam s a) := by
  unfold LambertDigits.Probability.ReadField.Flambda
  apply sum_congr rfl
  intro s _
  congr 1
  calc
    (∑ a, lam s a * LambertDigits.Probability.expectation (F.P s) (fun x => LambertDigits.Probability.N x a)) =
        LambertDigits.Probability.expectation (F.P s) (fun x => ∑ a, lam s a * LambertDigits.Probability.N x a) := by
      rw [LambertDigits.Probability.expectation_sum]
      simp_rw [LambertDigits.Probability.expectation_const_mul]
    _ = _ := by
      congr 1
      funext x
      exact weighted_hits_double_counting x (lam s)

/-- The hit count of a finite family of source incidences, each of which
lands either nowhere or in exactly one cell. -/
def incidenceHits {ι α : Type*} [Fintype ι]
    (landung : ι → Option α) (a : α) : ℕ :=
  (univ.filter fun i => landung i = some a).card

/-- Weighted accounting for individual source-word incidences. Their
weight is independent of the height taken by the random landing. -/
theorem incidence_hits_weighted_balance {ι α : Type*} [Fintype ι] [Fintype α]
    (landung : ι → Option α) (lam : α → ℝ) (gewicht : ι → ℝ)
    (hlabel : ∀ i a, landung i = some a → lam a = gewicht i) :
    (∑ a, lam a * (incidenceHits landung a : ℝ)) =
      ∑ i, match landung i with | none => 0 | some _ => gewicht i := by
  classical
  have hcount (a : α) : (incidenceHits landung a : ℝ) =
      ∑ i, if landung i = some a then (1 : ℝ) else 0 := by
    simp [incidenceHits]
  simp_rw [hcount, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  cases hi : landung i with
  | none => simp
  | some a =>
      simp [hlabel i a hi]

/-- The expectation of the actual weighted hits remains an expectation
over the original source sample. Source labels depend on i, but not
on the sampled outcome. -/
theorem incidence_hits_weighted_mean {Ω ι α : Type*}
    [Fintype Ω] [Fintype ι] [Fintype α]
    (p : Ω → ℝ) (landung : Ω → ι → Option α)
    (lam : α → ℝ) (gewicht : ι → ℝ)
    (hlabel : ∀ ω i a, landung ω i = some a → lam a = gewicht i) :
    (∑ a, lam a * LambertDigits.Probability.expectation p
      (fun ω => (incidenceHits (landung ω) a : ℝ))) =
      LambertDigits.Probability.expectation p
        (fun ω => ∑ i, match landung ω i with | none => 0 | some _ => gewicht i) := by
  calc
    _ = LambertDigits.Probability.expectation p (fun ω =>
        ∑ a, lam a * (incidenceHits (landung ω) a : ℝ)) := by
      rw [LambertDigits.Probability.expectation_sum]
      simp_rw [LambertDigits.Probability.expectation_const_mul]
    _ = _ := by
      congr 1
      funext ω
      exact incidence_hits_weighted_balance (landung ω) lam gewicht (hlabel ω)

/-- A uniform pointwise error controls the unchanged cardinality average.
No favorable subset is selected. -/
theorem abs_finset_mean_sub_le {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f : ι → ℝ) (a ε : ℝ) (hf : ∀ i ∈ s, |f i - a| ≤ ε) :
    |(∑ i ∈ s, f i) / (s.card : ℝ) - a| ≤ ε := by
  have hc : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  have heq : (∑ i ∈ s, f i) / (s.card : ℝ) - a =
      (∑ i ∈ s, (f i - a)) / (s.card : ℝ) := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
    field_simp
  rw [heq, abs_div, abs_of_pos hc]
  apply (div_le_iff₀ hc).2
  calc
    |∑ i ∈ s, (f i - a)| ≤ ∑ i ∈ s, |f i - a| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ s, ε := sum_le_sum (fun i hi => hf i hi)
    _ = ε * (s.card : ℝ) := by simp [mul_comm]

/-- Uniform convergence over a varying source set passes to its full
cardinality average. The lemma uses the same scale filter. -/
theorem finset_mean_tendsto_uniform {α ι : Type*} (l : Filter α)
    (s : α → Finset ι) (f : α → ι → ℝ) (a : ℝ)
    (hs : ∀ᶠ y in l, (s y).Nonempty)
    (hf : ∀ ε : ℝ, 0 < ε → ∀ᶠ y in l, ∀ i ∈ s y, |f y i - a| < ε) :
    Tendsto (fun y => (∑ i ∈ s y, f y i) / ((s y).card : ℝ)) l (𝓝 a) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  filter_upwards [hs, hf (ε / 2) (half_pos hε)] with y hsy hfy
  rw [Real.dist_eq]
  exact (abs_finset_mean_sub_le (s y) hsy (f y) a (ε / 2)
    (fun i hi => (hfy i hi).le)).trans_lt (half_lt_self hε)

#print axioms weighted_hits_double_counting
#print axioms flambda_eq_incidence_mean
#print axioms incidence_hits_weighted_mean
#print axioms finset_mean_tendsto_uniform

end LambertDigits.Poisson.Hits
