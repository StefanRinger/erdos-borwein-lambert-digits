import LambertDigits.Resonance.ZeroBlocks.Definitions
import LambertDigits.Arithmetic.Model.DivisorDensityPeriodic

/-! # Periodic support approximations and natural density

The periodic counting estimate is supplied separately.  This file supplies
only the elementary limiting argument; the arithmetic construction of the
approximating support predicates is kept separate.
-/

noncomputable section
open Filter Finset
open scoped BigOperators Topology Classical

namespace LambertDigits.Resonance.ZeroBlocks

/-- Proportion of positive integers satisfying a literal predicate. -/
def predicateProportion (P : ℕ → Prop) (N : ℕ) : ℝ :=
  (((Ioc 0 N).filter P).card : ℝ) / N

/-- Exact mean of a predicate over one complete residue period. -/
def predicateResidueDensity (P : ℕ → Prop) (Q : ℕ) : ℝ :=
  (((range Q).filter P).card : ℝ) / Q

theorem predicateResidueDensity_eq_average (P : ℕ → Prop) (Q : ℕ) :
    predicateResidueDensity P Q =
      LambertDigits.Arithmetic.Model.residueAverage Q (fun n => if P n then (1 : ℝ) else 0) := by
  simp only [predicateResidueDensity, LambertDigits.Arithmetic.Model.residueAverage, card_filter,
    Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

/-- The actual positive prefix differs from its periodic mean by at most Q/N. -/
theorem predicateProportion_error_of_periodic (P : ℕ → Prop) {Q : ℕ}
    (hQ : 0 < Q) (hper : ∀ n : ℕ, P (n + Q) ↔ P n)
    {N : ℕ} (hN : 0 < N) :
    |predicateProportion P N - predicateResidueDensity P Q| ≤ (Q : ℝ) / N := by
  have hperiod : ∀ n : ℕ,
      (if P (n + Q) then (1 : ℝ) else 0) = (if P n then (1 : ℝ) else 0) := by
    intro n
    simp only [hper n]
  have he := LambertDigits.Arithmetic.Model.periodic_prefix_error hQ
    (fun n => if P n then (1 : ℝ) else 0) hperiod
    (fun n => by split_ifs <;> norm_num) (fun n => by split_ifs <;> norm_num) N
  have hI : Ioc 0 N = Icc 1 N := by
    ext n
    simp only [mem_Ioc, mem_Icc]
    omega
  have hcard : (((Ioc 0 N).filter P).card : ℝ) =
      ∑ n ∈ Icc 1 N, if P n then (1 : ℝ) else 0 := by
    rw [hI]
    simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have heq : predicateProportion P N - predicateResidueDensity P Q =
      ((((Ioc 0 N).filter P).card : ℝ) -
        (N : ℝ) * predicateResidueDensity P Q) / N := by
    unfold predicateProportion
    field_simp
  rw [heq, abs_div, abs_of_pos hNr]
  apply div_le_div_of_nonneg_right _ hNr.le
  simpa only [hcard, predicateResidueDensity_eq_average] using he

/-- Every periodic support predicate has the literal natural density of its
complete residue block, including the zero residue in that block. -/
theorem predicateProportion_tendsto_of_periodic (P : ℕ → Prop) {Q : ℕ}
    (hQ : 0 < Q) (hper : ∀ n : ℕ, P (n + Q) ↔ P n) :
    Tendsto (predicateProportion P) atTop (𝓝 (predicateResidueDensity P Q)) := by
  have hbound : Tendsto (fun N : ℕ => (Q : ℝ) / N) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul
        (Q : ℝ)
  have hdom : ∀ᶠ N : ℕ in atTop,
      |predicateProportion P N - predicateResidueDensity P Q| ≤ (Q : ℝ) / N := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    exact predicateProportion_error_of_periodic P hQ hper hN
  have hzero := squeeze_zero' (Eventually.of_forall (fun N =>
    abs_nonneg (predicateProportion P N - predicateResidueDensity P Q))) hdom hbound
  apply tendsto_iff_dist_tendsto_zero.mpr
  simpa only [Real.dist_eq] using hzero

/-- A sequence uniformly approximable, up to vanishing limiting errors, by
convergent sequences has the corresponding limit. The small extra η allows
the arithmetic error itself to contain a term tending to zero with N. -/
theorem tendsto_of_approximate_limits
    (f : ℕ → ℝ) (approx : ℕ → ℕ → ℝ) (d e : ℕ → ℝ) {δ : ℝ}
    (hd : Tendsto d atTop (𝓝 δ)) (he : Tendsto e atTop (𝓝 0))
    (happrox : ∀ w : ℕ, Tendsto (approx w) atTop (𝓝 (d w)))
    (hgap : ∀ w : ℕ, ∀ η : ℝ, 0 < η →
      ∀ᶠ N : ℕ in atTop, |f N - approx w N| ≤ e w + η) :
    Tendsto f atTop (𝓝 δ) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hquarter : 0 < ε / 4 := by linarith
  have hdsmall := (Metric.tendsto_nhds.1 hd) (ε / 4) hquarter
  have hesmall := he.eventually (gt_mem_nhds hquarter)
  obtain ⟨w, hdw, hew⟩ := (hdsmall.and hesmall).exists
  have hansmall := (Metric.tendsto_nhds.1 (happrox w)) (ε / 4) hquarter
  filter_upwards [hansmall, hgap w (ε / 4) hquarter] with N han herror
  rw [Real.dist_eq] at hdw han ⊢
  have htriangle₁ := abs_sub_le (f N) (approx w N) δ
  have htriangle₂ := abs_sub_le (approx w N) (d w) δ
  linarith

/-- A genuine natural support limit identifies the representation-independent
lower density. -/
theorem supportDensity_eq_of_tendsto {g : ℕ → ℤ} {δ : ℝ}
    (h : Tendsto (supportProportion g) atTop (𝓝 δ)) :
    supportDensity g = δ := h.liminf_eq

/-- Existence of a natural limit needs only arbitrarily accurate periodic
approximations. It can be established before identifying the Euler product. -/
theorem tendsto_liminf_of_approximate_limits
    (f : ℕ → ℝ) (approx : ℕ → ℕ → ℝ) (d e : ℕ → ℝ)
    (hbelow : IsBoundedUnder (· ≥ ·) atTop f)
    (habove : IsCoboundedUnder (· ≥ ·) atTop f)
    (he : Tendsto e atTop (𝓝 0))
    (happrox : ∀ w : ℕ, Tendsto (approx w) atTop (𝓝 (d w)))
    (hgap : ∀ᶠ w : ℕ in atTop,
      ∀ᶠ N : ℕ in atTop, |f N - approx w N| ≤ e w) :
    Tendsto f atTop (𝓝 (Filter.liminf f atTop)) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hquarter : 0 < ε / 4 := by linarith
  obtain ⟨w, hew, hgapw⟩ :=
    ((he.eventually (gt_mem_nhds hquarter)).and hgap).exists
  have ha := (Metric.tendsto_nhds.1 (happrox w)) (ε / 4) hquarter
  have hband : ∀ᶠ N : ℕ in atTop,
      d w - (e w + ε / 4) < f N ∧ f N < d w + (e w + ε / 4) := by
    filter_upwards [ha, hgapw] with N han herror
    rw [Real.dist_eq] at han
    have ht := abs_sub_le (f N) (approx w N) (d w)
    have habs : |f N - d w| < e w + ε / 4 := by linarith
    rcases abs_lt.mp habs with ⟨hl, hu⟩
    constructor <;> linarith
  have hlower : d w - (e w + ε / 4) ≤ Filter.liminf f atTop :=
    le_liminf_of_le habove (hband.mono (fun _ hn => hn.1.le))
  have hupper : Filter.liminf f atTop ≤ d w + (e w + ε / 4) :=
    liminf_le_of_frequently_le (hband.mono (fun _ hn => hn.2.le)).frequently hbelow
  filter_upwards [hband] with N hn
  rw [Real.dist_eq]
  apply abs_lt.mpr
  constructor <;> linarith

/-- The limit bridge in the support-density lemma, without conflating Euler
convergence with the arithmetic approximation hypotheses. -/
theorem supportDensity_of_approximate_limits
    (g : ℕ → ℤ) (approx : ℕ → ℕ → ℝ) (d e : ℕ → ℝ) {δ : ℝ}
    (hd : Tendsto d atTop (𝓝 δ)) (he : Tendsto e atTop (𝓝 0))
    (happrox : ∀ w : ℕ, Tendsto (approx w) atTop (𝓝 (d w)))
    (hgap : ∀ w : ℕ, ∀ η : ℝ, 0 < η →
      ∀ᶠ N : ℕ in atTop, |supportProportion g N - approx w N| ≤ e w + η) :
    Tendsto (supportProportion g) atTop (𝓝 δ) ∧ supportDensity g = δ := by
  have h := tendsto_of_approximate_limits (supportProportion g) approx d e
    hd he happrox hgap
  exact ⟨h, supportDensity_eq_of_tendsto h⟩

end LambertDigits.Resonance.ZeroBlocks
