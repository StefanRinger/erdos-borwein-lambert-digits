import LambertDigits.Foundations.Canonical.Binary.PoissonFullSupport
import LambertDigits.Foundations.Canonical.Binary.ProxyCircle

/-! # Every actual proxy circle law gives positive mass to every word cylinder -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open MeasureTheory.Measure
open scoped Topology NNReal ENNReal
namespace LambertDigits.Binary
open LambertDigits.Digits.Laws
set_option backward.isDefEq.respectTransparency false

theorem proxyCircleMeasure_isOpenPosMeasure {c r t : ℕ}
    (d : GeneralLocalData (c ^ t)) (hc : 2 ≤ c) (hr : 1 ≤ r) (ht : 1 ≤ t)
    (ψ : ℕ) : IsOpenPosMeasure (proxyCircleMeasure (r := r) d ψ) := by
  have hq : 0 < phasePeriod r t := phasePeriod_pos (r := r) ht
  obtain ⟨f, rate, A, b, hf, hrate, hA, hb, hdata⟩ :=
    exists_geometric_proxy_progression d hc hr ht hq ψ
  apply poissonCircleLaw_isOpenPosMeasure (proxyRate d ψ) (proxyJump (r := r) d)
    (proxy_circle_budget_summable d hc hr ht ψ)
  intro ε hε
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hb0 : (0 : ℝ) < b := by positivity
  have hlim : Tendsto (fun k : ℕ => A / (b : ℝ) ^ k) atTop (𝓝 0) := by
    have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hb0.le)
      (inv_lt_one_of_one_lt₀ hb1)
    simpa only [mul_zero, div_eq_mul_inv, inv_pow] using tendsto_const_nhds.mul hp
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hlim ε hε
  refine ⟨f K, ?_, ?_, ?_⟩
  · rw [(hdata K).1]
    exact hrate
  · rw [(hdata K).2]
    exact div_ne_zero hA (pow_ne_zero K hb0.ne')
  · rw [(hdata K).2]
    simpa only [Real.dist_eq, sub_zero] using hK K le_rfl

theorem circleCylinder_pos_of_isOpenPosMeasure (μ : Measure UnitAddCircle)
    [IsOpenPosMeasure μ] {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    0 < μ (circleCylinder a b) := by
  let U : Set UnitAddCircle := (fun x : ℝ => (x : UnitAddCircle)) '' Set.Ioo a b
  have hU : IsOpen U := QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
  have hne : U.Nonempty := by
    refine ⟨(((a + b) / 2 : ℝ) : UnitAddCircle), ?_⟩
    exact ⟨(a + b) / 2, ⟨by linarith, by linarith⟩, rfl⟩
  have hsub : U ⊆ circleCylinder a b := by
    rintro z ⟨x, hx, rfl⟩
    change circleRep (x : UnitAddCircle) ∈ Set.Ico a b
    rw [circleRep_coe, Int.fract_eq_self.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩]
    exact ⟨hx.1.le, hx.2⟩
  exact (hU.measure_pos μ hne).trans_le (measure_mono hsub)

theorem proxyCircleLaw_word_mass_pos {c r t : ℕ}
    (d : GeneralLocalData (c ^ t)) (hc : 2 ≤ c) (hr : 1 ≤ r) (ht : 1 ≤ t)
    (ψ L v : ℕ) (hv : v < (c ^ r) ^ L) :
    0 < ((proxyCircleLaw (r := r) d ψ
      (circleCylinder ((v : ℝ) / ((c ^ r : ℕ) : ℝ) ^ L)
        (((v : ℝ) + 1) / ((c ^ r : ℕ) : ℝ) ^ L)) : ℝ≥0) : ℝ) := by
  letI := proxyCircleMeasure_isOpenPosMeasure d hc hr ht ψ
  have hB : (0 : ℝ) < (c ^ r : ℕ) := by positivity
  have hden : (0 : ℝ) < ((c ^ r : ℕ) : ℝ) ^ L := pow_pos hB L
  have hlow : (0 : ℝ) ≤ (v : ℝ) / ((c ^ r : ℕ) : ℝ) ^ L := by positivity
  have hgap : (v : ℝ) / ((c ^ r : ℕ) : ℝ) ^ L <
      ((v : ℝ) + 1) / ((c ^ r : ℕ) : ℝ) ^ L :=
    div_lt_div_of_pos_right (by linarith) hden
  have hupp : ((v : ℝ) + 1) / ((c ^ r : ℕ) : ℝ) ^ L ≤ 1 := by
    apply (div_le_one hden).mpr
    exact_mod_cast (by omega : v + 1 ≤ (c ^ r) ^ L)
  have hpos := circleCylinder_pos_of_isOpenPosMeasure
    (proxyCircleMeasure (r := r) d ψ) hlow hgap hupp
  exact ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)

#print axioms proxyCircleMeasure_isOpenPosMeasure
#print axioms proxyCircleLaw_word_mass_pos

end LambertDigits.Binary
