import LambertDigits.Rates.Pisot.TorusRealTransfer
import LambertDigits.Rates.ComplexDyadicTransfer

/-! Uniform ordinary-prefix transfer for actual complex Pisot torus tests. -/
noncomputable section
open Filter Finset Real LambertDigits.Averages LambertDigits.Rates.Parry
open scoped Classical Topology
namespace LambertDigits.Rates.Pisot

/-- The actual two-component Lipschitz rate transfers to ordinary prefixes
with the same constant and the literal `5/sqrt N` endpoint remainder. -/
theorem prefix_complex_torus_rate_of_real {ι : Type*}
    (f : ι→ℕ→ℂ) (reference : ι→ℂ) (L : ι→ℝ)
    (hf : ∀ i n,‖f i n‖≤1) (hc : ∀ i,‖reference i‖≤1) (hL : ∀ i,0≤L i)
    {P : Set ℕ} (hP : LambertDigits.Normality.Divergence.ActivePrimeDivergence P) {C : ℝ} (hC : 0≤C)
    (hlocal : ∀ᶠ Y:ℝ in atTop,∀ hY:2≤Y,∀ i,
      ‖(dyadicSample Y (by linarith)).complexMean (f i)-reference i‖≤
        C*(L i/log (LambertDigits.Normality.Divergence.activeMass P Y)+pisotWordRate (log (LambertDigits.Normality.Divergence.activeMass P Y)))) :
    ∀ᶠ N:ℕ in atTop,∀ i,
      ‖(∑ m∈range N,f i m)/(N:ℂ)-reference i‖≤
        C*(L i/prefixNu P N+pisotWordRate (prefixNu P N))+5/sqrt N := by
  obtain ⟨Y₀,hY₀⟩:=eventually_atTop.mp hlocal
  have hsqrt : Tendsto (fun n:ℕ=>sqrt (n:ℝ)) atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (pisotWordRate_prefix_comparison_eventually hP),
    tendsto_natCast_atTop_atTop.eventually all_activeMass_sqrt_loss_eventually,
    hsqrt.eventually_ge_atTop (max 2 Y₀),eventually_ge_atTop (4:ℕ)] with N hm hmass hN₀ hN
  intro i
  have hν1 : 1≤prefixNu P N :=
    (one_le_exp (div_nonneg (by norm_num) budgetExponent_pos.le)).trans hm.1
  have hνpos : 0<prefixNu P N:=lt_of_lt_of_le zero_lt_one hν1
  apply finite_complex_range_sqrt (f i) (hf i) hN (hc i)
    (mul_nonneg hC (add_nonneg (div_nonneg (hL i) hνpos.le) (pisotWordRate_nonneg hν1)))
  intro Y hY hYN
  have hY2 : 2≤Y:=(le_max_left _ _).trans (hN₀.trans hY)
  have hYbase : Y₀≤Y:=(le_max_right _ _).trans (hN₀.trans hY)
  have hh:=hY₀ Y hYbase hY2 i
  rw [dyadic_complexMean_eq] at hh
  have hpos : 0<LambertDigits.Normality.Divergence.activeMass P N-1 := by
    linarith [LambertDigits.Normality.Divergence.activeMass_ge_two P N]
  have hlog : prefixNu P N≤log (LambertDigits.Normality.Divergence.activeMass P Y) :=
    log_le_log hpos (hmass P Y hY hYN).1
  have hdiv:=div_le_div_of_nonneg_left (hL i) hνpos hlog
  exact hh.trans (mul_le_mul_of_nonneg_left (add_le_add hdiv (hm.2 Y hY hYN)) hC)

#print axioms prefix_complex_torus_rate_of_real
end LambertDigits.Rates.Pisot
