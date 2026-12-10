import LambertDigits.Rates.Pisot.ArithmeticRateScales
import LambertDigits.Rates.RealRate
import LambertDigits.Rates.WordDyadic

/-! # Exact real-scale and ordinary-prefix transfer for the Pisot reference -/
noncomputable section
open Filter Real Finset LambertDigits.Averages LambertDigits.Foundations.Entropy
open scoped Classical Topology BigOperators
namespace LambertDigits.Rates.Pisot

/-- The dyadic prefix estimate applies to any genuine reference mass in `[0,1]`. -/
theorem prefixWordFrequency_bound_of_reference (a : ℕ→ℕ) {N r : ℕ}
    (hN : 1≤N) (w : Fin r→ℕ) {reference ε : ℝ}
    (hreference : 0≤reference ∧ reference≤1) (hε : 0≤ε)
    (hlocal : ∀Y:ℝ,sqrt N≤Y→Y≤N→|wordFrequency a r Y w-reference|≤ε) :
    |prefixWordFrequency a r N w-reference|≤ε+5/sqrt N := by
  have hs : 1≤sqrt (N:ℝ) := (le_sqrt (by norm_num) (Nat.cast_nonneg N)).2 (by exact_mod_cast hN)
  have hh := finite_range_discrepancy_sqrt
    (fun n=>if name a r n=w then (1:ℝ) else 0)
    (by intro n; split_ifs <;> norm_num) (by intro n; split_ifs <;> norm_num)
    hN hreference.1 hreference.2 hε (fun Y hY hYN=>by
      rw [←wordFrequency_eq_indicator_average a r (hs.trans hY) w]
      exact hlocal Y hY hYN)
  simpa only [sum_boole,prefixWordFrequency] using hh

/-- The explicit rate is decreasing at every dyadic subscale used by
ordinary prefixes, after the one-unit active-mass reserve. -/
theorem pisotWordRate_prefix_comparison_eventually {P : Set ℕ}
    (hP : LambertDigits.Normality.Divergence.ActivePrimeDivergence P) :
    ∀ᶠ X:ℝ in atTop,
      exp (2/budgetExponent)≤prefixNu P X ∧
      ∀Y:ℝ,sqrt X≤Y→Y≤X→
        pisotWordRate (log (LambertDigits.Normality.Divergence.activeMass P Y))≤pisotWordRate (prefixNu P X) := by
  filter_upwards [all_activeMass_sqrt_loss_eventually,
    (prefixNu_tendsto hP).eventually_ge_atTop (exp (2/budgetExponent))]
    with X hmass hX
  refine ⟨hX,?_⟩
  intro Y hY hYX
  have ha := (hmass P Y hY hYX).1
  have hpos : 0<LambertDigits.Normality.Divergence.activeMass P X-1 := by
    linarith [LambertDigits.Normality.Divergence.activeMass_ge_two P X]
  have hlog : prefixNu P X≤log (LambertDigits.Normality.Divergence.activeMass P Y) := log_le_log hpos ha
  exact pisotWordRate_antitoneOn hX (hX.trans hlog) hlog

/-- Natural-scale rates give the same actual reference discrepancy at all
real scales, with the exact single-endpoint rounding cost absorbed. -/
theorem real_pisot_rate_of_nat (a : ℕ→ℕ) (reference : ∀r, (Fin r→ℕ)→ℝ)
    {P : Set ℕ} (hP : LambertDigits.Normality.Divergence.ActivePrimeDivergence P) (C : ℝ)
    (hnat : ∀ᶠ n:ℕ in atTop,∀r,0<r→∀w:Fin r→ℕ,
      |wordFrequency a r n w-reference r w|≤C*pisotWordRate (log (LambertDigits.Normality.Divergence.activeMass P n))) :
    ∀ᶠ Y:ℝ in atTop,∀r,0<r→∀w:Fin r→ℕ,
      |wordFrequency a r Y w-reference r w|≤(C+2)*pisotWordRate (log (LambertDigits.Normality.Divergence.activeMass P Y)) := by
  have hmass := tendsto_log_atTop.comp (LambertDigits.Normality.Divergence.activeMass_tendsto_atTop hP)
  filter_upwards [tendsto_nat_floor_atTop.eventually hnat,eventually_ge_atTop (1:ℝ),
    floor_rounding_le_wordRate hP,hmass.eventually_ge_atTop (exp 1)] with Y hY hY1 hround hν
  intro r hr w
  have hh := hY r hr w
  rw [activeMass_natFloor] at hh
  have ht := (abs_sub_le (wordFrequency a r Y w) (wordFrequency a r (⌊Y⌋₊:ℝ) w)
    (reference r w)).trans (add_le_add (wordFrequency_natFloor_abs_le a r hY1 w) hh)
  have hsmall := hround.trans (mul_le_mul_of_nonneg_left (wordRate_le_pisotWordRate hν) (by norm_num))
  exact ht.trans (by nlinarith)

/-- The same reference-law majorant gives the literal start-position
prefix counts, uniformly for all positive word lengths. -/
theorem prefix_pisot_rate_of_real (a : ℕ→ℕ) (reference : ∀r,(Fin r→ℕ)→ℝ)
    (hreference : ∀r w,0≤reference r w ∧ reference r w≤1)
    {P : Set ℕ} (hP : LambertDigits.Normality.Divergence.ActivePrimeDivergence P) {C : ℝ} (hC : 0≤C)
    (hlocal : ∀ᶠ Y:ℝ in atTop,∀r,0<r→∀w:Fin r→ℕ,
      |wordFrequency a r Y w-reference r w|≤C*pisotWordRate (log (LambertDigits.Normality.Divergence.activeMass P Y))) :
    ∀ᶠ N:ℕ in atTop,∀r,0<r→∀w:Fin r→ℕ,
      |prefixWordFrequency a r N w-reference r w|≤C*pisotWordRate (prefixNu P N)+5/sqrt N := by
  obtain ⟨Y₀,hY₀⟩ := eventually_atTop.mp hlocal
  have hsqrt : Tendsto (fun n:ℕ=>sqrt (n:ℝ)) atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (pisotWordRate_prefix_comparison_eventually hP),
    hsqrt.eventually_ge_atTop Y₀,eventually_ge_atTop (1:ℕ)] with N hm hN₀ hN
  intro r hr w
  have hν1 : 1≤prefixNu P N :=
    (one_le_exp (div_nonneg (by norm_num) budgetExponent_pos.le)).trans hm.1
  apply prefixWordFrequency_bound_of_reference a hN w (hreference r w)
    (mul_nonneg hC (pisotWordRate_nonneg hν1))
  intro Y hY hYN
  exact (hY₀ Y (hN₀.trans hY) r hr w).trans
    (mul_le_mul_of_nonneg_left (hm.2 Y hY hYN) hC)

/-- A natural-scale theorem suffices for both displayed forms of the
corrected Pisot rate, with arbitrary genuine reference word masses. -/
theorem real_and_prefix_pisot_rate_of_nat (a : ℕ→ℕ)
    (reference : ∀r,(Fin r→ℕ)→ℝ) (hreference : ∀r w,0≤reference r w ∧ reference r w≤1)
    {P : Set ℕ} (hP : LambertDigits.Normality.Divergence.ActivePrimeDivergence P) {C : ℝ} (hC : 0<C)
    (hnat : ∀ᶠ n:ℕ in atTop,∀r,0<r→∀w:Fin r→ℕ,
      |wordFrequency a r n w-reference r w|≤C*pisotWordRate (log (LambertDigits.Normality.Divergence.activeMass P n))) :
    (∀ᶠ Y:ℝ in atTop,∀r,0<r→∀w:Fin r→ℕ,
      |wordFrequency a r Y w-reference r w|≤(C+2)*pisotWordRate (log (LambertDigits.Normality.Divergence.activeMass P Y))) ∧
    (∀ᶠ N:ℕ in atTop,∀r,0<r→∀w:Fin r→ℕ,
      |prefixWordFrequency a r N w-reference r w|≤(C+2)*pisotWordRate (prefixNu P N)+5/sqrt N) := by
  have hr := real_pisot_rate_of_nat a reference hP C hnat
  exact ⟨hr,prefix_pisot_rate_of_real a reference hreference hP (by linarith) hr⟩

end LambertDigits.Rates.Pisot
#print axioms LambertDigits.Rates.Pisot.real_and_prefix_pisot_rate_of_nat
