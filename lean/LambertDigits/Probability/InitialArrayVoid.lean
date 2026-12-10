import LambertDigits.Probability.InitialVoid
import LambertDigits.Probability.ArrayBounds

/-!
Array limit formulations on arbitrary measurable initial spaces.
For each array the cell and site counts remain finite; the initial spaces may vary.
As in the finite-S case: first n→∞ at fixed B, then B→∞.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open scoped BigOperators Classical Topology
open Filter Finset Asymptotics MeasureTheory
namespace LambertDigits.Probability
namespace MeasurableReadField
variable {Ω : Type*} [MeasurableSpace Ω] {J k : ℕ} (F : MeasurableReadField Ω J k)
  (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem empty_mean_mem_icc (hJ : 0 < J) : F.emptyMean μ ∈ Set.Icc (0 : ℝ) 1 := by
  have h := event_mass_mem_icc (F.initialPLaw μ hJ).nonneg
    (F.initialPLaw μ hJ).sum_eq_one (initialEmptyEvent J k)
  rwa [F.initial_p_empty] at h

theorem b_mean_nonneg : 0 ≤ F.bMean μ :=
  integral_nonneg (fun s => (F.field s).b_nonneg)

theorem b_mean_le_incidence {I c mStar : ℕ} {m : Ω → Fin k → ℕ}
    (G : ∀ s, Geometry (F.field s) I c mStar (fun _ => m s)) :
    F.bMean μ ≤ (I : ℝ) / J := by
  have h := integral_mono (F.b_integrable μ) (integrable_const ((I : ℝ) / J))
    (fun s => (F.field s).b_le_incidence (G s))
  simpa only [integral_const, probReal_univ, one_smul, bMean] using h

/-- The free cost majorant is introduced only after the initial average. -/
theorem void_with_cost_majorant {I c mStar : ℕ} {m : Ω → Fin k → ℕ}
    (G : ∀ s, Geometry (F.field s) I c mStar (fun _ => m s))
    (hK : Integrable (fun s => (F.field s).K ()) μ) (hJ : 0 < J)
    {B kap : ℝ} (hB : 4 < B)
    (hkap : F.kappaVMean μ I c B (F.s2Mean μ) ≤ kap)
    (halpha : 1 / 2 ≤ 1 - kap / Real.log B - 8 * B * F.s2Mean μ / J) :
    Real.exp (-(kap + binaryEntropy (1 - kap / Real.log B - 8 * B * F.s2Mean μ / J)) /
      (1 - kap / Real.log B - 8 * B * F.s2Mean μ / J)) ≤ F.emptyMean μ := by
  have hB1 : 1 < B := by linarith
  have hmean : F.costMean μ B ≤ kap :=
    (F.cost_mean_le μ G hK hJ hB1.le le_rfl).trans hkap
  have hcost := (F.initial_kl_le μ hJ hB1.le).trans hmean
  have hmass := F.empty_q_mean_lower_bound μ hJ hB1
  have hdiv := div_le_div_of_nonneg_right hmean (Real.log_pos hB1).le
  have hD : 1 - kap / Real.log B - 8 * B * F.s2Mean μ / J ≤
      ∑ u ∈ initialEmptyEvent J k, (F.initialQLaw μ B hJ).mass u := by
    rw [F.initial_q_empty]
    linarith
  have h := void_lower_of_kl (F.initialQLaw μ B hJ).nonneg
    (F.initialPLaw μ hJ).nonneg (F.initialQLaw μ B hJ).sum_eq_one
    (F.initialPLaw μ hJ).sum_eq_one (F.initial_q_ll_p μ B hJ)
    (initialEmptyEvent J k) hcost halpha hD
  rwa [F.initial_p_empty] at h
end MeasurableReadField

/-- The cost majorant from the limsup upper bound, still on the original array. -/
def initialArrayKappa {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {J k : ℕ → ℕ}
    (F : ∀ n, MeasurableReadField (Ω n) (J n) (k n))
    (μ : ∀ n, MeasureTheory.Measure (Ω n)) [∀ n, MeasureTheory.IsProbabilityMeasure (μ n)] (I c : ℕ → ℕ)
    (B lam : ℝ) (n : ℕ) : ℝ :=
  max lam ((F n).bMean (μ n)) + (F n).deltaVMean (μ n) (I n) (c n) B + 4 * B * ((F n).s2Mean (μ n)) / J n

def initialArrayAlpha {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {J k : ℕ → ℕ}
    (F : ∀ n, MeasurableReadField (Ω n) (J n) (k n))
    (μ : ∀ n, MeasureTheory.Measure (Ω n)) [∀ n, MeasureTheory.IsProbabilityMeasure (μ n)] (I c : ℕ → ℕ)
    (B lam : ℝ) (n : ℕ) : ℝ :=
  1 - initialArrayKappa F μ I c B lam n / Real.log B - 8 * B * ((F n).s2Mean (μ n)) / J n

section Arrays

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {J k I c mStar : ℕ → ℕ}
  (F : ∀ n, MeasurableReadField (Ω n) (J n) (k n))
    (μ : ∀ n, MeasureTheory.Measure (Ω n)) [∀ n, MeasureTheory.IsProbabilityMeasure (μ n)]
  {m : ∀ n, Ω n → Fin (k n) → ℕ}
  (G : ∀ n s, Geometry ((F n).field s) (I n) (c n) (mStar n) (fun _ => m n s))
  (hKint : ∀ n, MeasureTheory.Integrable (fun s => ((F n).field s).K ()) (μ n))
  (hJ : ∀ n, 0 < J n)

include hJ

include G in
/-- The actual mean intensity is eventually bounded because I=O(J). -/
theorem initial_array_b_bounded
    (hI : (fun n => (I n : ℝ)) =O[atTop] (fun n => (J n : ℝ))) :
    IsBoundedUnder (· ≤ ·) atTop (fun n => ((F n).bMean (μ n))) := by
  obtain ⟨C, _, hC⟩ := big_o_quotient_bound
    (fun n => (Nat.cast_pos.mpr (hJ n) : (0 : ℝ) < J n)) hI
  exact ⟨C, hC.mono (fun n hn => ((F n).b_mean_le_incidence (μ n) (G n)).trans hn)⟩

/-- The normalized mixed square root vanishes without an additional relation
between the entropy-error sequence and the square-error sequence. -/
theorem initial_array_root_error_zero
    (hI : (fun n => (I n : ℝ)) =O[atTop] (fun n => (J n : ℝ)))
    (hK : Tendsto (fun n => (c n : ℝ) * ((F n).kMean (μ n)) / J n) atTop (𝓝 0)) :
    Tendsto (fun n => Real.sqrt ((c n : ℝ) * I n * ((F n).kMean (μ n))) / J n)
      atTop (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := big_o_quotient_bound
    (fun n => (Nat.cast_pos.mpr (hJ n) : (0 : ℝ) < J n)) hI
  have hprod : Tendsto (fun n => ((I n : ℝ) / J n) *
      ((c n : ℝ) * ((F n).kMean (μ n)) / J n)) atTop (𝓝 0) :=
    tendsto_bounded_mul_zero
      (fun n => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (fun n => div_nonneg (mul_nonneg (Nat.cast_nonneg _) ((F n).k_mean_nonneg (μ n)))
        (Nat.cast_nonneg _)) ⟨C, hC⟩ hK
  have hs := (Real.continuous_sqrt.tendsto 0).comp hprod
  simp only [Real.sqrt_zero] at hs
  convert hs using 1
  funext n
  rw [show (c n : ℝ) * I n * ((F n).kMean (μ n)) = (I n : ℝ) * ((c n : ℝ) * ((F n).kMean (μ n))) by ring]
  exact sqrt_normalized _ _ _ (Nat.cast_nonneg _)
    (mul_nonneg (Nat.cast_nonneg _) ((F n).k_mean_nonneg (μ n))) (Nat.cast_pos.mpr (hJ n))

/-- The array limit is taken first at an arbitrary fixed B. -/
theorem initial_array_delta_v_zero
    (hI : (fun n => (I n : ℝ)) =O[atTop] (fun n => (J n : ℝ)))
    (hK : Tendsto (fun n => (c n : ℝ) * ((F n).kMean (μ n)) / J n) atTop (𝓝 0))
    (B : ℝ) : Tendsto (fun n => (F n).deltaVMean (μ n) (I n) (c n) B) atTop (𝓝 0) := by
  have hs := initial_array_root_error_zero F μ hJ hI hK
  have ht := (hK.const_mul (2 * B)).add (hs.const_mul (4 * B))
  simp only [mul_zero, add_zero] at ht
  convert ht using 1
  funext n
  unfold MeasurableReadField.deltaVMean
  ring

include G in
/-- At fixed B, the upper cost majorant converges to the limsup bound. -/
theorem initial_array_kappa_tendsto (lam : ℝ)
    (hI : (fun n => (I n : ℝ)) =O[atTop] (fun n => (J n : ℝ)))
    (hK : Tendsto (fun n => (c n : ℝ) * ((F n).kMean (μ n)) / J n) atTop (𝓝 0))
    (hS2 : Tendsto (fun n => ((F n).s2Mean (μ n)) / J n) atTop (𝓝 0))
    (hb : limsup (fun n => ((F n).bMean (μ n))) atTop ≤ lam) (B : ℝ) :
    Tendsto (initialArrayKappa F μ I c B lam) atTop (𝓝 lam) := by
  have hm := tendsto_max_of_limsup (initial_array_b_bounded F μ G hJ hI) hb
  have hd := initial_array_delta_v_zero F μ hJ hI hK B
  have hs := hS2.const_mul (4 * B)
  change Tendsto (fun n => initialArrayKappa F μ I c B lam n) atTop (𝓝 lam)
  simpa only [initialArrayKappa, mul_div_assoc, mul_zero, add_zero] using (hm.add hd).add hs

include G in
theorem initial_array_alpha_tendsto (lam : ℝ)
    (hI : (fun n => (I n : ℝ)) =O[atTop] (fun n => (J n : ℝ)))
    (hK : Tendsto (fun n => (c n : ℝ) * ((F n).kMean (μ n)) / J n) atTop (𝓝 0))
    (hS2 : Tendsto (fun n => ((F n).s2Mean (μ n)) / J n) atTop (𝓝 0))
    (hb : limsup (fun n => ((F n).bMean (μ n))) atTop ≤ lam) (B : ℝ) :
    Tendsto (initialArrayAlpha F μ I c B lam) atTop (𝓝 (1 - lam / Real.log B)) := by
  have hk := initial_array_kappa_tendsto F μ G hJ lam hI hK hS2 hb B
  have hs := hS2.const_mul (8 * B)
  have hOne : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  change Tendsto (fun n => initialArrayAlpha F μ I c B lam n) atTop (𝓝 (1 - lam / Real.log B))
  simpa only [initialArrayAlpha, mul_div_assoc, mul_zero, sub_zero] using
    (hOne.sub (hk.div_const (Real.log B))).sub hs

include G hKint in
/-- The first limit: n tends to infinity while B stays fixed. -/
theorem initial_array_void_fixed_b (lam : ℝ)
    (hI : (fun n => (I n : ℝ)) =O[atTop] (fun n => (J n : ℝ)))
    (hK : Tendsto (fun n => (c n : ℝ) * ((F n).kMean (μ n)) / J n) atTop (𝓝 0))
    (hS2 : Tendsto (fun n => ((F n).s2Mean (μ n)) / J n) atTop (𝓝 0))
    (hb : limsup (fun n => ((F n).bMean (μ n))) atTop ≤ lam)
    (B : ℝ) (hB : 4 < B) (halpha : 1 / 2 < 1 - lam / Real.log B) :
    Real.exp (-(lam + binaryEntropy (1 - lam / Real.log B)) /
      (1 - lam / Real.log B)) ≤ liminf (fun n => ((F n).emptyMean (μ n))) atTop := by
  have hk := initial_array_kappa_tendsto F μ G hJ lam hI hK hS2 hb B
  have ha := initial_array_alpha_tendsto F μ G hJ lam hI hK hS2 hb B
  have hapos : 0 < 1 - lam / Real.log B := by linarith
  have hEnt := (continuous_binary_entropy.tendsto _).comp ha
  have hphi : Tendsto (fun n => Real.exp
      (-(initialArrayKappa F μ I c B lam n + binaryEntropy (initialArrayAlpha F μ I c B lam n)) /
        initialArrayAlpha F μ I c B lam n)) atTop
      (𝓝 (Real.exp (-(lam + binaryEntropy (1 - lam / Real.log B)) /
        (1 - lam / Real.log B)))) :=
    (Real.continuous_exp.tendsto _).comp ((hk.add hEnt).neg.div ha hapos.ne')
  have hmajor (n : ℕ) : (F n).kappaVMean (μ n) (I n) (c n) B ((F n).s2Mean (μ n)) ≤
      initialArrayKappa F μ I c B lam n := by
    dsimp only [MeasurableReadField.kappaVMean, initialArrayKappa]
    have h := le_max_right lam ((F n).bMean (μ n))
    linarith
  have hbound : ∀ᶠ n in atTop,
      Real.exp (-(initialArrayKappa F μ I c B lam n + binaryEntropy (initialArrayAlpha F μ I c B lam n)) /
        initialArrayAlpha F μ I c B lam n) ≤ ((F n).emptyMean (μ n)) := by
    filter_upwards [(tendsto_order.mp ha).1 (1 / 2) halpha] with n hn
    exact (F n).void_with_cost_majorant (μ n) (G n) (hKint n) (hJ n) hB (hmajor n) hn.le
  have hp : ∀ᶠ n : ℕ in atTop, ((F n).emptyMean (μ n)) ≤ 1 :=
    Eventually.of_forall (fun n => ((F n).empty_mean_mem_icc (μ n) (hJ n)).2)
  have hupper := isBoundedUnder_of_eventually_le hp
  have hi := liminf_le_liminf hbound hphi.isBoundedUnder_ge hupper.isCobounded_flip
  rwa [hphi.liminf_eq] at hi

include G hKint in
/-- Proposition, full limsup formulation. The stopping threshold B
is sent to infinity only after the fixed-B array limit.
-/
theorem initial_array_void_liminf (lam : ℝ)
    (hI : (fun n => (I n : ℝ)) =O[atTop] (fun n => (J n : ℝ)))
    (hK : Tendsto (fun n => (c n : ℝ) * ((F n).kMean (μ n)) / J n) atTop (𝓝 0))
    (hS2 : Tendsto (fun n => ((F n).s2Mean (μ n)) / J n) atTop (𝓝 0))
    (hb : limsup (fun n => ((F n).bMean (μ n))) atTop ≤ lam) :
    Real.exp (-lam) ≤ liminf (fun n => ((F n).emptyMean (μ n))) atTop := by
  have hratio : Tendsto (fun B : ℝ => lam / Real.log B) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have ha : Tendsto (fun B : ℝ => 1 - lam / Real.log B) atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hratio
  have hEnt := (continuous_binary_entropy.tendsto 1).comp ha
  have hlam : Tendsto (fun _ : ℝ => lam) atTop (𝓝 lam) := tendsto_const_nhds
  have hphi : Tendsto (fun B : ℝ => Real.exp
      (-(lam + binaryEntropy (1 - lam / Real.log B)) / (1 - lam / Real.log B)))
      atTop (𝓝 (Real.exp (-lam))) := by
    have ht := (Real.continuous_exp.tendsto _).comp
      ((hlam.add hEnt).neg.div ha (by norm_num : (1 : ℝ) ≠ 0))
    simpa only [Function.comp_def, Pi.div_apply, binary_entropy_eq_bin_entropy,
      Real.binEntropy_one, add_zero, div_one] using ht
  apply le_of_tendsto hphi
  filter_upwards [eventually_gt_atTop (4 : ℝ),
    (tendsto_order.mp ha).1 (1 / 2) (by norm_num)] with B hB hsmall
  exact initial_array_void_fixed_b F μ G hKint hJ lam hI hK hS2 hb B hB hsmall

include G hKint in
/-- The convergent mean intensity from Theorem is a special case of the limsup form.
-/
theorem initial_array_void_of_tendsto (lam : ℝ)
    (hI : (fun n => (I n : ℝ)) =O[atTop] (fun n => (J n : ℝ)))
    (hK : Tendsto (fun n => (c n : ℝ) * ((F n).kMean (μ n)) / J n) atTop (𝓝 0))
    (hS2 : Tendsto (fun n => ((F n).s2Mean (μ n)) / J n) atTop (𝓝 0))
    (hb : Tendsto (fun n => ((F n).bMean (μ n))) atTop (𝓝 lam)) :
    Real.exp (-lam) ≤ liminf (fun n => ((F n).emptyMean (μ n))) atTop :=
  initial_array_void_liminf F μ G hKint hJ lam hI hK hS2 hb.limsup_eq.le

include G hKint in
/-- The literal little-o formulation of Proposition; both small
quantities appear as independent hypotheses in the theorem statement.
-/
theorem initial_array_void_liminf_little_o (lam : ℝ)
    (hI : (fun n => (I n : ℝ)) =O[atTop] (fun n => (J n : ℝ)))
    (hK : (fun n => (c n : ℝ) * ((F n).kMean (μ n))) =o[atTop] (fun n => (J n : ℝ)))
    (hS2 : (fun n => ((F n).s2Mean (μ n))) =o[atTop] (fun n => (J n : ℝ)))
    (hb : limsup (fun n => ((F n).bMean (μ n))) atTop ≤ lam) :
    Real.exp (-lam) ≤ liminf (fun n => ((F n).emptyMean (μ n))) atTop := by
  have hne (n : ℕ) : (J n : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (hJ n))
  apply initial_array_void_liminf F μ G hKint hJ lam hI
  · exact (isLittleO_iff_tendsto (fun n hn => False.elim (hne n hn))).mp hK
  · exact (isLittleO_iff_tendsto (fun n hn => False.elim (hne n hn))).mp hS2
  · exact hb

end Arrays

#print axioms initial_array_void_fixed_b
#print axioms initial_array_void_liminf
#print axioms initial_array_void_liminf_little_o

end LambertDigits.Probability
