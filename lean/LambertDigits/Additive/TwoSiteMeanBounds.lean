import LambertDigits.Collision.PoissonDifferenceRates

/-! # The actual two-site Poisson mean stays on the outer scale -/
noncomputable section
open Finset Filter Real LambertDigits.Arithmetic.Model LambertDigits.Collision
open scoped Classical BigOperators Topology
namespace LambertDigits.Additive

set_option backward.isDefEq.respectTransparency false

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)),
the actual prime window loses at most the small-prime reciprocal sum. -/
theorem twoSiteMeanSmallPrimeLoss (X u : ℝ) :
    primeReciprocal (meanBound X u) ≤
      ModelImport.mean (twoShiftPrimeWindow X u)+
        ∑p∈(LambertDigits.Collision.P X).primesLE,(p : ℝ)⁻¹ := by
  let S := (⌊meanBound X u⌋₊).primesLE
  have hsub : S.filter (fun p => p≤LambertDigits.Collision.P X) ⊆
      (LambertDigits.Collision.P X).primesLE := by
    intro p hp
    obtain ⟨hpS,hpP⟩ := mem_filter.mp hp
    exact Nat.mem_primesLE.mpr ⟨hpP,(Nat.mem_primesLE.mp hpS).2⟩
  have hsplit : (∑p∈S,(p : ℝ)⁻¹) =
      (∑p∈S.filter (fun p => LambertDigits.Collision.P X<p),(p : ℝ)⁻¹)+
      ∑p∈S.filter (fun p => p≤LambertDigits.Collision.P X),(p : ℝ)⁻¹ := by
    simp only [sum_filter,← sum_add_distrib]
    apply sum_congr rfl
    intro p hp
    by_cases h : LambertDigits.Collision.P X<p <;> simp [h,not_lt.mp]
  have hm : ModelImport.mean (twoShiftPrimeWindow X u)=
      ∑p∈S.filter (fun p => LambertDigits.Collision.P X<p),(p : ℝ)⁻¹ := by
    simp only [ModelImport.mean,twoShiftPrimeWindow,S,meanBound,
      LambertDigits.Collision.P,one_div]
  change (∑p∈S,(p : ℝ)⁻¹)≤_
  rw [hsplit,hm]
  exact add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg
    (f:=fun p : ℕ => (p : ℝ)⁻¹) hsub (fun _ _ _ => by positivity))

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)),
Mertens and the exact fixed outer scale give a uniform lower bound
for the literal two-site prime-window mean. -/
theorem twoSiteMeanEventuallyLower :
    ∀ᶠ X : ℝ in atTop, ∀u∈Set.Icc (sqrt X) X,
      lambda X/2≤ModelImport.mean (twoShiftPrimeWindow X u) := by
  obtain ⟨B,hB⟩ := exists_tendsto_primeReciprocal_sub_log_log
  obtain ⟨V,hV⟩ := eventually_atTop.mp
    (hB.eventually (le_mem_nhds (show B-1<B by linarith)))
  have hlog : Tendsto (fun X => log (lambda X)/lambda X) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp lambda_tendsto
  have hconst : Tendsto (fun X => (1-B-log (1/2 : ℝ))/lambda X) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop lambda_tendsto
  have herror : Tendsto (fun X =>
      (18*log (lambda X)+1-B-log (1/2 : ℝ))/lambda X) atTop (𝓝 0) := by
    convert (hlog.const_mul 18).add hconst using 1
    · funext X; ring
    · norm_num
  filter_upwards [mean_lower_bound_tendsto.eventually_ge_atTop V,
    tendsto_sqrt_atTop.eventually_gt_atTop 1,
    lambda_tendsto.eventually_ge_atTop 1,
    (tendsto_log_atTop.comp lambda_tendsto).eventually_ge_atTop 1,
    herror.eventually (ge_mem_nhds (show (0 : ℝ)<1/2 by norm_num)),
    eventually_gt_atTop (1 : ℝ)] with X hlow hsqrt hlam hnu herr hX
  intro u hu
  have hu1 : 1<u := hsqrt.trans_le hu.1
  have hp := hV (meanBound X u)
    (hlow.trans (mean_lower_bound_le (by linarith) hu.1))
  rw [log_log_mean_bound hu1 (by linarith)] at hp
  have hsmall : (∑p∈(LambertDigits.Collision.P X).primesLE,(p : ℝ)⁻¹)≤14*log (lambda X) :=
    PaperArray.small_prime_reciprocal_le X hlam hnu
  have hll : lambda X+log (1/2 : ℝ)≤log (log u) := by
    have h := log_le_log (log_pos hsqrt)
      (log_le_log (by linarith : 0<sqrt X) hu.1)
    have hs : log (log (sqrt X))=lambda X+log (1/2 : ℝ) := by
      rw [log_sqrt (by linarith : 0≤X),div_eq_mul_inv,
        log_mul (log_pos hX).ne' (by norm_num : (2 : ℝ)⁻¹≠0)]
      simp only [lambda,one_div]
    rwa [hs] at h
  have he := (div_le_iff₀ (show 0<lambda X by linarith)).mp herr
  have hh := twoSiteMeanSmallPrimeLoss X u
  linarith

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)),
both scale bounds hold at one threshold for every inner real scale. -/
theorem twoSiteMeanEventuallyBounds :
    ∀ᶠ X : ℝ in atTop, ∀u∈Set.Icc (sqrt X) X,
      lambda X/2≤ModelImport.mean (twoShiftPrimeWindow X u) ∧
      ModelImport.mean (twoShiftPrimeWindow X u)≤2*lambda X := by
  filter_upwards [twoSiteMeanEventuallyLower,two_shift_mean_uniform_le_two_lambda]
    with X hl hu
  intro u h
  exact ⟨hl u h,hu u h⟩

end LambertDigits.Additive
