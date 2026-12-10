import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.CeilingDyadicLocalization

/-!
# Moving octaves of genuine ceiling-dilated long words

This is the endpoint for parameter plans such as D(M)=floor(log log M).
The octave and its weights may vary with every M. The actual sample scale
is N(M)=D(M)*M. The proof uses the uniform short-word comparison
3*d/N + 2*L/floor(N/d) ≤ 3/M + 2*L/M, for every d≤D(M), and a finite
localization statement uniform in D. No fixed-D hypothesis is substituted
for a moving parameter plan.
-/

open Finset Real Filter
open scoped Topology Classical

namespace LambertDigits.Digits.Foundation.EntropyTransfer

noncomputable section

/-- Finite all-D localization. The returned average tolerance is chosen
before D, M, and the weights, and depends only on the fixed short alphabet. -/
theorem exists_uniform_octave_localization {B : ℕ} (hB : 2 ≤ B) (x : ℝ)
    {r : ℕ} (hr : 0 < r) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ D M : ℕ, ∀ w : ℕ → ℝ, 1 ≤ D → 0 < M →
      (∀ d ∈ Ioc (D/2) D, 0 ≤ w d) →
      (∀ d ∈ Ioc (D/2) D, 1/(4*(D : ℝ)) ≤ w d) →
      (∑ d ∈ Ioc (D/2) D, w d * dyadicWordDeficit (by omega : 0 < B) x r (D*M/d)) ≤ η →
      dyadicWordDeficit (by omega : 0 < B) x r M ≤ ε := by
  have hB0 : 0 < B := by omega
  let cap : ℝ := (r : ℝ)*log B
  have hcap : 0 < cap := mul_pos (by exact_mod_cast hr)
    (Real.log_pos (by exact_mod_cast (show 1 < B by omega)))
  obtain ⟨δ,hδ,hcont⟩ := exists_delta_finiteEntropy
    (α := Fin (B^r)) (ε := (ε/2)*cap) (by positivity)
  let θ : ℝ := min (1/2) (δ/3)
  have hθ : 0 < θ := lt_min (by norm_num) (by positivity)
  have hθhalf : θ ≤ 1/2 := min_le_left _ _
  have hθδ : 3*θ ≤ δ := by have hh : θ ≤ δ/3 := min_le_right _ _; linarith
  refine ⟨(ε/2)*θ/8, by positivity, ?_⟩
  intro D M w hD hM hw0 hwmin htotal
  have hsubset := octave_near_right_subset hD hθ hθhalf
  have hmass := octave_near_right_weight_mass hD hθ hθhalf w hwmin
  let F : ℕ → ℝ := fun d => dyadicWordDeficit hB0 x r (D*M/d)
  let E : ℝ := dyadicWordDeficit hB0 x r M
  have hF (d : ℕ) : 0 ≤ F d := dyadicWordDeficit_nonneg hB x hr _
  have hclose (d : ℕ) (hd : d ∈ Icc ⌈(D : ℝ)/(1+θ)⌉₊ D) :
      |dyadicEntropy (orbitWord hB0 r x) (D*M/d) -
        dyadicEntropy (orbitWord hB0 r x) M| ≤ (ε/2)*cap := by
    obtain ⟨hlo,hhi⟩ := floor_scale_near_right hD hθ hθhalf hd
    unfold dyadicEntropy
    apply hcont
    · exact fun a => dyadicLaw_mem_Icc _ _ _
    · exact fun a => dyadicLaw_mem_Icc _ _ _
    · intro a
      have hscale := abs_dyadicLaw_sub_le (orbitWord hB0 r x) a hM hlo
      have hqpos : (0 : ℝ) < (D*M/d : ℕ) := by exact_mod_cast hM.trans_le hlo
      have hloR : (M : ℝ) ≤ (D*M/d : ℕ) := by exact_mod_cast hlo
      have hrel : 3*(((D*M/d : ℕ) : ℝ)-M)/(D*M/d : ℕ) ≤ 3*θ := by
        apply (div_le_iff₀ hqpos).mpr
        have hh := mul_le_mul_of_nonneg_left hloR hθ.le
        nlinarith
      exact hscale.trans (hrel.trans hθδ)
  have hFlower (d : ℕ) (hd : d ∈ Icc ⌈(D : ℝ)/(1+θ)⌉₊ D) : E-ε/2 ≤ F d := by
    have hh := (abs_le.mp (hclose d hd)).2
    have hquot : dyadicEntropy (orbitWord hB0 r x) (D*M/d)/cap ≤
        dyadicEntropy (orbitWord hB0 r x) M/cap + ε/2 := by
      rw [div_le_iff₀ hcap]
      have hcancel := div_mul_cancel₀ (dyadicEntropy (orbitWord hB0 r x) M) hcap.ne'
      nlinarith
    dsimp only [E,F,dyadicWordDeficit,cap] at hquot ⊢
    linarith
  change (∑ d ∈ Ioc (D/2) D, w d*F d) ≤ (ε/2)*θ/8 at htotal
  change E ≤ ε
  by_cases hsmall : E ≤ ε/2
  · linarith
  · have hEpos : 0 ≤ E-ε/2 := by linarith
    have hcost : θ/8*(E-ε/2) ≤ (ε/2)*θ/8 := by
      calc θ/8*(E-ε/2) ≤
          (∑ d ∈ Icc ⌈(D : ℝ)/(1+θ)⌉₊ D, w d)*(E-ε/2) :=
          mul_le_mul_of_nonneg_right hmass hEpos
        _ = ∑ d ∈ Icc ⌈(D : ℝ)/(1+θ)⌉₊ D, w d*(E-ε/2) := by rw [sum_mul]
        _ ≤ ∑ d ∈ Icc ⌈(D : ℝ)/(1+θ)⌉₊ D, w d*F d :=
          sum_le_sum fun d hd => mul_le_mul_of_nonneg_left (hFlower d hd) (hw0 d (hsubset hd))
        _ ≤ ∑ d ∈ Ioc (D/2) D, w d*F d :=
          sum_le_sum_of_subset_of_nonneg hsubset (fun d hd _ => mul_nonneg (hw0 d hd) (hF d))
        _ ≤ _ := htotal
    have hcost' : θ/8*(E-ε/2) ≤ (θ/8)*(ε/2) := by nlinarith [hcost]
    have hh := le_of_mul_le_mul_left hcost' (by positivity : 0 < θ/8)
    linarith

/-- The comparison is uniform over every divisor in a moving octave. -/
theorem moving_ceiling_discrepancy_le {D M d L : ℕ}
    (hD : 1 ≤ D) (hM : 0 < M) (hd : 0 < d) (hdD : d ≤ D) :
    3*(d : ℝ)/(D*M : ℕ) + 2*(L : ℝ)/(D*M/d : ℕ) ≤
      3/(M : ℝ) + 2*(L : ℝ)/M := by
  have hD0 : 0 < D := by omega
  have hN0 : 0 < D*M := Nat.mul_pos hD0 hM
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  have hNR : (0 : ℝ) < (D*M : ℕ) := by exact_mod_cast hN0
  have hq : M ≤ D*M/d := (Nat.le_div_iff_mul_le hd).mpr (by
    simpa only [Nat.mul_comm] using Nat.mul_le_mul_right M hdD)
  have hqR : (M : ℝ) ≤ (D*M/d : ℕ) := by exact_mod_cast hq
  have hdDR : (d : ℝ) ≤ D := by exact_mod_cast hdD
  apply add_le_add
  · apply (div_le_div_iff₀ hNR hMR).mpr
    push_cast
    have hh := mul_le_mul_of_nonneg_right hdDR hMR.le
    nlinarith
  · exact div_le_div_of_nonneg_left (by positivity) hMR hqR

/-- Completed moving-parameter assembly. Both the octave and its weights
may vary with M. The long-word input uses the actual sample (D(M)M,2D(M)M]
and the real ceiling map; no conclusion-like fixed-word input is assumed. -/
theorem isNormal_of_movingCeilingOctaveLongWordEntropy {B : ℕ}
    (hB : 2 ≤ B) (x : ℝ) (D L : ℕ → ℕ) (w : ℕ → ℕ → ℝ)
    (hD : ∀ᶠ M in atTop, 1 ≤ D M)
    (hw0 : ∀ᶠ M in atTop, ∀ d ∈ Ioc (D M/2) (D M), 0 ≤ w M d)
    (hwmin : ∀ᶠ M in atTop, ∀ d ∈ Ioc (D M/2) (D M), 1/(4*(D M : ℝ)) ≤ w M d)
    (hwsum : ∀ᶠ M in atTop, ∑ d ∈ Ioc (D M/2) (D M), w M d = 1)
    (hL : Tendsto L atTop atTop)
    (hscale : Tendsto (fun M => (L M : ℝ)/(M : ℝ)) atTop (𝓝 0))
    (havg : Tendsto (fun M => ∑ d ∈ Ioc (D M/2) (D M),
      w M d * ceilingWordDeficit (by omega : 0 < B) x (L M) d (D M*M))
      atTop (𝓝 0)) : BinaryObstruction.IsNormal B x := by
  have hB0 : 0 < B := by omega
  apply isNormal_of_dyadicWordEntropy hB0 x
  intro r hr
  apply tendsto_dyadicWordEntropy_of_deficit hB x hr
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨η,hη,hlocal⟩ := exists_uniform_octave_localization hB x hr (ε := ε/2) (by positivity)
  obtain ⟨δ,hδ,hshort⟩ := exists_delta_ceiling_short_deficit hB x hr (ε := η/3) (by positivity)
  have hboundary : Tendsto (fun M : ℕ => 3/(M : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero,mul_one_div] using tendsto_one_div_atTop_nhds_zero_nat.const_mul (3:ℝ)
  have hcompare : Tendsto (fun M : ℕ => 3/(M : ℝ)+2*(L M : ℝ)/M) atTop (𝓝 0) := by
    simpa only [mul_div_assoc,mul_zero,add_zero] using hboundary.add (hscale.const_mul 2)
  have hrem : Tendsto (fun M => (r : ℝ)/(L M : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,mul_zero,mul_one_div] using
      (tendsto_one_div_atTop_nhds_zero_nat.comp hL).const_mul (r : ℝ)
  filter_upwards [hD,hw0,hwmin,hwsum,eventually_gt_atTop (0 : ℕ),hL.eventually_ge_atTop r,
    hcompare.eventually (gt_mem_nhds hδ),
    hrem.eventually (gt_mem_nhds (by positivity : (0 : ℝ)<η/3)),
    havg.eventually (gt_mem_nhds (by positivity : (0 : ℝ)<η/3))]
      with M hDM hw0M hwminM hwsumM hM hrL hcompareM hremM havgM
  have hpoint (d : ℕ) (hd : d ∈ Ioc (D M/2) (D M)) :
      dyadicWordDeficit hB0 x r (D M*M/d) ≤
        ceilingWordDeficit hB0 x (L M) d (D M*M) + 2*η/3 := by
    have hd0 : 0 < d := lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hd).1
    have hdD : d ≤ D M := (mem_Ioc.mp hd).2
    have hDN : D M ≤ D M*M := by simpa using Nat.mul_le_mul_left (D M) hM
    have hdisc := moving_ceiling_discrepancy_le (L := L M) hDM hM hd0 hdD
    have hh := hshort (L M) d (D M*M) hrL hd0 (hdD.trans hDN)
      (hdisc.trans hcompareM.le)
    linarith
  have hs := sum_le_sum fun d (hd : d ∈ Ioc (D M/2) (D M)) =>
    mul_le_mul_of_nonneg_left (hpoint d hd) (hw0M d hd)
  have heq :
      (∑ d ∈ Ioc (D M/2) (D M), w M d*
        (ceilingWordDeficit hB0 x (L M) d (D M*M)+2*η/3)) =
      (∑ d ∈ Ioc (D M/2) (D M), w M d*ceilingWordDeficit hB0 x (L M) d (D M*M))+2*η/3 := by
    simp only [mul_add,sum_add_distrib,← sum_mul,hwsumM,one_mul]
  rw [heq] at hs
  have hshortAvg :
      (∑ d ∈ Ioc (D M/2) (D M), w M d*dyadicWordDeficit hB0 x r (D M*M/d)) ≤ η := by
    linarith
  have htarget := hlocal (D M) M (w M) hDM hM hw0M hwminM hshortAvg
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (dyadicWordDeficit_nonneg hB x hr M)]
  linarith

/-- The unweighted average in the printed moving parameter plan. Its actual
uniform octave weights satisfy all normalization and lower-mass conditions
internally; the only entropy premise is the displayed empirical average. -/
theorem isNormal_of_uniform_movingCeilingLongWordEntropy {B : ℕ}
    (hB : 2 ≤ B) (x : ℝ) (D L : ℕ → ℕ)
    (hD : ∀ᶠ M in atTop, 1 ≤ D M)
    (hL : Tendsto L atTop atTop)
    (hscale : Tendsto (fun M => (L M : ℝ)/(M : ℝ)) atTop (𝓝 0))
    (havg : Tendsto (fun M =>
      (∑ d ∈ Ioc (D M/2) (D M),
        ceilingWordDeficit (by omega : 0 < B) x (L M) d (D M*M)) /
          ((Ioc (D M/2) (D M)).card : ℝ)) atTop (𝓝 0)) : BinaryObstruction.IsNormal B x := by
  let w : ℕ → ℕ → ℝ := fun M _ => 1/((Ioc (D M/2) (D M)).card : ℝ)
  have hcard {M : ℕ} (hDM : 1 ≤ D M) :
      0 < (Ioc (D M/2) (D M)).card := by
    rw [Nat.card_Ioc]
    exact Nat.sub_pos_of_lt (Nat.div_lt_self hDM (by norm_num : 1 < 2))
  apply isNormal_of_movingCeilingOctaveLongWordEntropy hB x D L w hD
  · exact Eventually.of_forall fun M d hd => by dsimp [w]; positivity
  · filter_upwards [hD] with M hDM
    intro d hd
    have hcR : (0 : ℝ) < (Ioc (D M/2) (D M)).card := by exact_mod_cast hcard hDM
    have hcD : ((Ioc (D M/2) (D M)).card : ℝ) ≤ D M := by
      exact_mod_cast (show (Ioc (D M/2) (D M)).card ≤ D M by
        rw [Nat.card_Ioc]; exact Nat.sub_le _ _)
    have hDR : (0 : ℝ) ≤ D M := Nat.cast_nonneg _
    exact one_div_le_one_div_of_le hcR (by nlinarith :
      ((Ioc (D M/2) (D M)).card : ℝ) ≤ 4*(D M : ℝ))
  · filter_upwards [hD] with M hDM
    have hc0 : ((Ioc (D M/2) (D M)).card : ℝ) ≠ 0 := by
      exact_mod_cast (hcard hDM).ne'
    simp only [w,sum_const,nsmul_eq_mul,mul_one_div,div_self hc0]
  · exact hL
  · exact hscale
  · convert havg using 1
    funext M
    simp only [w,← mul_sum,div_eq_mul_inv,mul_comm,mul_one,one_mul]

end
end LambertDigits.Digits.Foundation.EntropyTransfer
