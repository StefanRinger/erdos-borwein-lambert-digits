import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.DyadicLongWordNormality

/-!
# Localization of genuine ceiling-dilated entropy

A finite near-endpoint divisor set has mass at least theta/8 under the
stated octave weight floor. Fixed-word scale continuity transfers this
mass to the target scale. The arithmetic ceiling errors are proved in
`CeilingDyadicCount`; no growing-alphabet modulus is used.
-/

open Finset Real Filter
open scoped Topology Classical

namespace LambertDigits.Digits.Foundation.EntropyTransfer

noncomputable section

/-- Divisors sufficiently close to the right endpoint lie in the octave. -/
theorem octave_near_right_subset {D : ℕ} (hD : 1 ≤ D) {θ : ℝ}
    (hθ : 0 < θ) (hθhalf : θ ≤ 1 / 2) :
    Icc ⌈(D : ℝ) / (1 + θ)⌉₊ D ⊆ Ioc (D / 2) D := by
  have hDr : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have hden : 0 < 1 + θ := by linarith
  have hhalf : ((D / 2 : ℕ) : ℝ) ≤ (D : ℝ) / 2 := by
    have hn : D / 2 + D / 2 ≤ D := by omega
    have hr : ((D / 2 : ℕ) : ℝ) + (D / 2 : ℕ) ≤ (D : ℝ) := by exact_mod_cast hn
    linarith
  have hquot : (D : ℝ) / 2 < (D : ℝ) / (1 + θ) := by
    rw [lt_div_iff₀ hden]
    have hmul := mul_le_mul_of_nonneg_left hθhalf hDr.le
    nlinarith
  intro d hd
  obtain ⟨hdlo, hdhi⟩ := mem_Icc.mp hd
  have hdloR : (⌈(D : ℝ) / (1 + θ)⌉₊ : ℝ) ≤ d := by exact_mod_cast hdlo
  have hlt : ((D / 2 : ℕ) : ℝ) < d :=
    hhalf.trans_lt (hquot.trans_le ((Nat.le_ceil _).trans hdloR))
  exact mem_Ioc.mpr ⟨by exact_mod_cast hlt, hdhi⟩

/-- The right-end neighborhood has a positive proportion of all divisors.
The bound is valid even when the neighborhood contains only its endpoint. -/
theorem octave_near_right_card_ge {D : ℕ} (hD : 1 ≤ D) {θ : ℝ}
    (hθ : 0 < θ) (hθhalf : θ ≤ 1 / 2) :
    (D : ℝ) * θ / 2 ≤ ((Icc ⌈(D : ℝ) / (1 + θ)⌉₊ D).card : ℝ) := by
  have hDr : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have hden : 0 < 1 + θ := by linarith
  let q : ℝ := (D : ℝ) / (1 + θ)
  let m : ℕ := ⌈q⌉₊
  have hm : m ≤ D := Nat.ceil_le.mpr (div_le_self hDr.le (by linarith))
  have hcard : ((Icc m D).card : ℝ) = (D : ℝ) + 1 - m := by
    rw [Nat.card_Icc, Nat.cast_sub (show m ≤ D + 1 by omega)]
    norm_num
  have hceil : (m : ℝ) < q + 1 := Nat.ceil_lt_add_one (by dsimp [q]; positivity)
  have hcardlo : (D : ℝ) - q ≤ ((Icc m D).card : ℝ) := by
    rw [hcard]
    linarith
  have hqhalf : (D : ℝ) / 2 ≤ q :=
    div_le_div_of_nonneg_left hDr.le hden (by linarith : 1 + θ ≤ 2)
  have hqmul : q * (1 + θ) = (D : ℝ) := div_mul_cancel₀ _ hden.ne'
  have hmul := mul_le_mul_of_nonneg_right hqhalf hθ.le
  change (D : ℝ) * θ / 2 ≤ ((Icc m D).card : ℝ)
  nlinarith

/-- The minimum individual weight supplies uniform mass near the largest
divisor, independently of the octave size and the selected weights. -/
theorem octave_near_right_weight_mass {D : ℕ} (hD : 1 ≤ D) {θ : ℝ}
    (hθ : 0 < θ) (hθhalf : θ ≤ 1 / 2) (w : ℕ → ℝ)
    (hw : ∀ d ∈ Ioc (D / 2) D, 1 / (4 * (D : ℝ)) ≤ w d) :
    θ / 8 ≤ ∑ d ∈ Icc ⌈(D : ℝ) / (1 + θ)⌉₊ D, w d := by
  have hDr : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have hsub := octave_near_right_subset hD hθ hθhalf
  have hcard := octave_near_right_card_ge hD hθ hθhalf
  calc
    θ / 8 = ((D : ℝ) * θ / 2) * (1 / (4 * (D : ℝ))) := by
      field_simp
      norm_num
    _ ≤ ((Icc ⌈(D : ℝ) / (1 + θ)⌉₊ D).card : ℝ) *
        (1 / (4 * (D : ℝ))) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = ∑ _d ∈ Icc ⌈(D : ℝ) / (1 + θ)⌉₊ D, 1 / (4 * (D : ℝ)) := by simp
    _ ≤ _ := sum_le_sum fun d hd => hw d (hsub hd)

/-- Exact floor scales near the largest divisor stay in a fixed relative neighborhood. -/
theorem floor_scale_near_right {D d M : ℕ} (hD : 1 ≤ D) {θ : ℝ}
    (hθ : 0 < θ) (hθhalf : θ ≤ 1/2)
    (hd : d ∈ Icc ⌈(D : ℝ)/(1+θ)⌉₊ D) :
    M ≤ D*M/d ∧ ((D*M/d : ℕ) : ℝ) ≤ (1+θ)*(M : ℝ) := by
  have hdO := octave_near_right_subset hD hθ hθhalf hd
  have hd0 : 0 < d := lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hdO).1
  have hdD := (mem_Icc.mp hd).2
  have hdm : M*d ≤ D*M := by
    simpa only [Nat.mul_comm] using Nat.mul_le_mul_right M hdD
  have hlo : M ≤ D*M/d := (Nat.le_div_iff_mul_le hd0).mpr hdm
  refine ⟨hlo, ?_⟩
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  have hnear : (D : ℝ)/(1+θ) ≤ d :=
    (Nat.le_ceil _).trans (by exact_mod_cast (mem_Icc.mp hd).1)
  have hDmul : (D : ℝ) ≤ d*(1+θ) := (div_le_iff₀ (by linarith : 0 < 1+θ)).mp hnear
  have hupper : (d : ℝ)*(D*M/d : ℕ) ≤ (D : ℝ)*M := by
    exact_mod_cast Nat.mul_div_le (D*M) d
  have hprod := mul_le_mul_of_nonneg_right hDmul (Nat.cast_nonneg M)
  have hh : (d : ℝ)*(D*M/d : ℕ) ≤ (d : ℝ)*((1+θ)*(M : ℝ)) := by nlinarith
  exact le_of_mul_le_mul_left hh hdR

/-- A fixed-r entropy condition on a finite octave of actual dyadic floor scales.
The octave, its weights and threshold are all chosen before the scale. -/
def HasDyadicOctaveDeficit {B : ℕ} (hB : 0 < B) (x : ℝ) : Prop :=
  ∀ r : ℕ, 0 < r → ∀ ε : ℝ, 0 < ε →
    ∃ D : ℕ, 1 ≤ D ∧ ∃ w : ℕ → ℝ,
      (∀ d ∈ Ioc (D/2) D, 0 ≤ w d) ∧
      (∀ d ∈ Ioc (D/2) D, 1/(4*(D : ℝ)) ≤ w d) ∧
      (∑ d ∈ Ioc (D/2) D, w d = 1) ∧
      ∀ᶠ N : ℕ in atTop,
        (∑ d ∈ Ioc (D/2) D, w d * dyadicWordDeficit hB x r (N/d)) ≤ ε

theorem HasDyadicOctaveDeficit.eventually_deficit_le {B : ℕ}
    (hB : 2 ≤ B) (x : ℝ) (h : HasDyadicOctaveDeficit (by omega : 0 < B) x)
    {r : ℕ} (hr : 0 < r) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M : ℕ in atTop, dyadicWordDeficit (by omega : 0 < B) x r M ≤ ε := by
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
  obtain ⟨D,hD,w,hw0,hwmin,hwsum,havg⟩ := h r hr ((ε/2)*θ/8) (by positivity)
  have hDM : Tendsto (fun M : ℕ => D*M) atTop atTop :=
    Filter.tendsto_atTop_mono (f := id)
      (fun M => by simpa using Nat.mul_le_mul_right M hD) tendsto_id
  have hsubset := octave_near_right_subset hD hθ hθhalf
  have hmass := octave_near_right_weight_mass hD hθ hθhalf w hwmin
  filter_upwards [hDM.eventually havg, eventually_gt_atTop (0 : ℕ)] with M hMavg hM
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
    have hquot :
        dyadicEntropy (orbitWord hB0 r x) (D*M/d) / cap ≤
          dyadicEntropy (orbitWord hB0 r x) M / cap + ε/2 := by
      rw [div_le_iff₀ hcap]
      have hcancel := div_mul_cancel₀ (dyadicEntropy (orbitWord hB0 r x) M) hcap.ne'
      nlinarith
    dsimp only [E,F,dyadicWordDeficit,cap] at hquot ⊢
    linarith
  have htotal : (∑ d ∈ Ioc (D/2) D, w d * F d) ≤ (ε/2)*θ/8 := hMavg
  by_cases hsmall : E ≤ ε/2
  · change E ≤ ε
    linarith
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
    change E ≤ ε
    linarith

theorem HasDyadicOctaveDeficit.isNormal {B : ℕ} (hB : 2 ≤ B) (x : ℝ)
    (h : HasDyadicOctaveDeficit (by omega : 0 < B) x) : BinaryObstruction.IsNormal B x := by
  apply isNormal_of_dyadicWordEntropy (by omega : 0 < B) x
  intro r hr
  apply tendsto_dyadicWordEntropy_of_deficit hB x hr
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [h.eventually_deficit_le hB x hr (ε := ε/2) (by positivity)] with M hM
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (dyadicWordDeficit_nonneg hB x hr M)]
  linarith

/-- Sublinear long words remain sublinear after any fixed positive dilation. -/
theorem tendsto_wordLength_div_floor_scale {d : ℕ} (hd : 0 < d)
    (L : ℕ → ℕ) (hL : Tendsto (fun N => (L N : ℝ)/(N : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun N => (L N : ℝ)/(N/d : ℕ)) atTop (𝓝 0) := by
  have hupper : Tendsto (fun N => 2*(d : ℝ)*((L N : ℝ)/(N : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using hL.const_mul (2*(d : ℝ))
  apply squeeze_zero' (Eventually.of_forall fun N => by positivity) _ hupper
  filter_upwards [eventually_ge_atTop d] with N hN
  have hN0 : 0 < N := hd.trans_le hN
  have hq : 0 < N/d := Nat.div_pos hN hd
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN0
  have hqpos : (0 : ℝ) < (N/d : ℕ) := by exact_mod_cast hq
  have hdecomp := Nat.div_add_mod N d
  have hrem := Nat.mod_lt N hd
  have hdq : d ≤ d*(N/d) := by simpa using Nat.mul_le_mul_left d hq
  have hbound : N ≤ 2*d*(N/d) := by nlinarith
  have hboundR : (N : ℝ) ≤ 2*(d : ℝ)*(N/d : ℕ) := by exact_mod_cast hbound
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ hqpos hNpos).mpr
  nlinarith [mul_le_mul_of_nonneg_left hboundR (Nat.cast_nonneg (L N))]

/-- An analytic long-word input stated only with genuine ceiling samples.
For each accuracy the octave, weights and sublinear word schedule are
fixed before N. No fixed-word entropy, localization or normality is an input. -/
def HasCeilingOctaveLongWordEntropy {B : ℕ} (hB : 0 < B) (x : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ D : ℕ, 1 ≤ D ∧ ∃ w : ℕ → ℝ,
    (∀ d ∈ Ioc (D/2) D, 0 ≤ w d) ∧
    (∀ d ∈ Ioc (D/2) D, 1/(4*(D : ℝ)) ≤ w d) ∧
    (∑ d ∈ Ioc (D/2) D, w d = 1) ∧
    ∃ L : ℕ → ℕ, Tendsto L atTop atTop ∧
      Tendsto (fun N => (L N : ℝ)/(N : ℝ)) atTop (𝓝 0) ∧
      ∀ᶠ N : ℕ in atTop,
        (∑ d ∈ Ioc (D/2) D, w d*ceilingWordDeficit hB x (L N) d N) ≤ ε

/-- The fixed-r reduction is completed before the octave localization. -/
theorem HasCeilingOctaveLongWordEntropy.fixedOctave {B : ℕ} (hB : 2 ≤ B)
    (x : ℝ) (h : HasCeilingOctaveLongWordEntropy (by omega : 0 < B) x) :
    HasDyadicOctaveDeficit (by omega : 0 < B) x := by
  intro r hr ε hε
  have hB0 : 0 < B := by omega
  obtain ⟨δ,hδ,hshort⟩ := exists_delta_ceiling_short_deficit hB x hr (ε := ε/3) (by positivity)
  obtain ⟨D,hD,w,hw0,hwmin,hwsum,L,hL,hscale,havg⟩ := h (ε/3) (by positivity)
  refine ⟨D,hD,w,hw0,hwmin,hwsum,?_⟩
  have hrem : Tendsto (fun N => (r : ℝ)/(L N : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,mul_zero,mul_one_div] using
      (tendsto_one_div_atTop_nhds_zero_nat.comp hL).const_mul (r : ℝ)
  have hgood : ∀ᶠ N : ℕ in atTop, ∀ d ∈ Ioc (D/2) D,
      3*(d : ℝ)/N + 2*(L N : ℝ)/(N/d : ℕ) ≤ δ := by
    apply (Finset.eventually_all _).mpr
    intro d hd
    have hd0 : 0 < d := lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hd).1
    have hfloor := tendsto_wordLength_div_floor_scale hd0 L hscale
    have hfirst : Tendsto (fun N : ℕ => 3*(d : ℝ)/N) atTop (𝓝 0) := by
      simpa only [mul_zero,mul_one_div] using
        tendsto_one_div_atTop_nhds_zero_nat.const_mul (3*(d : ℝ))
    have hsum : Tendsto (fun N => 3*(d : ℝ)/N + 2*(L N : ℝ)/(N/d : ℕ))
        atTop (𝓝 0) := by
      simpa only [mul_div_assoc,mul_zero,add_zero] using hfirst.add (hfloor.const_mul 2)
    exact (hsum.eventually (gt_mem_nhds hδ)).mono fun N hN => hN.le
  filter_upwards [havg,hgood,hL.eventually_ge_atTop r,eventually_ge_atTop D,
    hrem.eventually (gt_mem_nhds (by positivity : (0 : ℝ)<ε/3))]
      with N hN hNscale hrL hDN hremN
  have hpoint (d : ℕ) (hd : d ∈ Ioc (D/2) D) :
      dyadicWordDeficit hB0 x r (N/d) ≤ ceilingWordDeficit hB0 x (L N) d N + 2*ε/3 := by
    have hd0 : 0 < d := lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hd).1
    have hdN : d ≤ N := (mem_Ioc.mp hd).2.trans hDN
    have hh := hshort (L N) d N hrL hd0 hdN (hNscale d hd)
    linarith
  have hs := sum_le_sum fun d (hd : d ∈ Ioc (D/2) D) =>
    mul_le_mul_of_nonneg_left (hpoint d hd) (hw0 d hd)
  have heq : (∑ d ∈ Ioc (D/2) D, w d*(ceilingWordDeficit hB0 x (L N) d N+2*ε/3)) =
      (∑ d ∈ Ioc (D/2) D, w d*ceilingWordDeficit hB0 x (L N) d N)+2*ε/3 := by
    simp only [mul_add,sum_add_distrib,← sum_mul,hwsum,one_mul]
  rw [heq] at hs
  linarith

/-- Completed conditional assembly from true dilated long-word entropy to
ordinary normality. There is no growing-alphabet continuity assumption. -/
theorem HasCeilingOctaveLongWordEntropy.isNormal {B : ℕ} (hB : 2 ≤ B)
    (x : ℝ) (h : HasCeilingOctaveLongWordEntropy (by omega : 0 < B) x) :
    BinaryObstruction.IsNormal B x := (h.fixedOctave hB x).isNormal hB x

end
end LambertDigits.Digits.Foundation.EntropyTransfer
