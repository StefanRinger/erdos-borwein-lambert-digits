import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.PaperVariance

/-! Literal cube-root truncation, common center, and vanishing AP errors. -/
namespace LambertDigits.Resonance.Geometry.Converse.ExponentialParameters

open Finset Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Resonant
open APMoments APVariance PaperVariance
open scoped Classical Topology
noncomputable section

variable {a : ℕ}

def varianceCut (Y : ℕ) : ℕ := ⌊(N Y : ℝ)^(1/3 : ℝ)⌋₊
def variancePrimes (d : MStarData a) (Y : ℕ) : Finset ℕ :=
  truncatedOutsidePrimes d (D Y) (activePrimeWindow d.P₀ (w Y) (z Y)) (varianceCut Y)
def sigma (d : MStarData a) (Y : ℕ) : ℝ := reciprocalMean (variancePrimes d Y)
def vbar (d : MStarData a) (Y : ℕ) : ℤ := roundedCenter (sigma d Y)

theorem varianceCut_tendsto : Tendsto varianceCut atTop atTop :=
  tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp N_tendsto)

theorem varianceCut_size_eventually : ∀ᶠ Y in atTop, 3*N Y < (varianceCut Y+1)^4 := by
  filter_upwards [varianceCut_tendsto.eventually_ge_atTop 3] with Y hC
  have hr : ((N Y : ℝ)^(1/3 : ℝ))^3 = N Y := by
    rw [← rpow_natCast, ← rpow_mul (Nat.cast_nonneg _)]
    norm_num
  have hf : (N Y : ℝ)^(1/3 : ℝ) < (varianceCut Y : ℝ)+1 := Nat.lt_floor_add_one _
  have hcub := pow_lt_pow_left₀ hf (rpow_nonneg (Nat.cast_nonneg _) _) (by decide : (3:ℕ)≠0)
  rw [hr] at hcub
  have hcubNat : N Y < (varianceCut Y+1)^3 := by exact_mod_cast hcub
  calc
    3*N Y < 3*(varianceCut Y+1)^3 := Nat.mul_lt_mul_of_pos_left hcubNat (by decide)
    _ ≤ (varianceCut Y+1)*(varianceCut Y+1)^3 :=
      Nat.mul_le_mul_right _ (show 3≤varianceCut Y+1 by omega)
    _ = (varianceCut Y+1)^4 := by ring

theorem varianceCut_le_N_eventually : ∀ᶠ Y in atTop, varianceCut Y ≤ N Y := by
  filter_upwards [N_tendsto.eventually_ge_atTop 1] with Y hN
  have hr : (N Y : ℝ)^(1/3 : ℝ) ≤ N Y := by
    calc
      _ ≤ (N Y : ℝ)^(1:ℝ) := rpow_le_rpow_of_exponent_le hN (by norm_num)
      _ = _ := rpow_one _
  have hh := (Nat.floor_le (rpow_nonneg (Nat.cast_nonneg _) (1/3))).trans hr
  exact_mod_cast hh

theorem variancePrimes_card_le (d : MStarData a) (Y : ℕ) :
    (variancePrimes d Y).card ≤ varianceCut Y := by
  have hsub : variancePrimes d Y ⊆ Ioc 0 (varianceCut Y) := by
    intro p hp
    obtain ⟨hprime, hD, hC, _⟩ := (mem_truncatedOutsidePrimes d (D Y)
      (activePrimeWindow d.P₀ (w Y) (z Y)) (varianceCut Y) p).mp hp
    exact mem_Ioc.mpr ⟨hprime.pos,hC⟩
  simpa only [Nat.card_Ioc, Nat.sub_zero] using card_le_card hsub

def varianceBoundary (Y : ℕ) : ℝ := 24*(Q Y : ℝ)*(varianceCut Y : ℝ)^2/N Y

theorem varianceBoundary_tendsto_zero : Tendsto varianceBoundary atTop (𝓝 0) := by
  have hlim := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<5/24)).comp N_tendsto).const_mul 24
  simp only [mul_zero, Function.comp_def] at hlim
  apply squeeze_zero' (Eventually.of_forall fun Y => by unfold varianceBoundary; positivity) _ hlim
  filter_upwards [Q_le_N_rpow_eventually (1/8) (by norm_num),
    N_tendsto.eventually_gt_atTop 0] with Y hQ hN
  have hC : (varianceCut Y : ℝ) ≤ (N Y : ℝ)^(1/3 : ℝ) := Nat.floor_le (by positivity)
  unfold varianceBoundary
  calc
    _ ≤ 24*(N Y : ℝ)^(1/8 : ℝ)*((N Y : ℝ)^(1/3 : ℝ))^2/N Y := by
      gcongr
    _ = 24*(N Y : ℝ)^(-(5/24 : ℝ)) := by
      rw [← rpow_natCast, ← rpow_mul hN.le]
      have he : (N Y : ℝ)^(1/8 : ℝ)*(N Y : ℝ)^((1/3 : ℝ)*(2:ℝ))/N Y =
          (N Y : ℝ)^(-(5/24 : ℝ)) := by
        calc
          _ = (N Y : ℝ)^((1/8 : ℝ)+(1/3 : ℝ)*2)/(N Y : ℝ)^(1:ℝ) := by rw [rpow_add hN,rpow_one]
          _ = (N Y : ℝ)^((1/8 : ℝ)+(1/3 : ℝ)*2-1) := (rpow_sub hN _ _).symm
          _ = _ := by congr 1; norm_num
      calc
        _ = 24*((N Y : ℝ)^(1/8 : ℝ)*(N Y : ℝ)^((1/3 : ℝ)*(2:ℝ))/N Y) := by ring
        _ = _ := by rw [he]

/-- The omitted lower prime window costs only log nu plus a constant. -/
theorem lower_prime_window_sharp_eventually :
    ∃ C : ℝ, 0≤C ∧ ∀ᶠ Y in atTop, primeReciprocalSum (D Y) (w Y) ≤ nu Y+C := by
  obtain ⟨b,hb⟩ := LambertDigits.Arithmetic.Model.exists_tendsto_primeReciprocal_sub_log_log
  let C := |b|+1+log 12
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  have hM := (hb.comp w_cast_tendsto).eventually_le_const (by linarith : b<b+1)
  filter_upwards [hM, w_cast_tendsto.eventually_gt_atTop 1,
    lambda_tendsto.eventually_gt_atTop 0, nu_tendsto.eventually_ge_atTop 1] with Y hm hw hl hn
  have hpre : primeReciprocalSum (D Y) (w Y) ≤
      PrimeGapNormality.Prime.mertensPrimeReciprocalSum (w Y) := by
    simpa only [primeReciprocalSum,one_div] using primeReciprocalSum_le_prefix (D Y) (w Y)
  have hprefix : PrimeGapNormality.Prime.mertensPrimeReciprocalSum (w Y) =
      LambertDigits.Arithmetic.Model.primeReciprocal (w Y : ℝ) := by simp [LambertDigits.Arithmetic.Model.primeReciprocal]
  rw [hprefix] at hpre
  have hlog : log (w Y : ℝ) ≤ 12*nu Y := by
    have hh := log_le_log (by linarith : (0:ℝ)<w Y)
      (Nat.floor_le (by positivity : 0≤lambda Y^12))
    simpa only [log_pow, nu, Nat.cast_ofNat] using hh
  have hn0 : 0<nu Y := by linarith
  have hloglog := log_le_log (log_pos hw) hlog
  rw [log_mul (by norm_num : (12:ℝ)≠0) hn0.ne'] at hloglog
  have hlognu := log_le_self hn0.le
  dsimp [Function.comp_def] at hm
  dsimp [C]
  linarith [le_abs_self b]

/-- A uniform Mertens center bound, with the literal coefficient five. -/
theorem sigma_le_eventually (d : MStarData a) :
    ∃ C : ℝ, 0≤C ∧ ∀ᶠ Y in atTop, sigma d Y ≤ 5*nu Y+C := by
  obtain ⟨C,hC,hlo⟩ := lower_prime_window_sharp_eventually
  refine ⟨C+2, by linarith, ?_⟩
  have hM := (tendsto_natCast_atTop_atTop : Tendsto (fun Y:ℕ=>(Y:ℝ)) atTop atTop).eventually
    LambertDigits.Arithmetic.Model.PaperParameter.eventually_remainder_prime_window_distance
  filter_upwards [hlo,hM,varianceCut_le_N_eventually,eventually_gt_atTop (0:ℕ)]
    with Y hlo hM hcut hY
  let U := variancePrimes d Y
  have hsplit := sum_filter_add_sum_filter_not U (fun p => p≤w Y) (fun p => 1/(p:ℝ))
  have hsublo : U.filter (fun p => p≤w Y) ⊆ middleWindow (D Y) (w Y) := by
    intro p hp
    obtain ⟨hp,hpw⟩ := mem_filter.mp hp
    obtain ⟨hpr,hD,_,_⟩ := (mem_truncatedOutsidePrimes d (D Y)
      (activePrimeWindow d.P₀ (w Y) (z Y)) (varianceCut Y) p).mp hp
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hD,hpw⟩,hpr⟩
  have hsubhi : U.filter (fun p => ¬p≤w Y) ⊆ (3*N Y).primesLE.filter (fun p => z Y<(p:ℝ)) := by
    intro p hp
    obtain ⟨hp,hpw⟩ := mem_filter.mp hp
    obtain ⟨hpr,hD,hC,hact,hnot⟩ := (mem_truncatedOutsidePrimes d (D Y)
      (activePrimeWindow d.P₀ (w Y) (z Y)) (varianceCut Y) p).mp hp
    have hz : ⌊z Y⌋₊<p := by
      by_contra hz
      exact hnot ((mem_activePrimeWindow d.P₀ (w Y) p (z Y)).mpr ⟨hpr,hact,by omega,by omega⟩)
    exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨by omega,hpr⟩,Nat.lt_of_floor_lt hz⟩
  have hmean : sigma d Y ≤ primeReciprocalSum (D Y) (w Y)+
      LambertDigits.Arithmetic.Model.primeWindow (z Y) ((3*N Y:ℕ):ℝ) := by
    change (∑p∈U,1/(p:ℝ))≤_
    rw [← hsplit]
    apply add_le_add
    · exact sum_le_sum_of_subset_of_nonneg hsublo (fun _ _ _ => by positivity)
    · simpa only [LambertDigits.Arithmetic.Model.primeWindow,Nat.floor_natCast,one_div] using
        (sum_le_sum_of_subset_of_nonneg hsubhi (fun _ _ _ => by positivity))
  have hhi := (abs_le.mp hM).2
  rw [z_eq_window_upper hY,Nat.cast_mul,Nat.cast_ofNat,N_cast] at hmean
  change LambertDigits.Arithmetic.Model.primeWindow (LambertDigits.Arithmetic.Model.PaperParameter.windowUpper (Y:ℝ))
    (3*LambertDigits.Arithmetic.Model.PaperParameter.N (Y:ℝ))-4*nu Y≤2 at hhi
  linarith

theorem vbar_error (d : MStarData a) (Y : ℕ) :
    |sigma d Y-(vbar d Y : ℝ)|≤1/2 := roundedCenter_error _

theorem vbar_nonneg (d : MStarData a) (Y : ℕ) : 0≤vbar d Y := by
  apply Int.floor_nonneg.mpr
  have hh := reciprocalMean_nonneg (variancePrimes d Y)
  change 0≤sigma d Y at hh
  linarith

theorem vbar_le_six_nu_eventually (d : MStarData a) :
    ∀ᶠ Y in atTop, (vbar d Y : ℝ)≤6*nu Y := by
  obtain ⟨C,hC,hbound⟩ := sigma_le_eventually d
  filter_upwards [hbound,nu_tendsto.eventually_ge_atTop (C+1)] with Y hs hn
  have he := (abs_le.mp (vbar_error d Y)).1
  linarith

/-- Even the boundary error multiplied by the dilation tends to zero. -/
theorem D_boundary_tendsto_zero :
    Tendsto (fun Y => (D Y : ℝ)*boundary Y) atTop (𝓝 0) := by
  have hlim := ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/4)).tendsto_div_nhds_zero.comp
    N_tendsto).const_mul (16/log 2)
  simp only [mul_zero,Function.comp_def] at hlim
  apply squeeze_zero' (Eventually.of_forall fun Y => by unfold boundary; positivity) _ hlim
  filter_upwards [Q_le_N_rpow_eventually (1/8) (by norm_num),
    N_tendsto.eventually_ge_atTop 3] with Y hQ hN
  have hNnat : 3≤N Y := by exact_mod_cast hN
  have hNpos : (0:ℝ)<N Y := by linarith
  have hD : (D Y:ℝ)≤Q Y := by
    exact_mod_cast Nat.le_of_dvd (Q_pos Y) (dvd_dilationCRTModulus (D_pos Y) le_rfl)
  have hDQ : (D Y:ℝ)*(Q Y:ℝ)≤(N Y:ℝ)^(1/4:ℝ) := by
    calc
      _ ≤ (Q Y:ℝ)*(Q Y:ℝ) := mul_le_mul_of_nonneg_right hD (Nat.cast_nonneg _)
      _ ≤ (N Y:ℝ)^(1/8:ℝ)*(N Y:ℝ)^(1/8:ℝ) := by gcongr
      _ = _ := by rw [← rpow_add hNpos]; congr 1; norm_num
  have hs := boundary_sqrt_le (N Y)
  have hl := boundary_log_le hNnat
  have hpow : (N Y:ℝ)^(1/4:ℝ)*(N Y:ℝ)^(1/2:ℝ)/N Y = 1/(N Y:ℝ)^(1/4:ℝ) := by
    calc
      _ = (N Y:ℝ)^((1/4:ℝ)+(1/2:ℝ))/(N Y:ℝ)^(1:ℝ) := by rw [rpow_add hNpos,rpow_one]
      _ = (N Y:ℝ)^((1/4:ℝ)+(1/2:ℝ)-1) := (rpow_sub hNpos _ _).symm
      _ = (N Y:ℝ)^(-(1/4:ℝ)) := by congr 1; norm_num
      _ = _ := by simp only [rpow_neg hNpos.le,one_div]
  unfold boundary
  calc
    _ = 4*((D Y:ℝ)*(Q Y:ℝ))*(Nat.sqrt (3*N Y):ℝ)*(Nat.log 2 (3*N Y):ℝ)/N Y := by ring
    _ ≤ 4*(N Y:ℝ)^(1/4:ℝ)*(2*(N Y:ℝ)^(1/2:ℝ))*((2/log 2)*log (N Y:ℝ))/N Y := by
      apply div_le_div_of_nonneg_right _ hNpos.le
      gcongr
    _ = (16/log 2)*(log (N Y:ℝ)/(N Y:ℝ)^(1/4:ℝ)) := by
      calc
        _ = (16/log 2)*log (N Y:ℝ)*((N Y:ℝ)^(1/4:ℝ)*(N Y:ℝ)^(1/2:ℝ)/N Y) := by ring
        _ = _ := by rw [hpow]; ring

theorem repeatedMoment_le_two_div_eventually :
    ∀ᶠ Y in atTop, repeatedMomentBound (N Y) (Q Y) (D Y) (3*N Y) ≤ 2/(D Y:ℝ) := by
  filter_upwards [D_boundary_tendsto_zero.eventually_le_const (by norm_num : (0:ℝ)<1)] with Y hb
  have hd : (0:ℝ)<D Y := by exact_mod_cast D_pos Y
  have hb' : boundary Y≤1/(D Y:ℝ) := (le_div_iff₀ hd).mpr (by nlinarith only [hb])
  change 1/(D Y:ℝ)+boundary Y≤_
  calc
    _ ≤ 1/(D Y:ℝ)+1/(D Y:ℝ) := add_le_add le_rfl hb'
    _ = _ := by ring

#print axioms varianceCut_size_eventually
#print axioms varianceBoundary_tendsto_zero
#print axioms sigma_le_eventually

end
end LambertDigits.Resonance.Geometry.Converse.ExponentialParameters
