import LambertDigits.Additive.NonlinearParameterRatios
import LambertDigits.Arithmetic.Model.ModelAssumptions
import LambertDigits.Sieve.SmallAtomsProof

/-! # Genuine common couplings on the actual nonlinear candidate set -/
noncomputable section
open Filter Finset Real LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport LambertDigits.Sieve.PrimeClasses
open scoped Topology Classical BigOperators
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.Additive.Nonlinear

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the literal
rounded dilation grows more slowly than every positive lambda power. -/
theorem dilationPowerBound {e : ℝ} (he : 0 < e) :
    ∀ᶠ Y : ℝ in atTop, (PaperParameter.D Y : ℝ) ≤ (scale Y)^e := by
  have hi := tendsto_inv_atTop_zero.comp
    (Real.tendsto_sqrt_atTop.comp PaperParameter.nu_tendsto)
  filter_upwards [hi.eventually (ge_mem_nhds he),
    PaperParameter.nu_tendsto.eventually_gt_atTop 0,
    scaleTendsto.eventually_gt_atTop 0] with Y h hnu hlam
  have hs : 0 < Real.sqrt (PaperParameter.nu Y) := Real.sqrt_pos.mpr hnu
  have hh : 1 ≤ e*Real.sqrt (PaperParameter.nu Y) := by
    apply (div_le_iff₀ hs).mp
    simpa only [Function.comp_apply,one_div] using h
  have hroot : Real.sqrt (PaperParameter.nu Y) ≤ e*PaperParameter.nu Y := by
    calc
      _ = 1*Real.sqrt (PaperParameter.nu Y) := by ring
      _ ≤ (e*Real.sqrt (PaperParameter.nu Y))*Real.sqrt (PaperParameter.nu Y) :=
        mul_le_mul_of_nonneg_right hh hs.le
      _ = _ := by rw [mul_assoc,Real.mul_self_sqrt hnu.le]
  calc
    (PaperParameter.D Y : ℝ) ≤ Real.exp (Real.sqrt (PaperParameter.nu Y)) :=
      Nat.floor_le (Real.exp_pos _).le
    _ ≤ Real.exp (e*PaperParameter.nu Y) := Real.exp_le_exp.mpr hroot
    _ = (scale Y)^e := by
      rw [Real.rpow_def_of_pos hlam]
      simp only [scale,PaperParameter.nu,mul_comm]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the literal
padded read length has its stated nonlinear leading power. -/
theorem readLengthPowerRatio {alpha : ℝ} (ha : 0 < alpha) (ha3 : alpha < 3) :
    Tendsto (fun Y : ℝ => (readLength alpha Y+1 : ℕ)/(scale Y)^((3+alpha)/2))
      atTop (𝓝 1) := by
  have hm := ((tendsto_const_nhds (x := (1 : ℝ))).add (marginOverWordLength ha ha3)).mul
    (wordLengthRatio ha)
  simp only [add_zero,one_mul] at hm
  have hi : Tendsto (fun Y : ℝ => 1/(scale Y)^((3+alpha)/2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (scalePowerTendsto (by linarith))
  have h := hm.add hi
  simp only [add_zero] at h
  apply h.congr'
  filter_upwards [(wordLengthTendsto ha).eventually_ge_atTop 1] with Y hL
  have hL0 : (wordLength alpha Y : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hL)
  change (1+(margin alpha Y : ℝ)/wordLength alpha Y)*
      ((wordLength alpha Y : ℝ)/(scale Y)^((3+alpha)/2))+
      1/(scale Y)^((3+alpha)/2)=(readLength alpha Y+1 : ℕ)/(scale Y)^((3+alpha)/2)
  rw [readLength,Nat.cast_add,Nat.cast_add,Nat.cast_one]
  field_simp

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the new
actual candidate set satisfies the genuine sieve cardinality bound. -/
theorem offsetsCardBound {alpha : ℝ} (ha : 0 < alpha) (ha3 : alpha < 3) :
    ∀ᶠ Y : ℝ in atTop, ((offsets alpha Y).card : ℝ) ≤ (scale Y)^3 := by
  let beta := (3+alpha)/2
  let e := (3-beta)/2
  have he : 0 < e := by dsimp [e,beta]; linarith
  have hneg : e+beta-3 < 0 := by dsimp [e,beta]; linarith
  have hdec : Tendsto (fun Y : ℝ => 2*(scale Y)^(e+beta-3)+1/(scale Y)^3)
      atTop (𝓝 0) := by
    have h1 := ((tendsto_rpow_neg_atTop (neg_pos.mpr hneg)).comp scaleTendsto).const_mul 2
    have h2 : Tendsto (fun Y : ℝ => 1/(scale Y)^3) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : (3 : ℕ)≠0)).comp scaleTendsto)
    simpa only [neg_neg,Function.comp_def,mul_zero,add_zero] using h1.add h2
  filter_upwards [dilationPowerBound he,
    (readLengthPowerRatio ha ha3).eventually (ge_mem_nhds (by norm_num : (1 : ℝ)<2)),
    hdec.eventually (ge_mem_nhds (by norm_num : (0 : ℝ)<1)),
    scaleTendsto.eventually_gt_atTop 0] with Y hD hL hdec hY
  have hlen : (readLength alpha Y+1 : ℕ) ≤ 2*(scale Y)^beta :=
    (div_le_iff₀ (Real.rpow_pos_of_pos hY _)).mp hL
  have hbound : ((offsets alpha Y).card : ℝ) ≤ 2*(scale Y)^(e+beta)+1 := by
    have hprod := mul_le_mul hD hlen (Nat.cast_nonneg _) (Real.rpow_nonneg hY.le _)
    rw [offsetsCard,Nat.cast_add,Nat.cast_mul,Nat.cast_one]
    calc
      _ ≤ (scale Y)^e*(2*(scale Y)^beta)+1 := by linarith
      _ = _ := by rw [Real.rpow_add hY]; ring
  have hquot : ((offsets alpha Y).card : ℝ)/(scale Y)^3 ≤ 1 := by
    calc
      _ ≤ (2*(scale Y)^(e+beta)+1)/(scale Y)^3 :=
        div_le_div_of_nonneg_right hbound (by positivity)
      _ = 2*(scale Y)^(e+beta-3)+1/(scale Y)^3 := by
        rw [Real.rpow_sub hY,Real.rpow_ofNat]
        ring
      _ ≤ 1 := hdec
  exact (div_le_iff₀ (pow_pos hY 3)).mp hquot |>.trans_eq (one_mul _)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the actual
new offset diameter obeys the same prime separation requirement. -/
theorem offsetsDiameterBound {alpha : ℝ} (ha : 0 < alpha) (ha3 : alpha < 3) :
    ∀ᶠ Y : ℝ in atTop, ∀t∈offsets alpha Y, ∀u∈offsets alpha Y,
      |(t : ℝ)-u| < (scale Y)^12 := by
  filter_upwards [offsetsCardBound ha ha3,scaleTendsto.eventually_ge_atTop 1]
    with Y hcard hlam t ht u hu
  let L := PaperParameter.D Y*(readLength alpha Y+1)
  have htN : t ≤ L := Nat.le_of_lt_succ (mem_range.mp ht)
  have huN : u ≤ L := Nat.le_of_lt_succ (mem_range.mp hu)
  have htR : (t : ℝ) ≤ L := by exact_mod_cast htN
  have huR : (u : ℝ) ≤ L := by exact_mod_cast huN
  have habs : |(t : ℝ)-u| ≤ (L : ℝ) :=
    abs_le.mpr ⟨by linarith [show (0 : ℝ) ≤ t from Nat.cast_nonneg t],
      by linarith [show (0 : ℝ) ≤ u from Nat.cast_nonneg u]⟩
  have hsize : (L : ℝ)+1 ≤ (scale Y)^3 := by
    simpa only [offsetsCard,Nat.cast_add,Nat.cast_one,L] using hcard
  have hpow : (scale Y)^3 ≤ (scale Y)^12 := pow_le_pow_right₀ hlam (by decide)
  exact habs.trans_lt (by linarith)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), every
actual window prime has exactly the genuine Omega colour one. -/
theorem windowPrime (Y : ℝ) {p : ℕ} (hp : p∈PaperParameter.meanPrimes Y) : p.Prime :=
  Nat.prime_of_mem_primesLE (mem_filter.mp hp).1

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the literal
prime-value bound defining the unchanged one-colour model. -/
theorem windowColorBound (Y : ℝ) : ∀ p∈PaperParameter.meanPrimes Y, omega p ≤ 1 :=
  fun p hp => (LambertDigits.Additive.Model.omega_class.prime p (windowPrime Y hp)).le

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), these are
all genuine complete couplings on the actual nonlinear offset set. -/
abbrev Couplings (alpha Y : ℝ) :=
  ∀ a : Fin (PaperParameter.Q Y), ColorModelCoupling (PaperParameter.N Y) (scale Y)
    (PaperParameter.Q Y) (offsets alpha Y) (PaperParameter.meanPrimes Y)
    (valueColor omega 1 (PaperParameter.meanPrimes Y) (windowColorBound Y)) a

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), actual full
Omega couplings exist in every original class on all sufficiently large scales. -/
theorem couplingExistsEventually {alpha : ℝ} (ha : 0 < alpha) (ha3 : alpha < 3) :
    ∀ᶠ Y : ℝ in atTop, Nonempty (Couplings alpha Y) := by
  obtain ⟨N₀,xi₀,_hN₀,_hxi₀,hmodel⟩ :=
    color_model_lemma26_uniform_of_small_atoms LambertDigits.Sieve.small_atoms_uniform
  filter_upwards [PaperParameter.N_tendsto.eventually_ge_atTop N₀,
    scaleTendsto.eventually_ge_atTop xi₀,
    PaperParameter.eventually_lambda_le_two_log_log_N,
    PaperParameter.eventually_Q_le_N_rpow (1/8) (by norm_num),
    offsetsCardBound ha ha3,offsetsDiameterBound ha ha3,eventually_gt_atTop (0 : ℝ)]
    with Y hN hxi hlog hQ hT hdiam hY
  have he (a : Fin (PaperParameter.Q Y)) : Nonempty
      (ColorModelCoupling (PaperParameter.N Y) (scale Y) (PaperParameter.Q Y)
        (offsets alpha Y) (PaperParameter.meanPrimes Y)
        (valueColor omega 1 (PaperParameter.meanPrimes Y) (windowColorBound Y)) a) :=
    hmodel _ _ hN hxi hlog _ (PaperParameter.Q_pos Y) hQ _ _ hT hdiam
      (fun _ hp => PaperParameter.mean_primes_in_model_window hY hp) _ _ a
  exact ⟨fun a => Classical.choice (he a)⟩

end LambertDigits.Additive.Nonlinear
