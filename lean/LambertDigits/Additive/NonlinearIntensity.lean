import LambertDigits.Additive.NonlinearCentralBalance
import LambertDigits.Additive.NonlinearReadLossRates

/-! # The actual nonlinear field has intensity one on every large scale -/
noncomputable section
open Filter Finset LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport
open scoped Classical BigOperators Topology
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.Additive.Nonlinear

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)),
the actual intensity is exactly the original complete-model mean. -/
theorem fieldIntensityEqModel (alpha η Y : ℝ) (K : Couplings alpha Y) :
    (field alpha η Y K).b=
      (∑a : Fin (PaperParameter.Q Y),(PaperParameter.Q Y : ℝ)⁻¹*
        (K a).law.mean (modelTotal alpha η Y a))/cellCount alpha η Y := by
  unfold modelTotal
  simpa only [field,Nat.cast_sum,cellCount] using
    nonlinearIntensityEq (powerValue alpha) (PaperParameter.w Y)
      (PaperParameter.windowUpper Y) (words η Y) (offsets alpha Y)
      (PaperParameter.meanPrimes Y) (windowColorBound Y)
      (margin alpha Y) (wordLength alpha Y) (readLength alpha Y)
      (PaperParameter.Q Y) (PaperParameter.Q_pos Y) K (readMask alpha η Y)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)),
the lower intensity retains both the exact central boundary factor and
all actual original read and simultaneous-Poisson losses. -/
theorem fieldIntensityLowerAtScale {alpha η Y τ : ℝ} (ha : 0≤alpha)
    (hlam : 1≤scale Y) (hnu : 1≤PaperParameter.nu Y)
    (hcap : 2*(PaperParameter.w Y : ℝ)≤scale Y) (K : Couplings alpha Y)
    (htail : ∀a : Fin (PaperParameter.Q Y),
      (K a).law.eventMass (poissonFailure alpha Y)≤τ) :
    (centralIncidenceCount alpha η Y : ℝ)/cellCount alpha η Y-
      readDiscardIntensity alpha η Y-
      ((centralIncidenceCount alpha η Y : ℝ)/cellCount alpha η Y)*τ≤(field alpha η Y K).b := by
  have hc (a : Fin (PaperParameter.Q Y)) :
      (centralIncidenceCount alpha η Y : ℝ)≤(K a).law.mean (modelTotal alpha η Y a)+
        readDiscardSum alpha η Y a+(centralIncidenceCount alpha η Y : ℝ)*τ :=
    (centralMeanBalance ha hlam hnu hcap K a).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (htail a) (Nat.cast_nonneg _)))
  have hQ : (PaperParameter.Q Y : ℝ) ≠ 0 := by exact_mod_cast (PaperParameter.Q_pos Y).ne'
  have hconst (C : ℝ) : (∑a : Fin (PaperParameter.Q Y),(PaperParameter.Q Y : ℝ)⁻¹*C)=C := by
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp
  have hs := sum_le_sum (fun a (_ : a∈(univ : Finset (Fin (PaperParameter.Q Y)))) =>
    mul_le_mul_of_nonneg_left (hc a) (by positivity : 0≤(PaperParameter.Q Y : ℝ)⁻¹))
  simp only [mul_add,sum_add_distrib,hconst] at hs
  have hd := div_le_div_of_nonneg_right hs (Nat.cast_nonneg (cellCount alpha η Y) : (0 : ℝ)≤_)
  rw [add_div,add_div] at hd
  rw [fieldIntensityEqModel]
  unfold readDiscardIntensity readDiscardMean
  have he : ((centralIncidenceCount alpha η Y : ℝ)*τ)/cellCount alpha η Y=
      ((centralIncidenceCount alpha η Y : ℝ)/cellCount alpha η Y)*τ := by ring
  rw [he] at hd
  linarith

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)),
two genuine nonlinear margins fit inside the word at every large scale. -/
theorem centralRangeEventually {alpha : ℝ} (ha : 0<alpha) (ha3 : alpha<3) :
    ∀ᶠ Y : ℝ in atTop,2*margin alpha Y<wordLength alpha Y := by
  filter_upwards [(marginOverWordLength ha ha3).eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ)<1/2)),
    (wordLengthTendsto ha).eventually_ge_atTop 1] with Y hm hL
  have hLp : (0 : ℝ)<wordLength alpha Y := by exact_mod_cast hL
  have h := (div_lt_iff₀ hLp).mp hm
  have hh : (2 : ℝ)*(margin alpha Y : ℝ)<wordLength alpha Y := by linarith
  exact_mod_cast hh

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)),
the exact original central normalization includes the full visible boundary factor. -/
theorem centralRatioEq {alpha η Y : ℝ} (hη : 0<η) (hη1 : η≤1)
    (hr : 2*margin alpha Y<wordLength alpha Y) :
    (centralIncidenceCount alpha η Y : ℝ)/cellCount alpha η Y=
      ((wordLength alpha Y : ℝ)-2*margin alpha Y)/
        ((wordLength alpha Y : ℝ)-margin alpha Y) := by
  have hx : margin alpha Y≤wordLength alpha Y := by omega
  have hxx : margin alpha Y≤wordLength alpha Y-margin alpha Y := by omega
  have hM : ((words η Y).card : ℝ) ≠ 0 := by
    exact_mod_cast (card_pos.mpr (dilations_nonempty (PaperParameter.D_pos Y) hη hη1)).ne'
  have hden : (wordLength alpha Y : ℝ)-margin alpha Y ≠ 0 := by
    have h : (margin alpha Y : ℝ)<wordLength alpha Y := by
      exact_mod_cast (show margin alpha Y<wordLength alpha Y by omega)
    linarith
  rw [centralIncidenceCount,cellCount,Nat.cast_mul,Nat.cast_mul,
    Nat.cast_sub hxx,Nat.cast_sub hx]
  field_simp
  ring

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)),
the exact original central incidence-to-cell ratio tends to one. -/
theorem centralRatioTendsto {alpha η : ℝ} (ha : 0<alpha) (ha3 : alpha<3)
    (hη : 0<η) (hη1 : η≤1) :
    Tendsto (fun Y => (centralIncidenceCount alpha η Y : ℝ)/cellCount alpha η Y)
      atTop (𝓝 1) := by
  have ht := ((tendsto_const_nhds (x := (1 : ℝ))).sub
    ((marginOverWordLength ha ha3).const_mul 2)).div
    ((tendsto_const_nhds (x := (1 : ℝ))).sub (marginOverWordLength ha ha3)) (by norm_num)
  simp only [mul_zero,sub_zero,div_self one_ne_zero] at ht
  apply ht.congr'
  filter_upwards [centralRangeEventually ha ha3] with Y hr
  rw [centralRatioEq hη hη1 hr]
  have he : (wordLength alpha Y : ℝ) ≠ 0 := by exact_mod_cast (show wordLength alpha Y ≠ 0 by omega)
  have hden : (wordLength alpha Y : ℝ)-margin alpha Y ≠ 0 := by
    have h : (margin alpha Y : ℝ)<wordLength alpha Y := by
      exact_mod_cast (show margin alpha Y<wordLength alpha Y by omega)
    linarith
  change (1-2*((margin alpha Y : ℝ)/wordLength alpha Y))/
    (1-(margin alpha Y : ℝ)/wordLength alpha Y)=_
  field_simp

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)),
the fully actual lower-intensity expression tends to one, with all real
read deletions and simultaneous Poisson failures discharged. -/
theorem intensityLowerExpressionTendsto {alpha η : ℝ} (ha : 0<alpha) (ha3 : alpha<3)
    (hη : 0<η) (hηhalf : η≤1/2) :
    Tendsto (fun Y => (centralIncidenceCount alpha η Y : ℝ)/cellCount alpha η Y-
      readDiscardIntensity alpha η Y-
      ((centralIncidenceCount alpha η Y : ℝ)/cellCount alpha η Y)*poissonFailureRate alpha Y)
      atTop (𝓝 1) := by
  have hc := centralRatioTendsto ha ha3 hη (show η≤1 by linarith)
  simpa only [sub_zero,mul_zero] using
    (hc.sub (readDiscardIntensityTendsto ha ha3 hη hηhalf)).sub
      (hc.mul (poissonFailureRateTendsto ha ha3))

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)),
the true nonlinear field intensity tends uniformly to one over every
complete original coupling, with no moment or model assumption left. -/
theorem fieldIntensityEventually {alpha η : ℝ} (ha : 0<alpha) (ha3 : alpha<3)
    (hη : 0<η) (hηhalf : η≤1/2) (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ Y : ℝ in atTop,∀ K : Couplings alpha Y,|(field alpha η Y K).b-1|≤ε := by
  filter_upwards [(intensityLowerExpressionTendsto ha ha3 hη hηhalf).eventually
      (le_mem_nhds (by linarith : 1-ε<(1 : ℝ))),
    fieldIntensityUpperEventually ha ha3 hη hηhalf hε,
    atomParametersEventually,PaperParameter.nu_tendsto.eventually_ge_atTop 1,
    poissonFailureMassEventually alpha] with Y hlo hup hp hn ht K
  have hl := fieldIntensityLowerAtScale (η := η) ha.le (by linarith [hp.1]) hn hp.2.2.2 K (ht K)
  exact abs_le.mpr ⟨by linarith,by linarith [hup K]⟩

end LambertDigits.Additive.Nonlinear
#print axioms LambertDigits.Additive.Nonlinear.fieldIntensityEventually
