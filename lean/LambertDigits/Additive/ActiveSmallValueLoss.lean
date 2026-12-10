import LambertDigits.Additive.ActiveSmallValue
import LambertDigits.Additive.ActivePhaseFieldParameters

/-! # The actual lower-landing small-value incidence loss -/
noncomputable section
open Filter Finset Real
open scoped Classical Topology BigOperators
namespace LambertDigits.Additive.Active
open LambertDigits.Arithmetic.Model

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), a genuine central source fiber is contained in the actual full positive source fiber. -/
theorem centralPhaseFiberSubsetFull (f : ℕ → ℕ) (g P k : ℕ) (ds : Finset ℕ)
    (x₀ ell L a t : ℕ) (b : Fin g) (hL : ell-x₀ ≤ L) :
    centralPhaseFiber f g P k ds x₀ ell a t b ⊆ shiftIncidences ds L a t := by
  intro dj hdj
  have hf := mem_filter.mp hdj
  have hc := (memCentralPhaseIncidences f g P k ds x₀ ell a b dj.1 dj.2).mp hf.1
  exact mem_filter.mpr ⟨mem_product.mpr ⟨hc.1,mem_Icc.mpr ⟨by omega,hc.2.2.1.trans hL⟩⟩,hf.2⟩

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the actual small-value loss vanishes on the genuine gcd-cap-good class. -/
theorem coloredSmallValueLossEqZero {f w : ℕ → ℕ} (hf : LambertDigits.Additive.Model.additive f) {Csmall : ℕ}
    (hpow : ∀ p v : ℕ, p.Prime → 1 ≤ v → f (p^v) ≤ Csmall*v)
    {C' : ℝ} {g : ℕ} {Y : ℝ} (P k : ℕ) (ds : Finset ℕ) (x₀ ell a t : ℕ) (b : Fin g)
    (hpos : ∀ d ∈ ds, 0 < d) (hdQ : ∀ d ∈ ds, d ∣ modulus w Y)
    (hgood : ¬smallSourceCapFailure w C' g Y a) (ht : t ∈ offsets w C' g Y) :
    coloredSmallValueLoss f g P k (modulus w Y) Csmall (cap w Y) ds x₀ ell a t b = 0 := by
  unfold coloredSmallValueLoss
  apply card_eq_zero.mpr
  apply filter_eq_empty_iff.mpr
  intro dj hdj
  have hfiber := mem_filter.mp hdj
  have hc := (memCentralPhaseIncidences f g P k ds x₀ ell a b dj.1 dj.2).mp hfiber.1
  have hdt : dj.1 ∣ a+t := hfiber.2 ▸ dvd_add_source_shift (hpos dj.1 hc.1)
  have hval := smallSourceValueAtOffset hf hpow hgood ht (hdQ dj.1 hc.1) hdt
  exact not_lt_of_ge hval

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the literal small-value incidence loss is charged only to the actual common gcd-cap exception. -/
theorem coloredSmallValueLossLeCapEvent {f w : ℕ → ℕ} (hf : LambertDigits.Additive.Model.additive f) {Csmall : ℕ}
    (hpow : ∀ p v : ℕ, p.Prime → 1 ≤ v → f (p^v) ≤ Csmall*v)
    {C' : ℝ} {g : ℕ} {Y : ℝ} (P k : ℕ) (ds : Finset ℕ) (x₀ ell L a t : ℕ) (b : Fin g)
    (hL : ell-x₀ ≤ L) (hpos : ∀ d ∈ ds, 0 < d) (hdQ : ∀ d ∈ ds, d ∣ modulus w Y)
    (ht : t ∈ offsets w C' g Y) :
    (coloredSmallValueLoss f g P k (modulus w Y) Csmall (cap w Y) ds x₀ ell a t b : ℝ) ≤
      if smallSourceCapFailure w C' g Y a then ((shiftIncidences ds L a t).card : ℝ) else 0 := by
  by_cases hbad : smallSourceCapFailure w C' g Y a
  · rw [if_pos hbad]
    exact_mod_cast (Finset.card_filter_le _ _).trans
      (card_le_card (centralPhaseFiberSubsetFull f g P k ds x₀ ell L a t b hL))
  · rw [if_neg hbad,coloredSmallValueLossEqZero hf hpow P k ds x₀ ell a t b hpos hdQ hbad ht]
    simp

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), all actual small-value source-fiber losses cost at most the full incidence family on the genuine common exception. -/
theorem coloredSmallValueLossSumLe {f w : ℕ → ℕ} (hf : LambertDigits.Additive.Model.additive f) {Csmall : ℕ}
    (hpow : ∀ p v : ℕ, p.Prime → 1 ≤ v → f (p^v) ≤ Csmall*v)
    {C' : ℝ} {g : ℕ} {Y : ℝ} (P k : ℕ) (ds : Finset ℕ) (x₀ ell L a : ℕ) (b : Fin g)
    (hL : ell-x₀ ≤ L) (hpos : ∀ d ∈ ds, 0 < d) (hdQ : ∀ d ∈ ds, d ∣ modulus w Y) :
    (∑ t ∈ offsets w C' g Y,
      (coloredSmallValueLoss f g P k (modulus w Y) Csmall (cap w Y) ds x₀ ell a t b : ℝ)) ≤
      if smallSourceCapFailure w C' g Y a then (ds.card : ℝ)*L else 0 := by
  calc
    _ ≤ ∑ t ∈ offsets w C' g Y, if smallSourceCapFailure w C' g Y a
        then ((shiftIncidences ds L a t).card : ℝ) else 0 :=
      sum_le_sum (fun t ht => coloredSmallValueLossLeCapEvent hf hpow P k ds x₀ ell L a t b hL hpos hdQ ht)
    _ ≤ _ := by
      by_cases hbad : smallSourceCapFailure w C' g Y a
      · simp only [if_pos hbad]
        exact_mod_cast sum_shift_incidences_le ds (offsets w C' g Y) L a
      · simp only [if_neg hbad,sum_const_zero,le_refl]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the exact original-class mean of the lower-landing small-value loss is bounded by the genuine gcd-cap mass. -/
theorem coloredSmallValueLossMeanLe {f w : ℕ → ℕ} (hf : LambertDigits.Additive.Model.additive f) {Csmall : ℕ}
    (hpow : ∀ p v : ℕ, p.Prime → 1 ≤ v → f (p^v) ≤ Csmall*v)
    {C' : ℝ} {g : ℕ} {Y : ℝ} (P k : ℕ) (ds : Finset ℕ) (x₀ ell L : ℕ) (b : Fin g)
    (hL : ell-x₀ ≤ L) (hpos : ∀ d ∈ ds, 0 < d) (hdQ : ∀ d ∈ ds, d ∣ modulus w Y) :
    residueAverage (modulus w Y) (fun a => ∑ t ∈ offsets w C' g Y,
      (coloredSmallValueLoss f g P k (modulus w Y) Csmall (cap w Y) ds x₀ ell a t b : ℝ)) ≤
      ((ds.card : ℝ)*L)*smallSourceCapMass w C' g Y := by
  unfold smallSourceCapMass
  unfold residueAverage
  calc
    _ ≤ (∑ a ∈ range (modulus w Y), if smallSourceCapFailure w C' g Y a then (ds.card : ℝ)*L else 0)/modulus w Y :=
      div_le_div_of_nonneg_right (sum_le_sum (fun a _ =>
        coloredSmallValueLossSumLe hf hpow P k ds x₀ ell L a b hL hpos hdQ)) (Nat.cast_nonneg _)
    _ = _ := by
      rw [← mul_div_assoc,mul_sum]
      congr 1
      apply sum_congr rfl
      intro a ha
      split_ifs <;> ring

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the genuine lower-landing small-value loss per actual phase cell. -/
def smallValueLossIntensity (f w : ℕ → ℕ) (Csmall : ℕ) (C' : ℝ) (g : ℕ) (η : ℝ)
    (P k : ℕ) (b : Fin g) (Y : ℝ) : ℝ :=
  residueAverage (modulus w Y) (fun a => ∑ t ∈ offsets w C' g Y,
    (coloredSmallValueLoss f g P k (modulus w Y) Csmall (cap w Y) (phaseWordSet w η Y)
      (margin w C' Y) (wordLength w C' g Y) a t b : ℝ)) / phaseFieldCellCount w C' g η Y

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the actual lower-landing small-value incidence loss vanishes after exact phase-cell normalization. -/
theorem smallValueLossIntensityTendsto {f w : ℕ → ℕ} (hf : LambertDigits.Additive.Model.additive f) {Csmall : ℕ}
    (hpow : ∀ p v : ℕ, p.Prime → 1 ≤ v → f (p^v) ≤ Csmall*v)
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w))
    {C' : ℝ} (hC' : 0 ≤ C') {g : ℕ} (hg : 0 < g)
    {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (P k : ℕ) (b : Fin g) :
    Tendsto (smallValueLossIntensity f w Csmall C' g η P k b) atTop (𝓝 0) := by
  have hzero := (smallSourceCapMassTendsto hdiv hC' hg).const_mul (2*(g : ℝ))
  apply squeeze_zero' ?_ ?_ (by simpa only [mul_zero] using hzero)
  · apply Eventually.of_forall
    intro Y
    unfold smallValueLossIntensity residueAverage
    exact div_nonneg (div_nonneg (sum_nonneg fun a _ => sum_nonneg fun t _ => Nat.cast_nonneg _)
      (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  · filter_upwards [phaseIncidencesPerCellEventually hdiv hC' hg hη hη1,
      (activeScaleTendsto hdiv).eventually_ge_atTop 1,
      (logScaleTendsto hdiv).eventually_ge_atTop 1] with Y hI hξ hν
    have hdQ : ∀ d ∈ phaseWordSet w η Y, d ∣ modulus w Y := by
      intro d hd
      exact smallIntegerDvdModulus hξ hν (dilations_pos hd)
        (by have := dilations_le hd; have := dilationPos w Y; nlinarith)
    have hmean := coloredSmallValueLossMeanLe (C' := C') hf hpow P k (phaseWordSet w η Y)
      (margin w C' Y) (wordLength w C' g Y) (phaseReadLength w C' g Y) b
      (by unfold phaseReadLength; omega) (fun d hd => dilations_pos hd) hdQ
    unfold smallValueLossIntensity
    calc
      _ ≤ (((phaseWordSet w η Y).card : ℝ)*phaseReadLength w C' g Y*smallSourceCapMass w C' g Y)/
          phaseFieldCellCount w C' g η Y := div_le_div_of_nonneg_right hmean (Nat.cast_nonneg _)
      _ = ((phaseIncidenceCount w C' g η Y : ℝ)/phaseFieldCellCount w C' g η Y)*smallSourceCapMass w C' g Y := by
        simp only [phaseIncidenceCount,Nat.cast_mul]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hI (smallSourceCapMassNonneg w C' g Y)

end LambertDigits.Additive.Active
#print axioms LambertDigits.Additive.Active.smallValueLossIntensityTendsto
