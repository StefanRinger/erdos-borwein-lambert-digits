import LambertDigits.Additive.ActiveCollisionTransfer
import LambertDigits.Additive.ActiveColoredWildKernel
import LambertDigits.Additive.ActiveColoredWildLowerIntensity
import LambertDigits.Additive.ActiveColoredExistence
import LambertDigits.Additive.CollisionTelescoping

/-! # Closed original-source collisions after a fixed incidence-wise truncation -/
noncomputable section
open Filter Finset Real LambertDigits.Arithmetic.Model LambertDigits.Additive.Model
open scoped Classical Topology BigOperators
namespace LambertDigits.Additive.Active

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the proved nonnegative phase rate after the fixed original wild-source filter. -/
def filteredPhaseRate (f : ℕ → ℕ) (P k g : ℕ) (b : Fin g) : ℝ :=
  max 0 ((g : ℝ)*shiftResidueDensity f g b-12*(g : ℝ)*LambertDigits.Binary.badTypeError P k)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the exact sum of the proved filtered phase collision constants. -/
def filteredCollisionConstant (f : ℕ → ℕ) (P k g : ℕ) : ℝ :=
  (∑ b : Fin g, (filteredPhaseRate f P k g b)^2)/(g : ℝ)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the complete actual collision kernel and the proved filtered intensities give the all-phase lower bound without any remaining model assumption. -/
theorem filteredFieldPairSumLowerEventually {f : ℕ → ℕ} (hf : additive f)
    (P k C Csmall : ℕ) (hC : ∀ p : ℕ, p.Prime → f p ≤ C)
    (hCpos : 0 < C) (hCs : 1 ≤ Csmall) (hCC : C ≤ Csmall)
    (hpow : ∀ p v : ℕ, p.Prime → 1 ≤ v → f (p^v) ≤ Csmall*v)
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet f))
    {g : ℕ} (hg : 0 < g) (hs : Summable (primeResidueErrorWeight f g))
    {η : ℝ} (hη : 0 < η) (hηhalf : η ≤ 1/2) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ Y : ℝ in atTop, ∀ K : ColoredFieldCouplings f C Csmall g hC Y,
      filteredCollisionConstant f P k g-ε ≤
        (∑ b : Fin g, (coloredWildField f P k C Csmall hC hg η Y K
          (fun a => ¬smallSaturationFailure f Csmall g Y a.val) b).Ptwo)/
          ((g : ℝ)*phaseFieldCellCount f Csmall g η Y) := by
  have hphase (b : Fin g) : ∀ᶠ Y : ℝ in atTop,
      ∀ K : ColoredFieldCouplings f C Csmall g hC Y,
      (filteredPhaseRate f P k g b)^2-ε ≤
        (coloredWildField f P k C Csmall hC hg η Y K
          (fun a => ¬smallSaturationFailure f Csmall g Y a.val) b).Ptwo/
          phaseFieldCellCount f Csmall g η Y := by
    obtain ⟨δ,hδ,hkernel⟩ := coloredWildFieldCollisionEventually hf P k C Csmall hC hCpos hCs
      hpow hdiv hg hη hηhalf (filteredPhaseRate f P k g b) (le_max_left _ _) ε hε
    filter_upwards [hkernel,coloredWildFieldLowerIntensityEventually hf hdiv C Csmall hC hCpos hCC
      hpow hg hs hη hηhalf P k b hδ] with Y hk hl K
    apply hk K _ b
    have hl := hl K
    have hF := (coloredWildField f P k C Csmall hC hg η Y K
      (fun a => ¬smallSaturationFailure f Csmall g Y a.val) b).b_nonneg
    have hb : filteredPhaseRate f P k g b ≤
        (coloredWildField f P k C Csmall hC hg η Y K
          (fun a => ¬smallSaturationFailure f Csmall g Y a.val) b).b+δ := by
      apply max_le
      · linarith
      · linarith
    linarith
  filter_upwards [Filter.eventually_all.mpr hphase] with Y hY K
  have hgR : (0 : ℝ) < g := by exact_mod_cast hg
  have hsum := sum_le_sum (fun b (_ : b ∈ (univ : Finset (Fin g))) => hY b K)
  have hd := div_le_div_of_nonneg_right hsum hgR.le
  convert hd using 1
  · rw [sum_sub_distrib]
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,filteredCollisionConstant]
    field_simp
  · rw [←sum_div]
    ring

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), every genuine original-source cumulative pair increment has the proved filtered collision coefficient, at all sufficiently large real scales. -/
theorem filteredCollisionIncrementLower {f w : ℕ → ℕ} (hf : additive f)
    (P k C Csmall : ℕ) (hC : ∀ p : ℕ, p.Prime → f p ≤ C)
    (hCpos : 0 < C) (hCs : 1 ≤ Csmall) (hCC : C ≤ Csmall)
    (hpow : ∀ p v : ℕ, p.Prime → 1 ≤ v → f (p^v) ≤ Csmall*v)
    (hagree : ∀ n : ℕ, 0 < n → ¬LambertDigits.Binary.badType P k n → w n=f n)
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet f))
    {g : ℕ} (hg : 0 < g) (hs : Summable (primeResidueErrorWeight f g))
    {η : ℝ} (hη : 0 < η) (hηhalf : η < 1/2) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ Y : ℝ in atTop, filteredCollisionConstant f P k g-ε ≤ collisionIncrement w η Y/Y := by
  let Γ := filteredCollisionConstant f P k g
  have hmain : ∀ᶠ Y : ℝ in atTop, Γ-ε/2 ≤
      collisionTransferFactor f Csmall g Y*(collisionIncrement w η Y/Y)+
        collisionTransferError f C Csmall g Y := by
    filter_upwards [filteredFieldPairSumLowerEventually hf P k C Csmall hC hCpos hCs hCC hpow
      hdiv hg hs hη hηhalf.le (ε/2) (by positivity),
      coloredWildPairSumLeIncrementEventually hf P k C Csmall hC hagree hdiv hg hη hηhalf,
      coloredFieldCouplingsEventually f C Csmall hC hdiv hg] with Y hl hu hK
    let K := Classical.choice hK
    exact (hl K).trans (hu K _)
  have hlim := ((tendsto_const_nhds (x := Γ-ε/2)).sub
    (collisionTransferErrorTendsto hdiv C hC (Nat.cast_nonneg Csmall) hg)).div
    (collisionTransferFactorTendsto hdiv (Nat.cast_nonneg Csmall) hg) (by norm_num : (1 : ℝ) ≠ 0)
  simp only [sub_zero,div_one] at hlim
  filter_upwards [hmain,hlim.eventually_const_lt (by linarith : Γ-ε < Γ-ε/2),
    (collisionTransferFactorTendsto hdiv (Nat.cast_nonneg Csmall) hg).eventually
      (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with Y hm hc hF
  apply hc.le.trans
  apply (div_le_iff₀ hF).mpr
  linarith

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), geometric telescoping of genuine original-source increments gives the full cumulative lower bound for each fixed incidence filter. -/
theorem filteredCollisionCumulativeLower {f w : ℕ → ℕ} (hf : additive f)
    (P k C Csmall : ℕ) (hC : ∀ p : ℕ, p.Prime → f p ≤ C)
    (hCpos : 0 < C) (hCs : 1 ≤ Csmall) (hCC : C ≤ Csmall)
    (hpow : ∀ p v : ℕ, p.Prime → 1 ≤ v → f (p^v) ≤ Csmall*v)
    (hagree : ∀ n : ℕ, 0 < n → ¬LambertDigits.Binary.badType P k n → w n=f n)
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet f))
    {g : ℕ} (hg : 0 < g) (hs : Summable (primeResidueErrorWeight f g))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, (filteredCollisionConstant f P k g-ε)*X ≤ cumulativeOrderedPairs w X := by
  apply CollisionTelescoping.cumulativeLowerBoundEventually (cumulativeOrderedPairs w)
    (filteredCollisionConstant f P k g) (Eventually.of_forall (fun X => Nat.cast_nonneg _)) _ ε hε
  intro η hη hηquarter δ hδ
  filter_upwards [filteredCollisionIncrementLower hf P k C Csmall hC hCpos hCs hCC hpow hagree hdiv
    hg hs (η := η/2) (by positivity) (by linarith) δ hδ,eventually_gt_atTop (0 : ℝ)] with Y hY hYpos
  have h := (le_div_iff₀ hYpos).mp hY
  have he : collisionOuterScale (η/2) Y=Y/((1-η)/2) := by unfold collisionOuterScale; field_simp
  simpa only [collisionIncrement,he] using h

end LambertDigits.Additive.Active
#print axioms LambertDigits.Additive.Active.filteredFieldPairSumLowerEventually
#print axioms LambertDigits.Additive.Active.filteredCollisionCumulativeLower
