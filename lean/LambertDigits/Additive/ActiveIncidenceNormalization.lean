import LambertDigits.Additive.ActiveIncidenceExceptions
import LambertDigits.Additive.ActivePhaseMeans

/-! # Exact phase-cell normalization of the incidence exception budget -/
noncomputable section
open Filter Finset Real
open scoped Classical Topology BigOperators
namespace LambertDigits.Additive.Active
open LambertDigits.Arithmetic.Model

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), eventually the full reading range is at most twice the genuine retained phase length. -/
theorem readingLengthLeTwicePhaseEventually {w : ℕ → ℕ}
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w))
    {C' : ℝ} (hC' : 0 ≤ C') {g : ℕ} (hg : 0 < g) :
    ∀ᶠ Y : ℝ in atTop,
      wordLength w C' g Y + margin w C' Y ≤ 2*(wordLength w C' g Y-margin w C' Y) := by
  filter_upwards [phaseLengthPositiveEventually hdiv C' hg,
    (marginOverPhaseLengthTendsto hdiv hC' hg).eventually_lt_const (by norm_num : (0 : ℝ) < 1/2)]
    with Y hL hratio
  have hL0 : (0 : ℝ) < ((wordLength w C' g Y-margin w C' Y : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_pos_of_lt hL
  have hm := (div_lt_iff₀ hL0).mp hratio
  have htwo : 2*margin w C' Y ≤ wordLength w C' g Y-margin w C' Y := by
    have hr : 2*(margin w C' Y : ℝ) ≤ ((wordLength w C' g Y-margin w C' Y : ℕ) : ℝ) := by linarith
    exact_mod_cast hr
  omega

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), normalization by the literal phase-cell count gives the incidence loss at most twelve g times the prefix error. -/
theorem samplePhaseNormalizedExceptionLe (E : ℕ → Prop) {δ N : ℝ} {Q g : ℕ}
    (hδ : 0 ≤ δ)
    (hprefix : ∀ V : ℕ, (((Ioc 0 V).filter E).card : ℝ) ≤ (V : ℝ)*δ)
    (hQ : 0 < Q) (hN : 4*(Q : ℝ) ≤ N) (hg : 0 < g)
    (ds : Finset ℕ) (hds : ds.Nonempty) (x₀ ell a L : ℕ) (b : Fin g)
    (hx : x₀ < ell) (hgL : g ∣ ell-x₀) (hL : L ≤ 2*(ell-x₀))
    (hpos : ∀ d ∈ ds, 0 < d)
    (hshift : ∀ d ∈ ds, (d : ℝ)*(L+1 : ℝ) ≤ N) :
    samplesMean N Q (fun n => (fullIncidenceExceptionCount E ds L n : ℝ)) /
      ((phaseCells ds x₀ ell a g b).card : ℝ) ≤ 12*(g : ℝ)*δ := by
  have hgR : (0 : ℝ) < g := by exact_mod_cast hg
  have hdsR : (0 : ℝ) < ds.card := by exact_mod_cast card_pos.mpr hds
  have hlenR : (0 : ℝ) < ((ell-x₀ : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hx
  have hden : ((phaseCells ds x₀ ell a g b).card : ℝ) =
      (ds.card : ℝ)*(((ell-x₀ : ℕ) : ℝ)/(g : ℝ)) := by
    rw [phaseCellsCard ds x₀ ell a hg hx.le hgL b,Nat.cast_mul,Nat.cast_div hgL (ne_of_gt hgR)]
  rw [hden]
  apply (div_le_iff₀ (mul_pos hdsR (div_pos hlenR hgR))).mpr
  calc
    _ ≤ (ds.card : ℝ)*L*(6*δ) := sampleIncidenceExceptionCountLe E hδ hprefix hQ hN ds L hpos hshift
    _ ≤ (ds.card : ℝ)*(2*((ell-x₀ : ℕ) : ℝ))*(6*δ) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hL) hdsR.le
    _ = _ := by field_simp; ring

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the actual active exception intensity per phase cell is uniformly bounded through every real scale, with no offset factor. -/
theorem activePhaseNormalizedExceptionLe (E : ℕ → Prop) {δ : ℝ} (hδ : 0 ≤ δ)
    (hprefix : ∀ V : ℕ, (((Ioc 0 V).filter E).card : ℝ) ≤ (V : ℝ)*δ)
    {w : ℕ → ℕ} (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w))
    {C' : ℝ} (hC' : 0 ≤ C') {g : ℕ} (hg : 0 < g)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) :
    ∀ᶠ Y : ℝ in atTop, ∀ a L : ℕ, ∀ b : Fin g,
      L ≤ wordLength w C' g Y+margin w C' Y →
      samplesMean (sampleScale w Y) (modulus w Y)
        (fun n => (fullIncidenceExceptionCount E (dilations (dilation w Y) η) L n : ℝ)) /
        ((phaseCells (dilations (dilation w Y) η) (margin w C' Y)
          (wordLength w C' g Y) a g b).card : ℝ) ≤ 12*(g : ℝ)*δ := by
  filter_upwards [sourceModulusSmall hdiv,activeIncidenceShiftBound hdiv hC' hg,
    phaseLengthPositiveEventually hdiv C' hg,readingLengthLeTwicePhaseEventually hdiv hC' hg]
    with Y hN hshift hlength hratio a L b hL
  exact samplePhaseNormalizedExceptionLe E hδ hprefix (modulusPos w Y) hN hg
    (dilations (dilation w Y) η) (dilations_nonempty (dilationPos w Y) hη0 hη1)
    (margin w C' Y) (wordLength w C' g Y) a L b hlength (phaseLengthDivisible w C' g Y)
    (hL.trans hratio) (fun d hd => dilations_pos hd)
    (fun d hd => hshift d L (dilations_le hd) hL)

end LambertDigits.Additive.Active
#print axioms LambertDigits.Additive.Active.activePhaseNormalizedExceptionLe
