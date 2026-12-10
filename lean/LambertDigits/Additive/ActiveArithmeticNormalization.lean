import LambertDigits.Additive.ActiveArithmeticGood
import LambertDigits.Additive.ActiveIncidenceNormalization

/-! # Literal incidence cost of the common arithmetic exception -/
noncomputable section
open Filter Finset Real
open scoped Classical Topology BigOperators
namespace LambertDigits.Additive.Active
open LambertDigits.Arithmetic.Model

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the actual incidence set discarded when a common source event occurs. -/
def commonSourceDiscardCount (E : ℕ → Prop) (ds : Finset ℕ) (L n : ℕ) : ℕ :=
  ((ds.product (Icc 1 L)).filter (fun _ => E n)).card

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the actual common-event discarded set has its literal full incidence cardinality. -/
theorem commonSourceDiscardCountEq (E : ℕ → Prop) (ds : Finset ℕ) (L n : ℕ) :
    commonSourceDiscardCount E ds L n = if E n then ds.card*L else 0 := by
  by_cases hn : E n <;> simp [commonSourceDiscardCount,hn]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the unchanged AP mean of a common-event discard is exactly its mass times the actual full incidence count. -/
theorem sampleCommonSourceDiscardMean (E : ℕ → Prop) {N : ℝ} {Q : ℕ} (hQ : 0 < Q)
    (ds : Finset ℕ) (L : ℕ) :
    samplesMean N Q (fun n => (commonSourceDiscardCount E ds L n : ℝ)) =
      ((ds.card : ℝ)*L)*samplesMean N Q (fun n => if E n then (1 : ℝ) else 0) := by
  rw [← sum_point_mass_mul hQ,← sum_point_mass_mul hQ,mul_sum]
  apply sum_congr rfl
  intro n hn
  rw [commonSourceDiscardCountEq]
  by_cases h : E n <;> simp only [h,ite_true,ite_false,Nat.cast_mul,Nat.cast_zero,mul_zero,mul_one] <;> ring

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the full incidence count per literal phase cell is at most twice the fixed phase modulus. -/
theorem fullIncidencePerPhaseLe {g : ℕ} (hg : 0 < g) (ds : Finset ℕ) (hds : ds.Nonempty)
    (x₀ ell a L : ℕ) (b : Fin g) (hx : x₀ < ell) (hgL : g ∣ ell-x₀)
    (hL : L ≤ 2*(ell-x₀)) :
    ((ds.card : ℝ)*L)/((phaseCells ds x₀ ell a g b).card : ℝ) ≤ 2*(g : ℝ) := by
  have hgR : (0 : ℝ) < g := by exact_mod_cast hg
  have hdsR : (0 : ℝ) < ds.card := by exact_mod_cast card_pos.mpr hds
  have hlenR : (0 : ℝ) < ((ell-x₀ : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hx
  have hden : ((phaseCells ds x₀ ell a g b).card : ℝ) =
      (ds.card : ℝ)*(((ell-x₀ : ℕ) : ℝ)/(g : ℝ)) := by
    rw [phaseCellsCard ds x₀ ell a hg hx.le hgL b,Nat.cast_mul,Nat.cast_div hgL (ne_of_gt hgR)]
  rw [hden]
  apply (div_le_iff₀ (mul_pos hdsR (div_pos hlenR hgR))).mpr
  calc
    _ ≤ (ds.card : ℝ)*(2*((ell-x₀ : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hL) hdsR.le
    _ = _ := by field_simp

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), discarding all incidences on a genuine common source event costs at most twice g times its AP mass per literal phase cell. -/
theorem sampleCommonSourceDiscardNormalizedLe (E : ℕ → Prop) {N : ℝ} {Q g : ℕ}
    (hQ : 0 < Q) (hg : 0 < g) (ds : Finset ℕ) (hds : ds.Nonempty)
    (x₀ ell a L : ℕ) (b : Fin g) (hx : x₀ < ell) (hgL : g ∣ ell-x₀)
    (hL : L ≤ 2*(ell-x₀)) :
    samplesMean N Q (fun n => (commonSourceDiscardCount E ds L n : ℝ)) /
      ((phaseCells ds x₀ ell a g b).card : ℝ) ≤
      (2*(g : ℝ))*samplesMean N Q (fun n => if E n then (1 : ℝ) else 0) := by
  have hmass : 0 ≤ samplesMean N Q (fun n => if E n then (1 : ℝ) else 0) := by
    rw [← sum_point_mass_mul hQ]
    exact sum_nonneg fun n _ => mul_nonneg (point_mass_nonneg _ _ n) (by split_ifs <;> norm_num)
  rw [sampleCommonSourceDiscardMean E hQ ds L,mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right (fullIncidencePerPhaseLe hg ds hds x₀ ell a L b hx hgL hL) hmass

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the actual common arithmetic discard intensity per genuine phase cell. -/
def arithmeticDiscardIntensity (w : ℕ → ℕ) (C : ℕ) (C' : ℝ) (g : ℕ) (η : ℝ)
    (a L : ℝ → ℕ) (b : Fin g) (Y : ℝ) : ℝ :=
  samplesMean (sampleScale w Y) (modulus w Y)
    (fun n => (commonSourceDiscardCount (arithmeticFailure w C C' g Y)
      (dilations (dilation w Y) η) (L Y) n : ℝ)) /
    ((phaseCells (dilations (dilation w Y) η) (margin w C' Y)
      (wordLength w C' g Y) (a Y) g b).card : ℝ)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the actual normalized arithmetic incidence loss vanishes through every real scale for every permitted reading length. -/
theorem arithmeticDiscardIntensityTendsto {w : ℕ → ℕ}
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w)) (C : ℕ)
    (hC : ∀ p : ℕ, p.Prime → w p ≤ C) {C' : ℝ} (hC' : 0 ≤ C')
    {g : ℕ} (hg : 0 < g) {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1)
    (a L : ℝ → ℕ) (b : Fin g)
    (hL : ∀ᶠ Y : ℝ in atTop, L Y ≤ wordLength w C' g Y+margin w C' Y) :
    Tendsto (arithmeticDiscardIntensity w C C' g η a L b) atTop (𝓝 0) := by
  have hzero := (arithmeticFailureMassTendsto hdiv C hC hC' hg).const_mul (2*(g : ℝ))
  apply squeeze_zero' ?_ ?_ (by simpa only [mul_zero] using hzero)
  · apply Eventually.of_forall
    intro Y
    unfold arithmeticDiscardIntensity
    apply div_nonneg _ (Nat.cast_nonneg _)
    rw [← sum_point_mass_mul (modulusPos w Y)]
    exact sum_nonneg fun n _ => mul_nonneg (point_mass_nonneg _ _ n) (Nat.cast_nonneg _)
  · filter_upwards [hL,phaseLengthPositiveEventually hdiv C' hg,
      readingLengthLeTwicePhaseEventually hdiv hC' hg] with Y hL hpos hratio
    exact sampleCommonSourceDiscardNormalizedLe (arithmeticFailure w C C' g Y)
      (modulusPos w Y) hg (dilations (dilation w Y) η)
      (dilations_nonempty (dilationPos w Y) hη0 hη1) (margin w C' Y)
      (wordLength w C' g Y) (a Y) (L Y) b hpos (phaseLengthDivisible w C' g Y) (hL.trans hratio)

end LambertDigits.Additive.Active
#print axioms LambertDigits.Additive.Active.arithmeticDiscardIntensityTendsto
