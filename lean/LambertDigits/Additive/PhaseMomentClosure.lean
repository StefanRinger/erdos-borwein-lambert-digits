import LambertDigits.Additive.ActiveColoredKernel
import LambertDigits.Additive.ActiveColoredLowerIntensity
import LambertDigits.Additive.ActiveCollisionUpper

/-! # Closing the true phase moments from the all-phase source limit -/
noncomputable section
open Filter Finset Real LambertDigits.Arithmetic.Model LambertDigits.Additive.Model
open scoped Classical Topology BigOperators
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), each coordinate
of a finite moment vector is controlled by its proved lower bounds and
the actual upper bound for the sum of that same vector. -/
theorem finitePhaseMomentUpper {ι : Type*} [Fintype ι] (p q : ι → ℝ)
    (δ e : ℝ) (hδ : 0 ≤ δ) (hlower : ∀ i, q i - δ ≤ p i)
    (hsum : (∑ i, p i) ≤ (∑ i, q i) + e) (i : ι) :
    p i - q i ≤ e + (Fintype.card ι : ℝ) * δ := by
  have hsingle := Finset.single_le_sum (f := fun j : ι => p j - q j + δ)
    (fun j (_ : j ∈ (univ : Finset ι)) => by linarith [hlower j]) (mem_univ i)
  simp only [sum_add_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul] at hsingle
  linarith

namespace Active

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the actual
unfiltered first moment approaches its original phase intensity uniformly
in all real large scales, phases, and genuine common coupling families. -/
theorem coloredFieldMeanEventually {w : ℕ → ℕ} (hw : additive w)
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w)) (C Csmall : ℕ)
    (hC : ∀ p : ℕ, p.Prime → w p ≤ C) (hCpos : 0 < C) (hCC : C ≤ Csmall)
    (hpow : ∀ p v : ℕ, p.Prime → 1 ≤ v → w (p ^ v) ≤ Csmall * v)
    {g : ℕ} (hg : 0 < g) (hs : Summable (primeResidueErrorWeight w g))
    {η : ℝ} (hη : 0 < η) (hηhalf : η ≤ 1 / 2) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ Y : ℝ in atTop, ∀ K : ColoredFieldCouplings w C Csmall g hC Y, ∀ b : Fin g,
      |(coloredField w C Csmall hC hg η Y K
          (fun a => ¬smallSaturationFailure w Csmall g Y a.val) b).b -
        (g : ℝ) * shiftResidueDensity w g b| ≤ ε := by
  filter_upwards [coloredFieldLowerIntensityUniform hw hdiv C Csmall hC hCpos hCC hpow
      hg hs hη hηhalf hε,
    coloredFieldUpperIntensityUniform hw hdiv C Csmall hC hg hs hη (by linarith) hε]
      with Y hl hu K b
  rw [abs_le]
  constructor
  · linarith [hl K b]
  · linarith [hu K (fun a => ¬smallSaturationFailure w Csmall g Y a.val) b]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the closed
active collision kernel applies to the actual unfiltered phase intensity;
its lower second moment has no model or intensity premise left. -/
theorem coloredFieldPhasePairLowerEventually {w : ℕ → ℕ} (hw : additive w)
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w)) (C Csmall : ℕ)
    (hC : ∀ p : ℕ, p.Prime → w p ≤ C) (hCpos : 0 < C) (hCC : C ≤ Csmall)
    (hpow : ∀ p v : ℕ, p.Prime → 1 ≤ v → w (p ^ v) ≤ Csmall * v)
    {g : ℕ} (hg : 0 < g) (hs : Summable (primeResidueErrorWeight w g))
    {η : ℝ} (hη : 0 < η) (hηhalf : η ≤ 1 / 2) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ Y : ℝ in atTop, ∀ K : ColoredFieldCouplings w C Csmall g hC Y, ∀ b : Fin g,
      ((g : ℝ) * shiftResidueDensity w g b)^2 - ε ≤
        (coloredField w C Csmall hC hg η Y K
          (fun a => ¬smallSaturationFailure w Csmall g Y a.val) b).Ptwo /
            phaseFieldCellCount w Csmall g η Y := by
  have hphase (b : Fin g) : ∀ᶠ Y : ℝ in atTop,
      ∀ K : ColoredFieldCouplings w C Csmall g hC Y,
      ((g : ℝ) * shiftResidueDensity w g b)^2 - ε ≤
        (coloredField w C Csmall hC hg η Y K
          (fun a => ¬smallSaturationFailure w Csmall g Y a.val) b).Ptwo /
            phaseFieldCellCount w Csmall g η Y := by
    have hβ : 0 ≤ (g : ℝ) * shiftResidueDensity w g b :=
      mul_nonneg (Nat.cast_nonneg _) (shiftResidueDensityBounds hw hg hs b).1
    obtain ⟨δ, hδ, hkernel⟩ := coloredFieldCollisionEventually hw C Csmall hC hCpos
      (by omega) hpow hdiv hg hη hηhalf ((g : ℝ)*shiftResidueDensity w g b) hβ ε hε
    filter_upwards [hkernel, coloredFieldLowerIntensityEventually hw hdiv C Csmall hC
      hCpos hCC hpow hg hs hη hηhalf b hδ] with Y hk hl K
    exact hk K (fun a => ¬smallSaturationFailure w Csmall g Y a.val) b (hl K)
  filter_upwards [Filter.eventually_all.mpr hphase] with Y hY K b
  exact hY b K

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the sharp
actual all-phase upper bound and the proved individual lower bounds force
each original phase second moment to its own squared intensity. -/
theorem coloredFieldPhasePairEventually {w : ℕ → ℕ} (hw : additive w)
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w)) (C Csmall : ℕ)
    (hC : ∀ p : ℕ, p.Prime → w p ≤ C) (hCpos : 0 < C) (hCC : C ≤ Csmall)
    (hpow : ∀ p v : ℕ, p.Prime → 1 ≤ v → w (p ^ v) ≤ Csmall * v)
    {g : ℕ} (hg : 0 < g) (hs : Summable (primeResidueErrorWeight w g))
    {η : ℝ} (hη : 0 < η) (hηhalf : η ≤ 1 / 2)
    (hlimit : Tendsto (C_f w) atTop
      (𝓝 ((g : ℝ)/2 * ∑ b : Fin g, (shiftResidueDensity w g b)^2)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ Y : ℝ in atTop, ∀ K : ColoredFieldCouplings w C Csmall g hC Y, ∀ b : Fin g,
      |(coloredField w C Csmall hC hg η Y K
          (fun a => ¬smallSaturationFailure w Csmall g Y a.val) b).Ptwo /
            phaseFieldCellCount w Csmall g η Y -
        ((g : ℝ) * shiftResidueDensity w g b)^2| ≤ ε := by
  let δ : ℝ := ε/(2*(g : ℝ)+2)
  have hgR : (0 : ℝ) < g := by exact_mod_cast hg
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hδeq : (2*(g : ℝ)+2)*δ=ε := by dsimp [δ]; field_simp
  filter_upwards [coloredFieldPhasePairLowerEventually hw hdiv C Csmall hC hCpos hCC hpow
      hg hs hη hηhalf hδ,
    coloredFieldPairSumUpperEventually hw C Csmall hC hpow hdiv hg hη hηhalf hlimit δ hδ,
    phaseFieldCellCountPositiveEventually hdiv (Csmall : ℝ) hg hη (by linarith)]
      with Y hl hu hJ K b
  let F := fun b : Fin g => coloredField w C Csmall hC hg η Y K
    (fun a => ¬smallSaturationFailure w Csmall g Y a.val) b
  let J := phaseFieldCellCount w Csmall g η Y
  let β := fun b : Fin g => (g : ℝ) * shiftResidueDensity w g b
  have hJR : (0 : ℝ) < J := by exact_mod_cast hJ
  have hsum : (∑ b : Fin g, (F b).Ptwo/(J : ℝ)) ≤
      (∑ b : Fin g, (β b)^2)+(g : ℝ)*δ := by
    calc
      _ = (g : ℝ)*((∑ b : Fin g, (F b).Ptwo)/((g : ℝ)*J)) := by
        rw [←sum_div]
        field_simp
      _ ≤ (g : ℝ)*(2*((g : ℝ)/2*∑ b : Fin g, (shiftResidueDensity w g b)^2)+δ) :=
        mul_le_mul_of_nonneg_left (hu K _) hgR.le
      _ = _ := by
        dsimp only [β]
        simp_rw [mul_pow]
        rw [←mul_sum]
        ring
  have hupper := finitePhaseMomentUpper (fun b : Fin g => (F b).Ptwo/(J : ℝ))
    (fun b : Fin g => (β b)^2) δ ((g : ℝ)*δ) hδ.le (hl K) hsum b
  simp only [Fintype.card_fin] at hupper
  have hlower := hl K b
  have hnonneg : 0 ≤ (g : ℝ)*δ := mul_nonneg hgR.le hδ.le
  change |(F b).Ptwo/(J : ℝ)-(β b)^2| ≤ ε
  apply abs_le.mpr
  constructor
  · change (β b)^2-δ ≤ (F b).Ptwo/(J : ℝ) at hlower
    linarith
  · linarith

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), both actual
moments are simultaneously sharp for every phase and every genuine
coupling, with only the true all-scale source collision limit as input. -/
theorem coloredFieldPhaseMomentsEventually {w : ℕ → ℕ} (hw : additive w)
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w)) (C Csmall : ℕ)
    (hC : ∀ p : ℕ, p.Prime → w p ≤ C) (hCpos : 0 < C) (hCC : C ≤ Csmall)
    (hpow : ∀ p v : ℕ, p.Prime → 1 ≤ v → w (p ^ v) ≤ Csmall * v)
    {g : ℕ} (hg : 0 < g) (hs : Summable (primeResidueErrorWeight w g))
    {η : ℝ} (hη : 0 < η) (hηhalf : η ≤ 1 / 2)
    (hlimit : Tendsto (C_f w) atTop
      (𝓝 ((g : ℝ)/2 * ∑ b : Fin g, (shiftResidueDensity w g b)^2)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ Y : ℝ in atTop, ∀ K : ColoredFieldCouplings w C Csmall g hC Y, ∀ b : Fin g,
      |(coloredField w C Csmall hC hg η Y K
          (fun a => ¬smallSaturationFailure w Csmall g Y a.val) b).b -
        (g : ℝ) * shiftResidueDensity w g b| ≤ ε ∧
      |(coloredField w C Csmall hC hg η Y K
          (fun a => ¬smallSaturationFailure w Csmall g Y a.val) b).Ptwo /
            phaseFieldCellCount w Csmall g η Y -
        ((g : ℝ) * shiftResidueDensity w g b)^2| ≤ ε := by
  filter_upwards [coloredFieldMeanEventually hw hdiv C Csmall hC hCpos hCC hpow hg hs hη hηhalf hε,
    coloredFieldPhasePairEventually hw hdiv C Csmall hC hCpos hCC hpow hg hs hη hηhalf hlimit hε]
      with Y hm hp K b
  exact ⟨hm K b, hp K b⟩

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the two
literal moment inputs of the single-cell Poisson kernel are discharged
simultaneously, including phases with zero target intensity. -/
theorem coloredFieldPhasePoissonMomentsEventually {w : ℕ → ℕ} (hw : additive w)
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w)) (C Csmall : ℕ)
    (hC : ∀ p : ℕ, p.Prime → w p ≤ C) (hCpos : 0 < C) (hCC : C ≤ Csmall)
    (hpow : ∀ p v : ℕ, p.Prime → 1 ≤ v → w (p ^ v) ≤ Csmall * v)
    {g : ℕ} (hg : 0 < g) (hs : Summable (primeResidueErrorWeight w g))
    {η : ℝ} (hη : 0 < η) (hηhalf : η ≤ 1 / 2)
    (hlimit : Tendsto (C_f w) atTop
      (𝓝 ((g : ℝ)/2 * ∑ b : Fin g, (shiftResidueDensity w g b)^2)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ Y : ℝ in atTop, ∀ K : ColoredFieldCouplings w C Csmall g hC Y, ∀ b : Fin g,
      |(coloredField w C Csmall hC hg η Y K
          (fun a => ¬smallSaturationFailure w Csmall g Y a.val) b).b -
        (g : ℝ) * shiftResidueDensity w g b| ≤ ε ∧
      max 0 ((coloredField w C Csmall hC hg η Y K
          (fun a => ¬smallSaturationFailure w Csmall g Y a.val) b).Ptwo /
            phaseFieldCellCount w Csmall g η Y -
        ((g : ℝ) * shiftResidueDensity w g b)^2) ≤ ε := by
  filter_upwards [coloredFieldPhaseMomentsEventually hw hdiv C Csmall hC hCpos hCC hpow
    hg hs hη hηhalf hlimit hε] with Y hY K b
  exact ⟨(hY K b).1, max_le hε.le (abs_le.mp (hY K b).2).2⟩

end Active
end LambertDigits.Additive

#print axioms LambertDigits.Additive.Active.coloredFieldMeanEventually
#print axioms LambertDigits.Additive.Active.coloredFieldPhasePairLowerEventually
#print axioms LambertDigits.Additive.Active.coloredFieldPhaseMomentsEventually
#print axioms LambertDigits.Additive.Active.coloredFieldPhasePoissonMomentsEventually
