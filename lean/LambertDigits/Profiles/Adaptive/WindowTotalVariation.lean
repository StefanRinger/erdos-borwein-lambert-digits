import LambertDigits.Profiles.Adaptive.WindowMertens

/-! # Total variation for the literal arithmetic window -/
noncomputable section
open Finset Filter Real
open scoped Classical Topology BigOperators
namespace LambertDigits.Profiles.Adaptive.Window
open LambertDigits.Foundations.Entropy LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport
open LambertDigits.Arithmetic.Model.PaperParameter (lambda)
set_option backward.isDefEq.respectTransparency false

/-- Paper: lem:window (Lemma F.31(a)), the actual nonempty dyadic source.
-/
theorem sourceNonempty {Y : ℝ} (hY : 2 ≤ Y) : (source Y).Nonempty := by
  rw [← sourceModulusOne]
  exact LambertDigits.Arithmetic.Model.initial_class_nonempty (by decide) (by norm_num; linarith)

def counterLaw (B : ℕ) (Y : ℝ) (hY : 2 ≤ Y) :
    DiscreteDistribution (Offset (offsets B Y) → ℕ) :=
  (DiscreteDistribution.uniformFinsetLaw (source Y) (sourceNonempty hY)).image
        (count (offsets B Y) (primeWindow Y))

/-- Paper: lem:window (Lemma F.31(a)), the literal total-variation bound.
-/
theorem couplingTotalVariation {B : ℕ} {Y : ℝ} (hY : 2 ≤ Y)
    (C : ArithmeticCoupling Y (lambda Y) 1 (offsets B Y) (primeWindow Y) (0 : Fin 1)) :
    (counterLaw B Y hY).totalvariation
      (poissonLaw (offsets B Y) (primeWindow Y)) ≤ 4 / lambda Y ^ 4 := by
  let U := count (offsets B Y) (primeWindow Y)
  let L := C.law.image (fun nz => (U nz.1, nz.2))
  have hfirst : C.law.image Prod.fst =
      DiscreteDistribution.uniformFinsetLaw (source Y)
        (sourceNonempty hY) := by
    apply DiscreteDistribution.ext_mass
    intro n
    rw [couplingSource C n]
    simp only [DiscreteDistribution.uniform_finset_law_mass, uniformMass, one_div]
  have hlinks : L.image Prod.fst = counterLaw B Y hY := by
    calc
      _ = (C.law.image Prod.fst).image U := by
        dsimp only [L]
        rw [DiscreteDistribution.image_composition, DiscreteDistribution.image_composition]
      _ = _ := by rw [hfirst]; rfl
  have hrechts : L.image Prod.snd = poissonLaw (offsets B Y) (primeWindow Y) := by
    dsimp only [L]
    rw [DiscreteDistribution.image_composition]
    exact C.model
  apply DiscreteDistribution.total_variation_le_of_coupling _ _ L hlinks hrechts
  dsimp only [L]
  rw [DiscreteDistribution.event_mass_image]
  exact C.error

/-- Paper: lem:window (Lemma F.31(a)), the literal total-variation bound.
-/
theorem counterLawTotalVariationEventually {B : ℕ} (hB : 2 ≤ B) :
    ∀ᶠ Y : ℝ in atTop, ∃ hY : 2 ≤ Y,
      (counterLaw B Y hY).totalvariation
        (poissonLaw (offsets B Y) (primeWindow Y)) ≤ 4 / lambda Y ^ 4 := by
  filter_upwards [couplingEventually hB, eventually_ge_atTop (2 : ℝ)] with Y hC hY
  obtain ⟨C⟩ := hC
  exact ⟨hY, couplingTotalVariation hY C⟩

/-- Paper: lem:window (Lemma F.31(a)), the complete coupling and mean statement.
-/
theorem windowModelEventually {B : ℕ} (hB : 2 ≤ B) :
    ∀ᶠ Y : ℝ in atTop, ∃ hY : 2 ≤ Y,
      (counterLaw B Y hY).totalvariation
        (poissonLaw (offsets B Y) (primeWindow Y)) ≤ 4 / lambda Y ^ 4 ∧
      0 ≤ lambda Y - mu Y ∧ lambda Y - mu Y ≤ 20 * LambertDigits.Arithmetic.Model.PaperParameter.nu Y := by
  filter_upwards [counterLawTotalVariationEventually hB, muDeviationEventually]
    with Y htv hmu
  obtain ⟨hY, htv⟩ := htv
  exact ⟨hY, htv, hmu.1, hmu.2.1⟩

end LambertDigits.Profiles.Adaptive.Window

#print axioms LambertDigits.Profiles.Adaptive.Window.couplingTotalVariation
#print axioms LambertDigits.Profiles.Adaptive.Window.counterLawTotalVariationEventually

#print axioms LambertDigits.Profiles.Adaptive.Window.windowModelEventually
