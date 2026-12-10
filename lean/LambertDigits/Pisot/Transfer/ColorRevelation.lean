import LambertDigits.Pisot.Transfer.AdditiveWordAtoms
import LambertDigits.Arithmetic.Model.ModelProductCoupling

/-!
# Revealing all unselected colors

The other colors belong to the model record. The following product
argument fixes them at no remainder-entropy cost and lifts the active
Poisson cap to the actual heterogeneous colored product law.
-/

noncomputable section
open Finset Real LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.DiscreteDistribution LambertDigits.Foundations.Entropy LambertDigits.Digits.Foundation.EntropyTransfer
open scoped Classical BigOperators

namespace LambertDigits.Pisot.Transfer

abbrev auxiliaryColorCoordinate (I B : Type) (b₀ : B) := I × {b : B // b ≠ b₀}

def colorFieldSplit {I B : Type} (b₀ : B) :
    (I × B → ℕ) ≃ (I → ℕ) × (auxiliaryColorCoordinate I B b₀ → ℕ) where
  toFun z := (fun i => z (i, b₀), fun ib => z (ib.1, ib.2.val))
  invFun z ib := if h : ib.2 = b₀ then z.1 ib.1 else z.2 (ib.1, ⟨ib.2, h⟩)
  left_inv := by
    intro z
    funext ⟨i, b⟩
    by_cases h : b = b₀ <;> simp [h]
  right_inv := by
    intro z
    apply Prod.ext
    · funext i
      simp
    · funext ib
      simp [ib.2.property]

def colorProductReference {I B : Type} [Fintype I] [Fintype B]
    (μ : B → ℝ) (hμ : ∀ b, 0 ≤ μ b) : DiscreteDistribution (I × B → ℕ) :=
  natProductLaw (fun ib => poissonDistribution (μ ib.2) (hμ ib.2))

def auxiliaryColorReference {I B : Type} [Fintype I] [Fintype B]
    (μ : B → ℝ) (hμ : ∀ b, 0 ≤ μ b) (b₀ : B) :
    DiscreteDistribution (auxiliaryColorCoordinate I B b₀ → ℕ) :=
  natProductLaw (fun ib => poissonDistribution (μ ib.2.val) (hμ ib.2.val))

theorem color_product_reference_mass_split {I B : Type} [Fintype I] [Fintype B]
    (μ : B → ℝ) (hμ : ∀ b, 0 ≤ μ b) (b₀ : B) (z : I × B → ℕ) :
    (colorProductReference μ hμ).mass z =
      (poissonReferenceProduct (μ b₀) (hμ b₀)).mass ((colorFieldSplit b₀ z).1) *
      (auxiliaryColorReference μ hμ b₀).mass ((colorFieldSplit b₀ z).2) := by
  change (∏ ib : I × B, (poissonDistribution (μ ib.2) (hμ ib.2)).mass (z ib)) =
    (∏ i : I, (poissonDistribution (μ b₀) (hμ b₀)).mass (z (i, b₀))) *
    ∏ ib : auxiliaryColorCoordinate I B b₀,
      (poissonDistribution (μ ib.2.val) (hμ ib.2.val)).mass (z (ib.1, ib.2.val))
  rw [Fintype.prod_prod_type]
  simp_rw [Fintype.prod_eq_mul_prod_subtype_ne
    (fun b => (poissonDistribution (μ b) (hμ b)).mass (z (_, b))) b₀]
  rw [prod_mul_distrib, Fintype.prod_prod_type]

theorem color_product_reference_event_split {I B : Type} [Fintype I] [Fintype B]
    (μ : B → ℝ) (hμ : ∀ b, 0 ≤ μ b) (b₀ : B) (E : Set (I × B → ℕ)) :
    weightedEventMass (colorProductReference μ hμ).mass E =
      weightedEventMass
        ((poissonReferenceProduct (I := I) (μ b₀) (hμ b₀)).product
          (auxiliaryColorReference μ hμ b₀)).mass
        {z | (colorFieldSplit b₀).symm z ∈ E} := by
  unfold weightedEventMass
  rw [← (colorFieldSplit (I := I) b₀).symm.tsum_eq
    (E.indicator (colorProductReference μ hμ).mass)]
  apply tsum_congr
  intro z
  by_cases hz : (colorFieldSplit b₀).symm z ∈ E
  · simp only [Set.indicator, Set.mem_setOf_eq, hz, if_true]
    rw [color_product_reference_mass_split μ hμ b₀]
    simp only [Equiv.apply_symm_apply, product_mass]
  · simp only [Set.indicator, Set.mem_setOf_eq, hz, if_false]

theorem product_event_fixed_second {A B : Type}
    (p : DiscreteDistribution A) (q : DiscreteDistribution B) (E : Set A) (b : B) :
    weightedEventMass (p.product q).mass {z | z.1 ∈ E ∧ z.2 = b} =
      weightedEventMass p.mass E * q.mass b := by
  have hs := weightedEventMass_summable (p.product q).sum.summable
    {z : A × B | z.1 ∈ E ∧ z.2 = b}
  unfold weightedEventMass
  rw [hs.tsum_prod]
  calc
    _ = ∑' a, E.indicator p.mass a * q.mass b := by
      apply tsum_congr
      intro a
      rw [tsum_eq_single b]
      · by_cases ha : a ∈ E <;> simp [Set.indicator, ha]
      · intro b' hb'
        simp [Set.indicator, hb']
    _ = _ := tsum_mul_right

def colorCoarseRecord {I B : Type} [Fintype I] [DecidableEq I]
    (μ ν : ℝ) (b₀ : B) (K : Finset I) (z : I × B → ℕ) :
    (auxiliaryColorCoordinate I B b₀ → ℕ) × (I → Option ℕ) :=
  ((colorFieldSplit b₀ z).2, poissonCoarseRecord μ ν K ((colorFieldSplit b₀ z).1))

/-- Every inactive color is revealed in the model record. A cap for the
active coordinates at this fixed outer field yields the literal full
colored joint atom cap, with exactly the full record's probability. -/
theorem color_coarse_record_atom {I B X : Type} [Fintype I] [DecidableEq I] [Fintype B]
    (μ : B → ℝ) (hμ : ∀ b, 0 ≤ μ b) (b₀ : B) (ν : ℝ) (K : Finset I)
    (F : (I × B → ℕ) → X) (x : X)
    (r : auxiliaryColorCoordinate I B b₀ → ℕ) (e : I → Option ℕ) (cap : ℝ)
    (hcap : weightedEventMass (poissonReferenceProduct (I := I) (μ b₀) (hμ b₀)).mass
      {z | F ((colorFieldSplit b₀).symm (z, r)) = x ∧ poissonCoarseRecord (μ b₀) ν K z = e} ≤
      weightedEventMass (poissonReferenceProduct (I := I) (μ b₀) (hμ b₀)).mass
        {z | poissonCoarseRecord (μ b₀) ν K z = e} * cap) :
    weightedEventMass (colorProductReference μ hμ).mass
      {z | F z = x ∧ colorCoarseRecord (μ b₀) ν b₀ K z = (r, e)} ≤
    weightedEventMass (colorProductReference μ hμ).mass
      {z | colorCoarseRecord (μ b₀) ν b₀ K z = (r, e)} * cap := by
  rw [color_product_reference_event_split μ hμ b₀,
    color_product_reference_event_split μ hμ b₀]
  have hleft : {z : (I → ℕ) × (auxiliaryColorCoordinate I B b₀ → ℕ) |
      F ((colorFieldSplit b₀).symm z) = x ∧
        colorCoarseRecord (μ b₀) ν b₀ K ((colorFieldSplit b₀).symm z) = (r, e)} =
      {z | (F ((colorFieldSplit b₀).symm (z.1, r)) = x ∧
        poissonCoarseRecord (μ b₀) ν K z.1 = e) ∧ z.2 = r} := by
    ext z
    rcases z with ⟨a, s⟩
    simp only [Set.mem_setOf_eq, colorCoarseRecord, Equiv.apply_symm_apply, Prod.mk.injEq]
    constructor
    · rintro ⟨hx, hr, he⟩
      cases hr
      exact ⟨⟨hx, he⟩, rfl⟩
    · rintro ⟨⟨hx, he⟩, hr⟩
      cases hr
      exact ⟨hx, rfl, he⟩
  have hright : {z : (I → ℕ) × (auxiliaryColorCoordinate I B b₀ → ℕ) |
      colorCoarseRecord (μ b₀) ν b₀ K ((colorFieldSplit b₀).symm z) = (r, e)} =
      {z | poissonCoarseRecord (μ b₀) ν K z.1 = e ∧ z.2 = r} := by
    ext z
    simp only [Set.mem_setOf_eq, colorCoarseRecord, Equiv.apply_symm_apply, Prod.mk.injEq]
    exact and_comm
  simp only [Set.mem_setOf_eq]
  rw [hleft, hright]
  have hl := product_event_fixed_second
    (poissonReferenceProduct (I := I) (μ b₀) (hμ b₀)) (auxiliaryColorReference μ hμ b₀)
    {z | F ((colorFieldSplit b₀).symm (z, r)) = x ∧ poissonCoarseRecord (μ b₀) ν K z = e} r
  have hr := product_event_fixed_second
    (poissonReferenceProduct (I := I) (μ b₀) (hμ b₀)) (auxiliaryColorReference μ hμ b₀)
    {z | poissonCoarseRecord (μ b₀) ν K z = e} r
  simp only [Set.mem_setOf_eq] at hl hr
  rw [hl, hr]
  have h := mul_le_mul_of_nonneg_right hcap ((auxiliaryColorReference μ hμ b₀).nonneg r)
  simpa only [mul_assoc, mul_comm cap] using h

end LambertDigits.Pisot.Transfer

#print axioms LambertDigits.Pisot.Transfer.color_coarse_record_atom
