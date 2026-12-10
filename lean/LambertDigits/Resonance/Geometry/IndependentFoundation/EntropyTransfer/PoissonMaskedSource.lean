import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.PoissonProductSplit
import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.CountableObservables
import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.ExactHead

/-!
# W-dependent submasks of one fixed Poisson ambient source

The independent source is the entire fixed coordinate family. For each
fixed remainder value its selected coordinates may be any finite subset.
The complement is integrated out using the literal product law; an outside
term may be any function of that complement and the remainder. It need
not be bounded, independent, or constant across outside realizations.

The only restriction on this outside term is structural: at fixed W and
fixed excluded coordinates it cannot change when selected coordinates
are permuted. The displayed masked-power code enforces that restriction
by its type. No independence of the source conditioned on W is used.
-/

namespace LambertDigits.Digits.Foundation.EntropyTransfer

open Finset LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.Pivot
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev SelectedExponents (mask : Finset ι) := ↥mask → ℕ
abbrev ExcludedExponents (mask : Finset ι) := {i : ι // i ∉ mask} → ℕ

def maskSourceEquiv (mask : Finset ι) :
    (ι → ℕ) ≃ SelectedExponents mask × ExcludedExponents mask :=
  Equiv.piEquivPiSubtypeProd (fun i => i ∈ mask) (fun _ => ℕ)

def maskedSourceInsert (mask : Finset ι) (z : SelectedExponents mask)
    (outside : ExcludedExponents mask) : ι → ℕ :=
  (maskSourceEquiv mask).symm (z, outside)

theorem maskedSourceInsert_selected (mask : Finset ι) (z : SelectedExponents mask)
    (outside : ExcludedExponents mask) (i : ↥mask) :
    maskedSourceInsert mask z outside i = z i := by
  change (if h : (i : ι) ∈ mask then z ⟨i, h⟩ else outside ⟨i, h⟩) = z i
  simp only [dif_pos i.property]

theorem maskedSourceInsert_excluded (mask : Finset ι) (z : SelectedExponents mask)
    (outside : ExcludedExponents mask) (i : {i : ι // i ∉ mask}) :
    maskedSourceInsert mask z outside i = outside i := by
  change (if h : (i : ι) ∈ mask then z ⟨i, h⟩ else outside ⟨i, h⟩) = outside i
  simp only [dif_neg i.property]

theorem poisson_mask_weight_factor (mu : ι → ℝ) (mask : Finset ι) (x : ι → ℕ) :
    poissonProductWeight mu x =
      poissonProductWeight (fun i : ↥mask => mu i) (fun i => x i) *
        poissonProductWeight (fun i : {i : ι // i ∉ mask} => mu i) (fun i => x i) := by
  unfold poissonProductWeight finiteProductWeight
  change (∏ i : ι, poissonWeight (mu i) (x i)) =
    (∏ i : ↥mask, poissonWeight (mu i) (x i)) *
      (∏ i : {i : ι // i ∉ mask}, poissonWeight (mu i) (x i))
  rw [Finset.prod_coe_sort mask (fun i => poissonWeight (mu i) (x i))]
  rw [← Finset.prod_subtype (p := fun i => i ∉ mask) maskᶜ (by simp)
    (fun i => poissonWeight (mu i) (x i))]
  exact (Finset.prod_mul_prod_compl mask (fun i => poissonWeight (mu i) (x i))).symm

/-- Exact integration over all excluded coordinates, without a finite
truncation of the Poisson variables. -/
theorem poisson_mask_event_mass {mu : ι → ℝ} (hmu : ∀ i, 0 ≤ mu i)
    (mask : Finset ι) (E : Set (ι → ℕ)) :
    weightedEventMass (poissonProductWeight mu) E =
      ∑' outside : ExcludedExponents mask,
        poissonProductWeight (fun i : {i : ι // i ∉ mask} => mu i) outside *
          weightedEventMass (poissonProductWeight fun i : ↥mask => mu i)
            {z | maskedSourceInsert mask z outside ∈ E} := by
  let e := (maskSourceEquiv mask).trans (Equiv.prodComm _ _)
  let v := poissonProductWeight (fun i : {i : ι // i ∉ mask} => mu i)
  let w := poissonProductWeight (fun i : ↥mask => mu i)
  let p : ExcludedExponents mask × SelectedExponents mask → ℝ := fun x => v x.1 * w x.2
  have hp : HasSum p 1 := by
    have hv := hasSum_poissonProductWeight (fun i : {i : ι // i ∉ mask} => hmu i)
    have hw := hasSum_poissonProductWeight (fun i : ↥mask => hmu i)
    have hh := hv.mul hw (hv.summable.mul_of_nonneg hw.summable
      (poissonProductWeight_nonneg fun i : {i : ι // i ∉ mask} => hmu i)
      (poissonProductWeight_nonneg fun i : ↥mask => hmu i))
    simpa only [mul_one] using hh
  have he : p ∘ e = poissonProductWeight mu := by
    funext x
    change v (fun i => x i) * w (fun i => x i) = _
    rw [poisson_mask_weight_factor mu mask]
    exact mul_comm _ _
  have hE : e ⁻¹' (e.symm ⁻¹' E) = E := by ext x; simp
  have hmass := weightedEventMass_equiv e p (e.symm ⁻¹' E)
  rw [he, hE] at hmass
  rw [hmass]
  unfold weightedEventMass
  rw [(hp.summable.indicator (e.symm ⁻¹' E)).tsum_prod]
  apply tsum_congr
  intro outside
  rw [← tsum_mul_left]
  apply tsum_congr
  intro z
  have hinv : e.symm (outside, z) = maskedSourceInsert mask z outside := rfl
  simp only [Set.indicator_apply, Set.mem_preimage, Set.mem_setOf_eq, hinv]
  by_cases hz : maskedSourceInsert mask z outside ∈ E <;> simp [hz, p, v, w]

variable {α γ : Type*} [DecidableEq α] [DecidableEq γ]

/-- A local selected-source estimate, uniform over the frozen outside
realization, gives the full fixed-ambient joint estimate. -/
theorem poisson_mask_joint_bound {mu : ι → ℝ} (hmu : ∀ i, 0 ≤ mu i)
    (mask : Finset ι) (code : ExcludedExponents mask → SelectedExponents mask → α)
    (coarse : SelectedExponents mask → γ) (cap : γ → ℝ)
    (hlocal : ∀ outside c e,
      weightedEventMass (poissonProductWeight fun i : ↥mask => mu i)
        {z | code outside z = c ∧ coarse z = e} ≤
      weightedEventMass (poissonProductWeight fun i : ↥mask => mu i)
        {z | coarse z = e} * cap e) (c : α) (e : γ) :
    weightedEventMass (poissonProductWeight mu)
      {x | code (fun i => x i) (fun i => x i) = c ∧ coarse (fun i => x i) = e} ≤
    weightedEventMass (poissonProductWeight mu) {x | coarse (fun i => x i) = e} * cap e := by
  let outsideWeight := poissonProductWeight (fun i : {i : ι // i ∉ mask} => mu i)
  let selectedWeight := poissonProductWeight (fun i : ↥mask => mu i)
  have hnorm := hasSum_poissonProductWeight (fun i : {i : ι // i ∉ mask} => hmu i)
  have hcoarse : weightedEventMass (poissonProductWeight mu) {x | coarse (fun i => x i) = e} =
      weightedEventMass selectedWeight {z | coarse z = e} := by
    rw [poisson_mask_event_mass hmu mask]
    simp_rw [Set.mem_setOf_eq, maskedSourceInsert_selected]
    rw [tsum_mul_right, hnorm.tsum_eq, one_mul]
  rw [hcoarse, poisson_mask_event_mass hmu mask]
  simp_rw [Set.mem_setOf_eq, maskedSourceInsert_selected, maskedSourceInsert_excluded]
  have hsleft : Summable (fun outside : ExcludedExponents mask => outsideWeight outside *
      weightedEventMass selectedWeight {z | code outside z = c ∧ coarse z = e}) := by
    apply Summable.of_nonneg_of_le
      (fun outside => mul_nonneg
        (poissonProductWeight_nonneg (fun i : {i : ι // i ∉ mask} => hmu i) outside)
        (weightedEventMass_nonneg (poissonProductWeight_nonneg fun i : ↥mask => hmu i) _))
      (fun outside => ?_) hnorm.summable
    exact (mul_le_mul_of_nonneg_left
      (weightedEventMass_le_one (poissonProductWeight_nonneg fun i : ↥mask => hmu i)
        (hasSum_poissonProductWeight fun i : ↥mask => hmu i) _)
      (poissonProductWeight_nonneg (fun i : {i : ι // i ∉ mask} => hmu i) outside)).trans_eq
        (mul_one _)
  calc
    _ ≤ ∑' outside : ExcludedExponents mask, outsideWeight outside *
      (weightedEventMass selectedWeight {z | coarse z = e} * cap e) :=
      Summable.tsum_le_tsum (fun outside => mul_le_mul_of_nonneg_left
        (hlocal outside c e)
        (poissonProductWeight_nonneg (fun i : {i : ι // i ∉ mask} => hmu i) outside))
        hsleft (hnorm.summable.mul_right _)
    _ = _ := by rw [tsum_mul_right, hnorm.tsum_eq, one_mul]

/-- The actual finite sum on a W-dependent mask, including a completely
arbitrary function of the excluded coordinates. -/
def maskedPowerValue {β : Type*} (a B : ℕ) (position : ι → ℕ)
    (mask : β → Finset ι) (extra : β → ι → ℕ)
    (outside : ∀ w, ExcludedExponents (mask w) → ℝ) (w : β) (x : ι → ℕ) : ℝ :=
  outside w (fun i => x i) +
    ∑ i : ↥(mask w), (a : ℝ) ^ (x i + extra w i) / (B : ℝ) ^ position i

theorem maskedPowerValue_insert {β : Type*} (a B : ℕ) (position : ι → ℕ)
    (mask : β → Finset ι) (extra : β → ι → ℕ)
    (outside : ∀ w, ExcludedExponents (mask w) → ℝ) (w : β)
    (z : SelectedExponents (mask w)) (y : ExcludedExponents (mask w)) :
    maskedPowerValue a B position mask extra outside w (maskedSourceInsert (mask w) z y) =
      outside w y + ∑ i : ↥(mask w), (a : ℝ) ^ (z i + extra w i) / (B : ℝ) ^ position i := by
  unfold maskedPowerValue
  simp_rw [maskedSourceInsert_selected, maskedSourceInsert_excluded]

/-- Thus an excluded-coordinate term remains literally constant under every
reassignment of the selected exponents. -/
theorem masked_outside_fixed {β : Type*} (mask : β → Finset ι)
    (outside : ∀ w, ExcludedExponents (mask w) → ℝ) (w : β)
    (z z' : SelectedExponents (mask w)) (y : ExcludedExponents (mask w)) :
    outside w (fun i => maskedSourceInsert (mask w) z y i) =
      outside w (fun i => maskedSourceInsert (mask w) z' y i) := by
  simp_rw [maskedSourceInsert_excluded]

end
end LambertDigits.Digits.Foundation.EntropyTransfer
