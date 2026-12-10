import LambertDigits.NumberFields.Binary.Law.SourceCoupling

/-! # The real weighted source budget with only its remainder masked

The independent class source is kept at every candidate. Entropy is
charged only for the capped arithmetic remainder at read positions.
-/
noncomputable section
open Finset LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.DiscreteDistribution
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Additive.Model.TameModel
open scoped Classical BigOperators
namespace LambertDigits.NumberFields.Binary.Law.WeightedSourceModel
variable {ι : Type} [Fintype ι]
set_option backward.isDefEq.respectTransparency false

/-- A fixed bound for every integer class weight. -/
def weightBound (weight : ι → ℕ) : ℕ := Finset.univ.sup weight

theorem weight_le_bound (weight : ι → ℕ) (i : ι) : weight i ≤ weightBound weight :=
  Finset.le_sup (Finset.mem_univ i)

/-- The original remainder cutoff multiplied only by a fixed weight bound. -/
def cap (weight : ι → ℕ) (Y : ℝ) : ℕ := weightBound weight * w Y

/-- Enlarging the remainder alphabet costs only this fixed factor in entropy. -/
theorem log_cap_le (weight : ι → ℕ) (Y : ℝ) :
    Real.log (cap weight Y + 1) ≤ (weightBound weight : ℝ) * Real.log (w Y + 1) := by
  have hb := Real.mul_add_one_le_add_one_pow (Nat.cast_nonneg (w Y) : (0 : ℝ) ≤ w Y)
    (weightBound weight)
  have hh := Real.log_le_log (by positivity : (0 : ℝ) < (w Y : ℝ) * weightBound weight + 1) hb
  rw [Real.log_pow] at hh
  simpa only [cap, Nat.cast_mul, mul_comm] using hh

/-- The actual weighted prime contribution above the sieve window, capped only at the end. -/
def rest (P₀ : Set ℕ) (color : ℕ → ι) (weight : ι → ℕ) (Y : ℝ) (n v : ℕ) : ℕ :=
  min (cap weight Y) (∑ p ∈ (n + v).primeFactors.filter
    (fun p => p ∈ P₀ ∧ windowUpper Y < (p : ℝ)), weight (color p))

/-- The mask is fixed before a source coordinate is read. -/
def remainderPath (P₀ : Set ℕ) (color : ℕ → ι) (weight : ι → ℕ) (C : ℕ) (Y : ℝ)
    (mask : Fin (k C Y) → Prop) (n : ℕ) (i : Fin (k C Y)) : ℕ :=
  if mask i then rest P₀ color weight Y n i.val else 0

def shared {P₀ : Set ℕ} {color : ℕ → ι} {C : ℕ} {Y : ℝ} {s : Fin (Q Y)}
    (K : Coupling P₀ color C Y s) (weight : ι → ℕ) (mask : Fin (k C Y) → Prop) :
    DiscreteDistribution ((Fin (k C Y) → ℕ) × (Fin (k C Y) → ℕ)) :=
  K.law.image (fun nz => (path weight C Y nz.2, remainderPath P₀ color weight C Y mask nz.1))

/-- The entire weighted source has its exact independent product marginal. -/
theorem shared_z {P₀ : Set ℕ} {color : ℕ → ι} {C : ℕ} {Y : ℝ} {s : Fin (Q Y)}
    (K : Coupling P₀ color C Y s) (weight : ι → ℕ) (mask : Fin (k C Y) → Prop)
    (z : Fin (k C Y) → ℕ) :
    (∑' v, (shared K weight mask).mass (z, v)) =
      ∏ i, (reference P₀ color weight Y).mass (z i) := by
  rw [← image_fst_mass]
  change ((K.law.image _).image Prod.fst).mass z = _
  rw [image_composition, weighted_source_image K weight]
  rfl

theorem remainder_path_le (P₀ : Set ℕ) (color : ℕ → ι) (weight : ι → ℕ)
    (C : ℕ) (Y : ℝ) (mask : Fin (k C Y) → Prop) (n : ℕ) (i : Fin (k C Y)) :
    remainderPath P₀ color weight C Y mask n i ≤ cap weight Y := by
  unfold remainderPath rest
  split_ifs
  · exact Nat.min_le_left _ _
  · exact Nat.zero_le _

theorem shared_support {P₀ : Set ℕ} {color : ℕ → ι} {C : ℕ} {Y : ℝ} {s : Fin (Q Y)}
    (K : Coupling P₀ color C Y s) (weight : ι → ℕ) (mask : Fin (k C Y) → Prop)
    (zv : (Fin (k C Y) → ℕ) × (Fin (k C Y) → ℕ))
    (hzv : (shared K weight mask).mass zv ≠ 0) (i : Fin (k C Y)) : zv.2 i ≤ cap weight Y := by
  obtain ⟨nz, hnz, _⟩ := (image_mass_ne_zero_iff K.law _ zv).mp hzv
  rw [← hnz]
  exact remainder_path_le P₀ color weight C Y mask nz.1 i

/-- The closed additive budget constructor retains this actual source and remainder. -/
def budgetData {P₀ : Set ℕ} {color : ℕ → ι} {C : ℕ} {Y : ℝ} {s : Fin (Q Y)}
    (K : Coupling P₀ color C Y s) (weight : ι → ℕ) (mask : Fin (k C Y) → Prop) :
    BudgetData (k C Y) :=
  budgetDataFromAdditive (shared K weight mask) (fun _ => reference P₀ color weight Y)
    (shared_z K weight mask) (cap weight Y) (shared_support K weight mask)

theorem budget_data_raw_ac {P₀ : Set ℕ} {color : ℕ → ι} {C : ℕ} {Y : ℝ}
    {s : Fin (Q Y)} (K : Coupling P₀ color C Y s) (weight : ι → ℕ)
    (mask : Fin (k C Y) → Prop) (x : Fin (k C Y) → ℕ)
    (hx : (budgetData K weight mask).X.mass x ≠ 0) (i : Fin (k C Y)) :
    ((budgetData K weight mask).q i).mass (x i) ≠ 0 :=
  budget_data_from_additive_raw_ac _ _ (shared_z K weight mask) x hx i

theorem budget_data_w_support {P₀ : Set ℕ} {color : ℕ → ι} {C : ℕ} {Y : ℝ}
    {s : Fin (Q Y)} (K : Coupling P₀ color C Y s) (weight : ι → ℕ)
    (mask : Fin (k C Y) → Prop) (i : Fin (k C Y)) (j : ℕ) (hj : cap weight Y < j) :
    ((budgetData K weight mask).W i).mass j = 0 :=
  remainder_law_support _ (shared_support K weight mask) i j hj

/-- Unread positions cost no remainder entropy and keep their independent source. -/
theorem budget_data_w_unread {P₀ : Set ℕ} {color : ℕ → ι} {C : ℕ} {Y : ℝ}
    {s : Fin (Q Y)} (K : Coupling P₀ color C Y s) (weight : ι → ℕ)
    (mask : Fin (k C Y) → Prop) (i : Fin (k C Y)) (hi : ¬mask i) (j : ℕ) :
    ((budgetData K weight mask).W i).mass j = if j = 0 then 1 else 0 := by
  have hmass : ((budgetData K weight mask).W i).mass j =
      (K.law.image (fun nz => remainderPath P₀ color weight C Y mask nz.1 i)).mass j :=
    image_composition_mass _ _ _ _
  rw [hmass]
  have heq : (fun nz : ℕ × (LambertDigits.Additive.Model.TameParameters.Offset C Y × ι → ℕ) =>
      remainderPath P₀ color weight C Y mask nz.1 i) = (fun _ => 0) := by
    funext nz
    simp only [remainderPath, if_neg hi]
  rw [heq]
  by_cases hj : j = 0 <;>
    simpa only [hj, if_true, if_false] using image_constant K.law 0 j

/-- Independent addition of the actual remainder preserves the source atom bound. -/
theorem budget_data_q_atom_le {P₀ : Set ℕ} {color : ℕ → ι} {C : ℕ} {Y : ℝ}
    {s : Fin (Q Y)} (K : Coupling P₀ color C Y s) (weight : ι → ℕ)
    (mask : Fin (k C Y) → Prop) {a : ℝ}
    (ha : ∀ z, (reference P₀ color weight Y).mass z ≤ a) (i : Fin (k C Y)) (y : ℕ) :
    ((budgetData K weight mask).q i).mass y ≤ a :=
  additions_image_atom_le _ _ a ha y

#print axioms budget_data_raw_ac
#print axioms budget_data_w_unread
#print axioms budget_data_q_atom_le
end LambertDigits.NumberFields.Binary.Law.WeightedSourceModel
