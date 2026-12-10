import LambertDigits.Additive.Model.TameField
import LambertDigits.Additive.Model.TameCoupling
import LambertDigits.Arithmetic.Model.ModelConnection

/-!
# The concrete coupled reading field for tame additive functions

The full Poisson field is retained; only the arithmetic remainder
is set to zero on unread coordinates. The general theorems on additive
budget data, absolute continuity, and atoms are reused directly.
The function f enters the concrete target list.
-/

noncomputable section
open Finset LambertDigits.Arithmetic.Model
open scoped BigOperators Classical

namespace LambertDigits.Additive.Model.TameModel

open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray

set_option backward.isDefEq.respectTransparency false

/-- The mask is determined from the initial class before reading. -/
def read (C : ℕ) (Y η : ℝ) (gut : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) (t : ℕ) : Prop :=
  retained Y gut s t ∧
    (shiftIncidences (words Y η) (TameParameters.LPrime C Y) s.val t).Nonempty

def readOffsets (C : ℕ) (Y η : ℝ) (gut : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) : Finset ℕ :=
  (TameParameters.candidates C Y).filter (read C Y η gut s)

theorem unread_list (f : ℕ → ℕ) (C : ℕ) (Y η : ℝ)
    (gut : Fin (Q Y) → Prop) (s : Fin (Q Y)) (i : Fin (k C Y))
    (h : ¬read C Y η gut s i.val) (y : ℕ) :
    list f C Y η gut s i y = ∅ := by
  by_cases hb : retained Y gut s i.val
  · have hinc : shiftIncidences (words Y η) (TameParameters.LPrime C Y)
        s.val i.val = ∅ :=
      not_nonempty_iff_eq_empty.mp (fun hi => h ⟨hb, hi⟩)
    change encodeList (words Y η) (TameParameters.x0 C Y) (ell Y)
      (rawTargetList (words Y η) (TameParameters.x0 C Y) (ell Y)
        (TameParameters.LPrime C Y) s.val (kappa f Y s)
        (retained Y gut s) i.val y) = ∅
    rw [rawTargetList, if_pos hb, hinc]
    simp only [image_empty, filter_empty, encode_list_empty]
  · change encodeList (words Y η) (TameParameters.x0 C Y) (ell Y)
      (rawTargetList (words Y η) (TameParameters.x0 C Y) (ell Y)
        (TameParameters.LPrime C Y) s.val (kappa f Y s)
        (retained Y gut s) i.val y) = ∅
    rw [rawTargetList, if_neg hb, encode_list_empty]

/-- The change of coordinates preserves every natural-number offset. -/
def poissonPathEquiv (C : ℕ) (Y : ℝ) :
    (TameParameters.Offset C Y → ℕ) ≃ (Fin (k C Y) → ℕ) where
  toFun z i := z (offsetEquiv C Y i)
  invFun z t := z ((offsetEquiv C Y).symm t)
  left_inv := by intro z; funext t; rfl
  right_inv := by intro z; funext i; rfl

/-- Only the remainder is masked. The entire Z field remains independent. -/
def remainderPath (C : ℕ) (Y η : ℝ) (gut : Fin (Q Y) → Prop) (s : Fin (Q Y))
    (n : ℕ) (i : Fin (k C Y)) : ℕ :=
  if read C Y η gut s i.val then remainderCount Y n i.val else 0

theorem remainder_path_le (C : ℕ) (Y η : ℝ) (gut : Fin (Q Y) → Prop) (s : Fin (Q Y))
    (n : ℕ) (i : Fin (k C Y)) : remainderPath C Y η gut s n i ≤ w Y := by
  unfold remainderPath
  split_ifs
  · exact Nat.min_le_left _ _
  · exact Nat.zero_le _

theorem remainder_path_zero (C : ℕ) (Y η : ℝ) (gut : Fin (Q Y) → Prop) (s : Fin (Q Y))
    (i : Fin (k C Y)) (hi : ¬read C Y η gut s i.val) (n : ℕ) :
    remainderPath C Y η gut s n i = 0 := by simp only [remainderPath, if_neg hi]

def modelShared (C : ℕ) (Y η : ℝ) (gut : Fin (Q Y) → Prop) (s : Fin (Q Y))
    (K : TameParameters.ModelCoupling C Y s) :
    DiscreteDistribution ((Fin (k C Y) → ℕ) × (Fin (k C Y) → ℕ)) :=
  K.law.image (fun nz => (poissonPathEquiv C Y nz.2, remainderPath C Y η gut s nz.1))

def modelZ (C : ℕ) (Y : ℝ) (_i : Fin (k C Y)) : DiscreteDistribution ℕ :=
  poissonDistribution (poissonMean Y) (poisson_mean_nonneg Y)

theorem model_coupling_arith_image (C : ℕ) (Y : ℝ) (s : Fin (Q Y))
    (K : TameParameters.ModelCoupling C Y s) (n : ℕ) :
    (K.law.image Prod.fst).mass n = sampleWeight Y s n := by
  rw [DiscreteDistribution.image_fst_mass]
  exact K.arith_marginal n

theorem model_coupling_on_class (C : ℕ) (Y : ℝ) (s : Fin (Q Y))
    (K : TameParameters.ModelCoupling C Y s) (nz : ℕ × (TameParameters.Offset C Y → ℕ))
    (hnz : K.law.mass nz ≠ 0) : nz.1 ∈ classSample Y s := by
  have hm : (K.law.image Prod.fst).mass nz.1 ≠ 0 :=
    (DiscreteDistribution.image_mass_ne_zero_iff K.law Prod.fst nz.1).mpr
      ⟨nz, rfl, hnz⟩
  rw [model_coupling_arith_image] at hm
  by_contra hn
  exact hm (by simp [sampleWeight, hn])

theorem model_shared_z (C : ℕ) (Y η : ℝ) (gut : Fin (Q Y) → Prop) (s : Fin (Q Y))
    (K : TameParameters.ModelCoupling C Y s) (z : Fin (k C Y) → ℕ) :
    (∑' w, (modelShared C Y η gut s K).mass (z, w)) =
      ∏ i, (modelZ C Y i).mass (z i) := by
  calc
    _ = ((modelShared C Y η gut s K).image Prod.fst).mass z :=
      (DiscreteDistribution.image_fst_mass _ _).symm
    _ = (K.law.image (fun nz => poissonPathEquiv C Y nz.2)).mass z :=
      DiscreteDistribution.image_composition_mass _ _ _ _
    _ = ((K.law.image Prod.snd).image (poissonPathEquiv C Y)).mass z :=
      (DiscreteDistribution.image_composition_mass _ _ _ _).symm
    _ = (K.law.image Prod.snd).mass ((poissonPathEquiv C Y).symm z) :=
      DiscreteDistribution.image_equiv_mass _ _ _
    _ = ∑' n, K.law.mass (n, (poissonPathEquiv C Y).symm z) :=
      DiscreteDistribution.image_snd_mass _ _
    _ = ∏ t : TameParameters.Offset C Y, poissonMass (poissonMean Y)
        ((poissonPathEquiv C Y).symm z t) := K.poisson_marginal _
    _ = ∏ i, (modelZ C Y i).mass (z i) :=
      Fintype.prod_equiv (offsetEquiv C Y).symm _ _ (fun _ => rfl)

theorem model_shared_support (C : ℕ) (Y η : ℝ) (gut : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) (K : TameParameters.ModelCoupling C Y s)
    (zw : (Fin (k C Y) → ℕ) × (Fin (k C Y) → ℕ))
    (hzw : (modelShared C Y η gut s K).mass zw ≠ 0) (i : Fin (k C Y)) :
    zw.2 i ≤ w Y := by
  obtain ⟨nz, hnz, _⟩ := (DiscreteDistribution.image_mass_ne_zero_iff K.law
    (fun nz => (poissonPathEquiv C Y nz.2, remainderPath C Y η gut s nz.1)) zw).mp hzw
  rw [← hnz]
  exact remainder_path_le C Y η gut s nz.1 i

/-- The model contract of Lemma supplies the S-B data without any
additional independence or entropy input.
-/
def budgetData (C : ℕ) (Y η : ℝ) (gut : Fin (Q Y) → Prop) (s : Fin (Q Y))
    (K : TameParameters.ModelCoupling C Y s) : BudgetData (k C Y) :=
  budgetDataFromAdditive (modelShared C Y η gut s K) (modelZ C Y)
    (model_shared_z C Y η gut s K) (w Y) (model_shared_support C Y η gut s K)

theorem budget_data_raw_ac (C : ℕ) (Y η : ℝ) (gut : Fin (Q Y) → Prop) (s : Fin (Q Y))
    (K : TameParameters.ModelCoupling C Y s) (x : Fin (k C Y) → ℕ)
    (hx : (budgetData C Y η gut s K).X.mass x ≠ 0) (i : Fin (k C Y)) :
    ((budgetData C Y η gut s K).q i).mass (x i) ≠ 0 :=
  budget_data_from_additive_raw_ac _ _ (model_shared_z C Y η gut s K) x hx i

theorem budget_data_w_support (C : ℕ) (Y η : ℝ) (gut : Fin (Q Y) → Prop) (s : Fin (Q Y))
    (K : TameParameters.ModelCoupling C Y s) (i : Fin (k C Y)) (j : ℕ) (hj : w Y < j) :
    ((budgetData C Y η gut s K).W i).mass j = 0 :=
  remainder_law_support _ (model_shared_support C Y η gut s K) i j hj

theorem budget_data_x_image (C : ℕ) (Y η : ℝ) (gut : Fin (Q Y) → Prop) (s : Fin (Q Y))
    (K : TameParameters.ModelCoupling C Y s) (x : Fin (k C Y) → ℕ) :
    (budgetData C Y η gut s K).X.mass x =
      (K.law.image (fun nz i => poissonPathEquiv C Y nz.2 i +
        remainderPath C Y η gut s nz.1 i)).mass x :=
  DiscreteDistribution.image_composition_mass _ _ _ _

theorem list_masked_remainder (f : ℕ → ℕ) (C : ℕ) (Y η : ℝ) (gut : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) (i : Fin (k C Y)) (n z : ℕ) :
    list f C Y η gut s i (z + remainderPath C Y η gut s n i) =
      list f C Y η gut s i (z + remainderCount Y n i.val) := by
  by_cases hi : read C Y η gut s i.val
  · simp only [remainderPath, if_pos hi]
  · rw [unread_list f C Y η gut s i hi, unread_list f C Y η gut s i hi]

theorem budget_data_w_image (C : ℕ) (Y η : ℝ) (gut : Fin (Q Y) → Prop) (s : Fin (Q Y))
    (K : TameParameters.ModelCoupling C Y s) (i : Fin (k C Y)) (j : ℕ) :
    ((budgetData C Y η gut s K).W i).mass j =
      (K.law.image (fun nz => remainderPath C Y η gut s nz.1 i)).mass j :=
  DiscreteDistribution.image_composition_mass _ _ _ _

theorem budget_data_w_unread (C : ℕ) (Y η : ℝ) (gut : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) (K : TameParameters.ModelCoupling C Y s) (i : Fin (k C Y))
    (hi : ¬read C Y η gut s i.val) (j : ℕ) :
    ((budgetData C Y η gut s K).W i).mass j = if j = 0 then 1 else 0 := by
  rw [budget_data_w_image]
  have heq : (fun nz : ℕ × (TameParameters.Offset C Y → ℕ) => remainderPath C Y η gut s nz.1 i) =
      (fun _ => 0) := funext (fun nz => remainder_path_zero C Y η gut s i hi nz.1)
  rw [heq]
  by_cases hj : j = 0 <;>
    simpa only [hj, if_true, if_false] using
      (DiscreteDistribution.image_constant K.law 0 j)

theorem budget_data_q_atom_le (C : ℕ) (Y η : ℝ) (gut : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) (K : TameParameters.ModelCoupling C Y s) (a : ℝ)
    (ha : ∀ z, poissonMass (poissonMean Y) z ≤ a) (i : Fin (k C Y)) (y : ℕ) :
    ((budgetData C Y η gut s K).q i).mass y ≤ a :=
  DiscreteDistribution.additions_image_atom_le _ _ a ha y

/-- The concrete reading field from the model couplings of all initial classes. -/
def modelField (f : ℕ → ℕ) (C : ℕ) (Y η : ℝ)
    (gut : Fin (Q Y) → Prop)
    (K : ∀ s : Fin (Q Y), TameParameters.ModelCoupling C Y s) :
    ReadField (Fin (Q Y)) (TameParameters.J C Y η) (k C Y) :=
  field f C Y η gut (fun s => (budgetData C Y η gut s (K s)).X)
    (fun s => (budgetData C Y η gut s (K s)).q)
    (fun s => budget_data_raw_ac C Y η gut s (K s))

theorem model_field_is_list_projection (f : ℕ → ℕ) (C : ℕ) (Y η : ℝ)
    (gut : Fin (Q Y) → Prop)
    (K : ∀ s : Fin (Q Y), TameParameters.ModelCoupling C Y s) :
    isListProjection (modelField f C Y η gut K)
      (fun s => (budgetData C Y η gut s (K s)).X)
      (fun s => (budgetData C Y η gut s (K s)).q) (list f C Y η gut) :=
  field_is_list_projection _ _ _ _ _ _ _ _

theorem model_field_geometry {f : ℕ → ℕ} (hf : additive f) (C : ℕ)
    (hC : ∀ p v : ℕ, p.Prime → 1 ≤ v → f (p ^ v) ≤ C * v)
    (Y η : ℝ) (hη : η ≤ 1 / 2)
    (hdQ : ∀ d : ℕ, 0 < d → d ≤ D Y → d ∣ Q Y)
    (gut : Fin (Q Y) → Prop)
    (K : ∀ s : Fin (Q Y), TameParameters.ModelCoupling C Y s) :
    Geometry (modelField f C Y η gut K) (TameParameters.I C Y η)
      (codegree C Y) (mStar Y) (arrayMultiplicity C Y η gut) :=
  geometry hf C hC Y η hη hdQ gut _ _ _

theorem model_field_intensity_le {f : ℕ → ℕ} (hf : additive f) (C : ℕ)
    (hC : ∀ p v : ℕ, p.Prime → 1 ≤ v → f (p ^ v) ≤ C * v)
    (Y η : ℝ) (hη : η ≤ 1 / 2)
    (hdQ : ∀ d : ℕ, 0 < d → d ≤ D Y → d ∣ Q Y)
    (gut : Fin (Q Y) → Prop)
    (K : ∀ s : Fin (Q Y), TameParameters.ModelCoupling C Y s) :
    (modelField f C Y η gut K).b ≤
      (TameParameters.I C Y η : ℝ) / TameParameters.J C Y η :=
  intensity_le hf C hC Y η hη hdQ gut _ _ _

#print axioms model_shared_z
#print axioms budget_data_raw_ac
#print axioms budget_data_q_atom_le
#print axioms model_field_geometry
#print axioms model_field_intensity_le

end LambertDigits.Additive.Model.TameModel
