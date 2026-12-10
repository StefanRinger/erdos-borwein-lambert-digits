import LambertDigits.Additive.Model.TameArray
import LambertDigits.Additive.Model.TameParameters
import LambertDigits.Arithmetic.Model.ListProjection

/-!
# Concrete lists and fields of the tame plus model

The boundary depends on C; the model height is the actual value f(A_t/d).
Initial weights remain unchanged, including on excluded classes.
The discrete laws left arbitrary here are made concrete in the coupling adapter.
-/

noncomputable section
open Finset Filter LambertDigits.Arithmetic.Model
open scoped BigOperators Classical Topology

namespace LambertDigits.Additive.Model.TameModel

open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray

def k (C : ℕ) (Y : ℝ) : ℕ := D Y * (TameParameters.LPrime C Y + 1) + 1

def codegree (C : ℕ) (Y : ℝ) : ℕ := 2 * (C * smallBudget Y) + 1

def kappa (f : ℕ → ℕ) (Y : ℝ) (s : Fin (Q Y)) : ℕ → ℕ → ℕ :=
  modelKappa f (smallPartial Y s)

def list (f : ℕ → ℕ) (C : ℕ) (Y η : ℝ) (gut : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) (i : Fin (k C Y)) (y : ℕ) : Finset (Fin (TameParameters.J C Y η)) :=
  targetList (words Y η) (TameParameters.x0 C Y) (ell Y)
    (TameParameters.LPrime C Y) s.val (kappa f Y s) (retained Y gut s) i.val y

def admissible (f : ℕ → ℕ) (C : ℕ) (Y η : ℝ) (gut : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) (i : Fin (k C Y)) :
    Finset (Finset (Fin (TameParameters.J C Y η))) :=
  admissibleLists (words Y η) (TameParameters.x0 C Y) (ell Y)
    (TameParameters.LPrime C Y) s.val (kappa f Y s) (retained Y gut s) i.val

def arrayMultiplicity (C : ℕ) (Y η : ℝ) (gut : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) (i : Fin (k C Y)) : ℕ :=
  listsMultiplicity (words Y η) (TameParameters.LPrime C Y) s.val
    (retained Y gut s) i.val

/-- The index change preserves all offsets. -/
def offsetEquiv (C : ℕ) (Y : ℝ) : Fin (k C Y) ≃ TameParameters.Offset C Y where
  toFun i := ⟨i.val, mem_range.mpr i.isLt⟩
  invFun t := ⟨t.val, mem_range.mp t.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem offsetEquiv_val (C : ℕ) (Y : ℝ) (i : Fin (k C Y)) :
    (offsetEquiv C Y i).val = i.val := rfl

theorem list_admissible (f : ℕ → ℕ) (C : ℕ) (Y η : ℝ)
    (gut : Fin (Q Y) → Prop) (s : Fin (Q Y)) (i : Fin (k C Y)) (y : ℕ) :
    list f C Y η gut s i y ∈ admissible f C Y η gut s i :=
  mem_admissible_lists_iff.mpr ⟨y, rfl⟩

theorem list_one_read_value (f : ℕ → ℕ) (C : ℕ) (Y η : ℝ)
    (gut : Fin (Q Y) → Prop) (s : Fin (Q Y)) (i : Fin (k C Y))
    {a : Fin (TameParameters.J C Y η)} {y y' : ℕ}
    (hy : a ∈ list f C Y η gut s i y)
    (hy' : a ∈ list f C Y η gut s i y') : y = y' :=
  target_list_one_read_value (fun _ hd => dilations_pos hd) hy hy'

def field (f : ℕ → ℕ) (C : ℕ) (Y η : ℝ) (gut : Fin (Q Y) → Prop)
    (p : Fin (Q Y) → DiscreteDistribution (Fin (k C Y) → ℕ))
    (q : Fin (Q Y) → Fin (k C Y) → DiscreteDistribution ℕ)
    (hll : ∀ s x, (p s).mass x ≠ 0 → ∀ i, (q s i).mass (x i) ≠ 0) :
    ReadField (Fin (Q Y)) (TameParameters.J C Y η) (k C Y) :=
  readFieldFromDiscreteLaws (initialDistribution Y) p q
    (list f C Y η gut) (admissible f C Y η gut) (list_admissible f C Y η gut) hll

theorem field_is_list_projection (f : ℕ → ℕ) (C : ℕ) (Y η : ℝ)
    (gut : Fin (Q Y) → Prop)
    (p : Fin (Q Y) → DiscreteDistribution (Fin (k C Y) → ℕ))
    (q : Fin (Q Y) → Fin (k C Y) → DiscreteDistribution ℕ)
    (hll : ∀ s x, (p s).mass x ≠ 0 → ∀ i, (q s i).mass (x i) ≠ 0) :
    isListProjection (field f C Y η gut p q hll) p q (list f C Y η gut) :=
  read_field_from_discrete_laws_is_list_projection (initialDistribution Y) p q
    (list f C Y η gut) (admissible f C Y η gut) (list_admissible f C Y η gut) hll

theorem cell_count_per_class (C : ℕ) (Y η : ℝ) :
    (cells (words Y η) (TameParameters.x0 C Y) (ell Y)).card =
      TameParameters.J C Y η := card_cells _ _ _

theorem bad_class_empty_lists (f : ℕ → ℕ) (C : ℕ) (Y η : ℝ)
    (gut : Fin (Q Y) → Prop) (s : Fin (Q Y)) (hs : ¬gut s)
    (i : Fin (k C Y)) (y : ℕ) : list f C Y η gut s i y = ∅ := by
  have hnot : ¬retained Y gut s i.val := fun h => hs h.1
  simp [list, targetList, rawTargetList, hnot]
  rfl

theorem initial_weights_unchanged (f : ℕ → ℕ) (C : ℕ) (Y η : ℝ)
    (gut : Fin (Q Y) → Prop)
    (p : Fin (Q Y) → DiscreteDistribution (Fin (k C Y) → ℕ))
    (q : Fin (Q Y) → Fin (k C Y) → DiscreteDistribution ℕ)
    (hll : ∀ s x, (p s).mass x ≠ 0 → ∀ i, (q s i).mass (x i) ≠ 0)
    (s : Fin (Q Y)) : (field f C Y η gut p q hll).π s = initialWeight Y s := rfl

theorem geometry {f : ℕ → ℕ} (hf : additive f) (C : ℕ)
    (hC : ∀ p v : ℕ, p.Prime → 1 ≤ v → f (p ^ v) ≤ C * v)
    (Y η : ℝ) (hη : η ≤ 1 / 2)
    (hdQ : ∀ d : ℕ, 0 < d → d ≤ D Y → d ∣ Q Y)
    (gut : Fin (Q Y) → Prop)
    (p : Fin (Q Y) → DiscreteDistribution (Fin (k C Y) → ℕ))
    (q : Fin (Q Y) → Fin (k C Y) → DiscreteDistribution ℕ)
    (hll : ∀ s x, (p s).mass x ≠ 0 → ∀ i, (q s i).mass (x i) ≠ 0) :
    Geometry (field f C Y η gut p q hll) (TameParameters.I C Y η)
      (codegree C Y) (mStar Y) (arrayMultiplicity C Y η gut) := by
  apply geometry_tame_array hf hC
    (fun _ hd => dilations_pos hd)
    (fun _ hd => dilations_le hd)
    (dilations_subset_half (D Y) hη)
    Fin.val gut (smallPartial Y)
    (fun s t => (small_partial_pos Y s t).ne')
    (fun s d hd t hdt => dvd_small_partial Y s d t
      (hdQ d (dilations_pos hd) (dilations_le hd)) hdt)
  intro s i
  rfl

theorem intensity_le {f : ℕ → ℕ} (hf : additive f) (C : ℕ)
    (hC : ∀ p v : ℕ, p.Prime → 1 ≤ v → f (p ^ v) ≤ C * v)
    (Y η : ℝ) (hη : η ≤ 1 / 2)
    (hdQ : ∀ d : ℕ, 0 < d → d ≤ D Y → d ∣ Q Y)
    (gut : Fin (Q Y) → Prop)
    (p : Fin (Q Y) → DiscreteDistribution (Fin (k C Y) → ℕ))
    (q : Fin (Q Y) → Fin (k C Y) → DiscreteDistribution ℕ)
    (hll : ∀ s x, (p s).mass x ≠ 0 → ∀ i, (q s i).mass (x i) ≠ 0) :
    (field f C Y η gut p q hll).b ≤
      (TameParameters.I C Y η : ℝ) / TameParameters.J C Y η :=
  ReadField.b_le_incidences (geometry hf C hC Y η hη hdQ gut p q hll)

theorem k_one (Y : ℝ) : k 1 Y = PaperArray.k Y := by
  simp only [k, TameParameters.LPrime_one, PaperArray.k]

theorem kappa_omega (Y : ℝ) (s : Fin (Q Y)) :
    kappa LambertDigits.Arithmetic.Model.omega Y s = PaperArray.kappa Y s := rfl

#print axioms field_is_list_projection
#print axioms bad_class_empty_lists
#print axioms geometry
#print axioms intensity_le

end LambertDigits.Additive.Model.TameModel
