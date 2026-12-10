import LambertDigits.Additive.GroupedGeometry

/-! # Complete geometry for the actual grouped tame field -/
noncomputable section
open Finset LambertDigits.Arithmetic.Model LambertDigits.Additive.Model
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.Additive.GroupedTame
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Additive.Model.TameModel

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), the
literal grouped hypothetical co-degree has just the fixed diameter overhead. -/
def coDegree (F : Finset ℕ) (C : ℕ) (Y : ℝ) : ℕ :=
  2*(C*smallBudget Y+F.sup id)+1

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), the
original read multiplicity is unchanged by the independent residue. -/
def multiplicity (F : Finset ℕ) (C : ℕ) (Y η : ℝ) (good : Fin (Q Y) → Prop)
    (s : Fin (Q Y)×Fin (patternSpan F)) (i : Fin (k C Y)) : ℕ :=
  arrayMultiplicity C Y η good s.1 i

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), the true
grouped field satisfies every finite geometry field on its original
coupling, for all hypothetical alphabet values. -/
theorem fieldGeometry (F : Finset ℕ) {f : ℕ → ℕ} (hf : additive f) (C : ℕ)
    (hC : ∀p v : ℕ,p.Prime → 1≤v → f (p^v)≤C*v)
    (Y η : ℝ) (hη : η≤1/2)
    (hdQ : ∀d : ℕ,0<d → d≤D Y → d∣Q Y) (good : Fin (Q Y) → Prop)
    (K : ∀a : Fin (Q Y),TameParameters.ModelCoupling C Y a) :
    Geometry (field F f C Y η good K) (TameParameters.I C Y η)
      (coDegree F C Y) (mStar Y) (multiplicity F C Y η good) := by
  have hold := model_field_geometry hf C hC Y η hη hdQ good K
  constructor
  · intro s i z hz
    change z∈alphabet F f C Y η good s i at hz
    obtain ⟨y,rfl⟩ := (memGroupedAlphabet _ _ _ _ _ _ _ _ _ _ _).mp hz
    exact groupedListCardLeMultiplicity _ _ _ _ _ _ _ _ _ _ _
  · intro s
    exact hold.sum s.1
  · intro s i
    exact hold.single s.1 i
  · intro s i j hij z hz z' hz'
    change z∈alphabet F f C Y η good s i at hz
    change z'∈alphabet F f C Y η good s j at hz'
    obtain ⟨y,rfl⟩ := (memGroupedAlphabet _ _ _ _ _ _ _ _ _ _ _).mp hz
    obtain ⟨y',rfl⟩ := (memGroupedAlphabet _ _ _ _ _ _ _ _ _ _ _).mp hz'
    change ((groupedList F (words Y η) (TameParameters.x0 C Y) (ell Y)
      (TameParameters.LPrime C Y) s.1.val (kappa f Y s.1) (retained Y good s.1) s.2 i.val y)∩
      (groupedList F (words Y η) (TameParameters.x0 C Y) (ell Y)
      (TameParameters.LPrime C Y) s.1.val (kappa f Y s.1) (retained Y good s.1) s.2 j.val y')).card≤_
    unfold groupedList
    rw [←encodeGroupedCellsInter,encodeGroupedCellsCard _ _ _ _ _
      (inter_subset_left.trans (groupedRawTargetsSubset _ _ _ _ _ _ _ _ _ _ _))]
    exact groupedTameCoDegree hf hC (fun _ hd => dilations_pos hd)
      (fun _ hd => dilations_le hd) (smallPartial Y s.1)
      (fun v => (small_partial_pos Y s.1 v).ne')
      (fun d hd v hdv => dvd_small_partial Y s.1 d v
        (hdQ d (dilations_pos hd) (dilations_le hd)) hdv)
      s.2 (fun he => hij (Fin.ext he))
  · unfold coDegree
    omega

end LambertDigits.Additive.GroupedTame

#print axioms LambertDigits.Additive.GroupedTame.fieldGeometry
