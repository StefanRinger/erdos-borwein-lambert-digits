import LambertDigits.Binary.ProxyMarkTargets
import LambertDigits.Poisson.Hits.MomentsMarks
import LambertDigits.Arithmetic.Model.CollisionTransfer

/-! # The actual weighted first-moment loss for finite proxy marks -/

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology

namespace LambertDigits.Binary.ProxyMarkLoss
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Poisson.Hits ProxyMarkTargets
set_option backward.isDefEq.respectTransparency false

variable {a q : ℕ} (d : GeneralLocalData a) (sites : Finset ℕ) (k₀ : ℕ) (hq : 0 < q)

abbrev marked (Y η : ℝ) (good : Fin (Q Y) → Prop) (s : Fin (Q Y))
    (i : Fin (k Y)) (y : ℕ) : Finset (Fin (J Y η * size (q := q) d sites k₀)) :=
  ProxyMarkField.markedList q Y η good (sourceLabel d sites k₀ hq Y η) s i y

def sourcePreimage (Y η : ℝ) (s : Fin (Q Y)) (i : Fin (k Y)) (y : ℕ)
    (v : Fin (J Y η * size (q := q) d sites k₀)) : ℕ × ℕ :=
  let c := heightCell Y η (marksCellProjection v)
  (c.1, c.2 + q * (y + kappa Y s c.1 i.val))

theorem sourcePreimage_mem (Y η : ℝ) (good : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) (i : Fin (k Y)) (y : ℕ)
    (v : Fin (J Y η * size (q := q) d sites k₀)) (hv : v ∈ marked d sites k₀ hq Y η good s i y) :
    sourcePreimage d sites k₀ Y η s i y v ∈
      shiftIncidences (words Y η) (LPrime Y) s.val i.val := by
  obtain ⟨b, hb, rfl⟩ := mem_image.mp hv
  let c := heightCell Y η b
  have hraw : c ∈ ProxyLists.rawList q (words Y η) (x0 Y) (ell Y)
      (LPrime Y) s.val (kappa Y s) (retained Y good s) i.val y :=
    (mem_encode_list_iff _ b).mp hb
  obtain ⟨_, hd, _, _, j, hj1, hjL, ht, hland⟩ := ProxyLists.mem_rawList_iff.mp hraw
  change c.2 + q * (y + kappa Y s c.1 i.val) = j at hland
  simp only [sourcePreimage, marks_projection_lift]
  change (c.1, c.2 + q * (y + kappa Y s c.1 i.val)) ∈ _
  rw [hland]
  exact mem_filter.mpr ⟨mem_product.mpr ⟨hd, mem_Icc.mpr ⟨hj1, hjL⟩⟩, ht⟩

theorem sourcePreimage_injOn (Y η : ℝ) (good : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) (i : Fin (k Y)) (y : ℕ) :
    Set.InjOn (sourcePreimage d sites k₀ Y η s i y)
      (marked d sites k₀ hq Y η good s i y : Set (Fin (J Y η * size (q := q) d sites k₀))) := by
  intro v hv v' hv' he
  have hd := congrArg Prod.fst he
  have hj := congrArg Prod.snd he
  dsimp only [sourcePreimage] at hd hj
  have hx : (heightCell Y η (marksCellProjection v)).2 =
      (heightCell Y η (marksCellProjection v')).2 := by
    rw [hd] at hj
    omega
  have hp : marksCellProjection v = marksCellProjection v' := by
    apply (cellsEncoding (words Y η) (x0 Y) (ell Y)).symm.injective
    exact Subtype.ext (Prod.ext hd hx)
  exact marks_list_lift_proj_inj_on _ _ hv hv' hp

theorem target_sourcePreimage (Y η : ℝ) (good : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) (i : Fin (k Y)) (y : ℕ)
    (v : Fin (J Y η * size (q := q) d sites k₀)) (hv : v ∈ marked d sites k₀ hq Y η good s i y) :
    target d sites k₀ hq Y η s v =
      sourceWeight d sites k₀ hq Y s (sourcePreimage d sites k₀ Y η s i y v) := by
  obtain ⟨b, hb, rfl⟩ := mem_image.mp hv
  simpa only [sourcePreimage, marks_projection_lift] using
    target_landing d sites k₀ hq Y η good s i y b hb

theorem list_weighted_loss (hprime : ∀ p ∈ sites, Nat.Prime p)
    (Y η : ℝ) (good : Fin (Q Y) → Prop) (s : Fin (Q Y)) (i : Fin (k Y)) (y : ℕ) :
    0 ≤ (∑ dj ∈ shiftIncidences (words Y η) (LPrime Y) s.val i.val,
      sourceWeight d sites k₀ hq Y s dj) -
      ∑ v ∈ marked d sites k₀ hq Y η good s i y, target d sites k₀ hq Y η s v ∧
    (∑ dj ∈ shiftIncidences (words Y η) (LPrime Y) s.val i.val,
      sourceWeight d sites k₀ hq Y s dj) -
      (∑ v ∈ marked d sites k₀ hq Y η good s i y, target d sites k₀ hq Y η s v) ≤
      ((shiftIncidences (words Y η) (LPrime Y) s.val i.val).card : ℝ) -
        (marked d sites k₀ hq Y η good s i y).card := by
  have hh := weighted_injection_loss (marked d sites k₀ hq Y η good s i y)
    (shiftIncidences (words Y η) (LPrime Y) s.val i.val)
    (sourcePreimage d sites k₀ Y η s i y)
    (sourcePreimage_injOn d sites k₀ hq Y η good s i y)
    (sourcePreimage_mem d sites k₀ hq Y η good s i y)
    (sourceWeight d sites k₀ hq Y s)
    (fun dj _ => (sourceWeight_bounds d sites k₀ hq hprime Y s dj).1)
    (fun dj _ => (sourceWeight_bounds d sites k₀ hq hprime Y s dj).2)
  have he : (∑ v ∈ marked d sites k₀ hq Y η good s i y,
      sourceWeight d sites k₀ hq Y s (sourcePreimage d sites k₀ Y η s i y v)) =
      ∑ v ∈ marked d sites k₀ hq Y η good s i y, target d sites k₀ hq Y η s v :=
    sum_congr rfl (fun v hv => (target_sourcePreimage d sites k₀ hq Y η good s i y v hv).symm)
  rwa [he] at hh

def weightStatistic (Y η : ℝ) (s : Fin (Q Y))
    (x : Fin (k Y) → Finset (Fin (J Y η * size (q := q) d sites k₀))) : ℝ :=
  ∑ i, ∑ v ∈ x i, target d sites k₀ hq Y η s v

theorem path_weighted_loss (hprime : ∀ p ∈ sites, Nat.Prime p)
    (Y η : ℝ) (good : Fin (Q Y) → Prop) (s : Fin (Q Y)) (y : Fin (k Y) → ℕ) :
    0 ≤ sourceWeightSum d sites k₀ hq Y η s -
      weightStatistic d sites k₀ hq Y η s (fun i => marked d sites k₀ hq Y η good s i (y i)) ∧
    sourceWeightSum d sites k₀ hq Y η s -
      weightStatistic d sites k₀ hq Y η s (fun i => marked d sites k₀ hq Y η good s i (y i)) ≤
      (I Y η : ℝ) - hitsSum (fun i => marked d sites k₀ hq Y η good s i (y i)) := by
  have hA := TauArray.incidences_shift_lt Y η s
  have hweight := sum_fin_source_fibers_weighted (incidences (words Y η) (LPrime Y))
    s.val (k Y) hA (sourceWeight d sites k₀ hq Y s)
  have hcard : (∑ i : Fin (k Y),
      ((shiftIncidences (words Y η) (LPrime Y) s.val i.val).card : ℝ)) = I Y η := by
    have hh := sum_fin_source_fibers (incidences (words Y η) (LPrime Y)) s.val (k Y) hA
    rw [card_incidences] at hh
    exact_mod_cast hh
  have h0 := sum_nonneg (s := (univ : Finset (Fin (k Y))))
    (fun i _ => (list_weighted_loss d sites k₀ hq hprime Y η good s i (y i)).1)
  have h1 := sum_le_sum (s := (univ : Finset (Fin (k Y))))
    (fun i _ => (list_weighted_loss d sites k₀ hq hprime Y η good s i (y i)).2)
  simp only [sum_sub_distrib] at h0 h1
  change (∑ i : Fin (k Y), ∑ dj ∈ shiftIncidences (words Y η) (LPrime Y) s.val i.val,
    sourceWeight d sites k₀ hq Y s dj) = sourceWeightSum d sites k₀ hq Y η s at hweight
  rw [hweight] at h0 h1
  rw [hcard] at h1
  exact ⟨h0, by simpa only [weightStatistic, hitsSum, Nat.cast_sum] using h1⟩

theorem path_hit_bound (Y η : ℝ) (good : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) (y : Fin (k Y) → ℕ) :
    hitsSum (fun i => marked d sites k₀ hq Y η good s i (y i)) ≤ I Y η := by
  have hb : (∑ i : Fin (k Y), (marked d sites k₀ hq Y η good s i (y i)).card) ≤ I Y η := by
    calc
      _ ≤ ∑ i : Fin (k Y), listsMultiplicity (words Y η) (LPrime Y) s.val
          (retained Y good s) i.val := by
        apply sum_le_sum
        intro i _
        change (marksListLift _ (ProxyModel.sourceList q Y η good s i (y i))).card ≤ _
        rw [card_marks_list_lift]
        exact ProxyLists.card_list_le _ _ _ _ _ _ _ _ _ _
      _ = ∑ i ∈ range (k Y), listsMultiplicity (words Y η) (LPrime Y) s.val
          (retained Y good s) i := Fin.sum_univ_eq_sum_range _ _
      _ ≤ _ := sum_lists_multiplicity_le _ _ _ _ _
  unfold hitsSum
  exact_mod_cast hb

theorem path_weight_bounds (hprime : ∀ p ∈ sites, Nat.Prime p)
    (Y η : ℝ) (good : Fin (Q Y) → Prop) (s : Fin (Q Y)) (y : Fin (k Y) → ℕ) :
    0 ≤ weightStatistic d sites k₀ hq Y η s (fun i => marked d sites k₀ hq Y η good s i (y i)) ∧
    weightStatistic d sites k₀ hq Y η s (fun i => marked d sites k₀ hq Y η good s i (y i)) ≤ I Y η := by
  constructor
  · exact sum_nonneg fun i _ => sum_nonneg fun v _ => (target_bounds d sites k₀ hq hprime Y η s v).1
  · apply le_trans _ (path_hit_bound d sites k₀ hq Y η good s y)
    unfold weightStatistic
    rw [hits_sum_eq_sum]
    apply sum_le_sum
    intro i _
    calc
      _ ≤ ∑ _v ∈ marked d sites k₀ hq Y η good s i (y i), (1 : ℝ) :=
        sum_le_sum fun v _ => (target_bounds d sites k₀ hq hprime Y η s v).2
      _ = _ := by simp

def modelPath (Y η : ℝ) (good : Fin (Q Y) → Prop) (s : Fin (Q Y))
    (nz : ℕ × (Offset Y → ℕ)) (i : Fin (k Y)) :=
  marked d sites k₀ hq Y η good s i (poissonPathEquiv Y nz.2 i + remainderPath Y η good s nz.1 i)

def field (Y η : ℝ) (good : Fin (Q Y) → Prop) (K : ∀ s : Fin (Q Y), ModelCoupling Y s) :=
  ProxyMarkField.coupledField hq Y η good (sourceLabel d sites k₀ hq Y η) K

theorem field_expectation (Y η : ℝ) (good : Fin (Q Y) → Prop)
    (K : ∀ s : Fin (Q Y), ModelCoupling Y s) (s : Fin (Q Y))
    (f : (Fin (k Y) → Finset (Fin (J Y η * size (q := q) d sites k₀))) → ℝ) :
    (field d sites k₀ hq Y η good K).expectation s f =
      (K s).law.mean (fun nz => f (modelPath d sites k₀ hq Y η good s nz)) := by
  have hP (x : Fin (k Y) → Finset (Fin (J Y η * size (q := q) d sites k₀))) :
      (field d sites k₀ hq Y η good K).P s x =
      ((K s).law.image (modelPath d sites k₀ hq Y η good s)).mass x := by
    change ((((K s).law.image (fun nz =>
      (poissonPathEquiv Y nz.2, remainderPath Y η good s nz.1))).image
        (fun zw i => zw.1 i + zw.2 i)).image
          (fun y i => marked d sites k₀ hq Y η good s i (y i))).mass x = _
    rw [DiscreteDistribution.image_composition_mass,
      DiscreteDistribution.image_composition_mass]
    rfl
  unfold ReadField.expectation
  simp_rw [hP]
  exact DiscreteDistribution.mean_image_fintype _ _ _

theorem field_Ftarget (Y η : ℝ) (good : Fin (Q Y) → Prop)
    (K : ∀ s : Fin (Q Y), ModelCoupling Y s) :
    (field d sites k₀ hq Y η good K).fTarget (target d sites k₀ hq Y η) =
      ∑ s, initialWeight Y s * (K s).law.mean
        (fun nz => weightStatistic d sites k₀ hq Y η s (modelPath d sites k₀ hq Y η good s nz)) := by
  rw [← arith_to_kernel_flambda, flambda_eq_incidence_mean]
  apply sum_congr rfl
  intro s _
  change initialWeight Y s * (field d sites k₀ hq Y η good K).expectation s _ = _
  rw [field_expectation]
  rfl

/-- Integration of the actual pointwise weighted injection loss. -/
theorem model_weighted_loss (hprime : ∀ p ∈ sites, Nat.Prime p)
    (Y η : ℝ) (s : Fin (Q Y)) (K : ModelCoupling Y s) :
    0 ≤ sourceWeightSum d sites k₀ hq Y η s - K.law.mean
      (fun nz => weightStatistic d sites k₀ hq Y η s (modelPath d sites k₀ hq Y η (goodClass Y) s nz)) ∧
    sourceWeightSum d sites k₀ hq Y η s - K.law.mean
      (fun nz => weightStatistic d sites k₀ hq Y η s (modelPath d sites k₀ hq Y η (goodClass Y) s nz)) ≤
      (I Y η : ℝ) - K.law.mean
        (fun nz => hitsSum (modelPath d sites k₀ hq Y η (goodClass Y) s nz)) := by
  let W := fun nz => weightStatistic d sites k₀ hq Y η s (modelPath d sites k₀ hq Y η (goodClass Y) s nz)
  let T := fun nz => hitsSum (modelPath d sites k₀ hq Y η (goodClass Y) s nz)
  let C := sourceWeightSum d sites k₀ hq Y η s
  have hp (nz : ℕ × (Offset Y → ℕ)) : 0 ≤ C - W nz ∧ C - W nz ≤ I Y η - T nz :=
    path_weighted_loss d sites k₀ hq hprime Y η (goodClass Y) s _
  have hW := K.law.mean_summable_of_bound W (I Y η : ℝ)
    (fun _ => (path_weight_bounds d sites k₀ hq hprime Y η (goodClass Y) s _).1)
    (fun _ => (path_weight_bounds d sites k₀ hq hprime Y η (goodClass Y) s _).2)
  have hT := K.law.mean_summable_of_bound T (I Y η : ℝ)
    (fun _ => hits_sum_nonneg _)
    (fun _ => path_hit_bound d sites k₀ hq Y η (goodClass Y) s _)
  have hC := K.law.sum.summable.mul_right C
  have hI := K.law.sum.summable.mul_right (I Y η : ℝ)
  have hWle := K.law.mean_le_mean W (fun _ => C) hW hC
    (fun nz => by have := (hp nz).1; linarith)
  rw [K.law.mean_const] at hWle
  have hCT : Summable (fun nz => K.law.mass nz * (C + T nz)) := by
    simpa only [mul_add] using hC.add hT
  have hWI : Summable (fun nz => K.law.mass nz * (W nz + I Y η)) := by
    simpa only [mul_add] using hW.add hI
  have hle := K.law.mean_le_mean (fun nz => C + T nz) (fun nz => W nz + I Y η)
    hCT hWI (fun nz => by have := (hp nz).2; linarith)
  rw [K.law.mean_add (fun _ => C) T hC hT,
    K.law.mean_add W (fun _ => (I Y η : ℝ)) hW hI,
    K.law.mean_const, K.law.mean_const] at hle
  exact ⟨by linarith, by linarith⟩

#print axioms path_weighted_loss
#print axioms field_expectation
#print axioms field_Ftarget
#print axioms model_weighted_loss

end LambertDigits.Binary.ProxyMarkLoss
