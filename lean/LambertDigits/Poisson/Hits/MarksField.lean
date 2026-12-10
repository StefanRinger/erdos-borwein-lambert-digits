import LambertDigits.Poisson.Hits.MarksLift
import LambertDigits.Poisson.Hits.MarksDecomposition
import LambertDigits.Digits.Laws.Marks
import LambertDigits.Arithmetic.Model.ModelConnection
import LambertDigits.Arithmetic.Model.MinusModelField

/-!
# The concrete marked binary reading field

The same original initial weights, source couplings, remainder variables
and reading masks as in the minus array; the exponent is v₂(τ), and
each height cell is supplied with every odd residue class modulo 2^R.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Poisson.Hits
namespace TauArray
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray
set_option backward.isDefEq.respectTransparency false

def G (R : ℕ) : ℕ := Fintype.card (LambertDigits.Digits.Laws.OddResidue R)

def markResidue (R : ℕ) (hR : 1 ≤ R) (n : ℕ) : LambertDigits.Digits.Laws.OddResidue R :=
  if hn : n ≠ 0 then
    ⟨⟨LambertDigits.Digits.Laws.markU n % 2 ^ R, Nat.mod_lt _ (pow_pos (by decide) _)⟩,
      LambertDigits.Digits.Laws.markU_mod_odd hR hn⟩
  else
    ⟨⟨LambertDigits.Digits.Laws.markU 1 % 2 ^ R, Nat.mod_lt _ (pow_pos (by decide) _)⟩,
      LambertDigits.Digits.Laws.markU_mod_odd hR (by decide)⟩

theorem markResidue_val (R : ℕ) (hR : 1 ≤ R) {n : ℕ} (hn : n ≠ 0) :
    (markResidue R hR n).val.val = LambertDigits.Digits.Laws.markU n % 2 ^ R := by
  simp [markResidue, hn]

theorem G_pos (R : ℕ) (hR : 1 ≤ R) : 0 < G R := by
  exact Fintype.card_pos_iff.mpr ⟨markResidue R hR 1⟩

def kappa (Y : ℝ) (s : Fin (Q Y)) (d t : ℕ) : ℕ :=
  LambertDigits.Digits.Laws.vTau (smallPartial Y s t / d)

def label (Y : ℝ) (R : ℕ) (hR : 1 ≤ R) (s : Fin (Q Y)) (d t : ℕ) :
    LambertDigits.Digits.Laws.OddResidue R := markResidue R hR (smallPartial Y s t / d)

def labelCode (Y η : ℝ) (R : ℕ) (hR : 1 ≤ R) (s : Fin (Q Y)) (t : ℕ) :
    Fin (J Y η) → Fin (G R) := fun a =>
  (Fintype.equivFin (LambertDigits.Digits.Laws.OddResidue R))
    (label Y R hR s ((cellsEncoding (words Y η) (x0 Y) (ell Y)).symm a).val.1 t)

def heightsList (Y η : ℝ) (gut : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) (i : Fin (k Y)) (y : ℕ) : Finset (Fin (J Y η)) :=
  minusTargetList (words Y η) (x0 Y) (ell Y) (LPrime Y) s.val (kappa Y s)
    (retained Y gut s) i.val y

def list (Y η : ℝ) (R : ℕ) (hR : 1 ≤ R) (gut : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) (i : Fin (k Y)) (y : ℕ) : Finset (Fin (J Y η * G R)) :=
  marksListLift (labelCode Y η R hR s i.val) (heightsList Y η gut s i y)

def admissible (Y η : ℝ) (R : ℕ) (hR : 1 ≤ R) (gut : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) (i : Fin (k Y)) : Finset (Finset (Fin (J Y η * G R))) :=
  insert ∅ ((range (LPrime Y + 1)).image (list Y η R hR gut s i))

@[simp] theorem list_projection (Y η : ℝ) (R : ℕ) (hR : 1 ≤ R)
    (gut : Fin (Q Y) → Prop) (s : Fin (Q Y)) (i : Fin (k Y)) (y : ℕ) :
    marksListProjection (list Y η R hR gut s i y) = heightsList Y η gut s i y :=
  marks_list_projection_lift _ _

theorem list_proj_inj_on (Y η : ℝ) (R : ℕ) (hR : 1 ≤ R)
    (gut : Fin (Q Y) → Prop) (s : Fin (Q Y)) (i : Fin (k Y)) (y : ℕ) :
    Set.InjOn marksCellProjection (list Y η R hR gut s i y : Set (Fin (J Y η * G R))) :=
  marks_list_lift_proj_inj_on _ _

theorem list_empty_from (Y η : ℝ) (R : ℕ) (hR : 1 ≤ R) (gut : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) (i : Fin (k Y)) {y : ℕ} (hy : LPrime Y < y) :
    list Y η R hR gut s i y = ∅ := by
  unfold list heightsList
  rw [minus_target_list_empty_from hy, marks_list_lift_empty]

theorem mem_admissible_iff (Y η : ℝ) (R : ℕ) (hR : 1 ≤ R) (gut : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) (i : Fin (k Y)) (z : Finset (Fin (J Y η * G R))) :
    z ∈ admissible Y η R hR gut s i ↔ ∃ y, z = list Y η R hR gut s i y := by
  constructor
  · intro hz
    rcases mem_insert.mp hz with hz | hz
    · exact ⟨LPrime Y + 1, hz.trans (list_empty_from Y η R hR gut s i (by omega)).symm⟩
    · obtain ⟨y, _, hy⟩ := mem_image.mp hz
      exact ⟨y, hy.symm⟩
  · rintro ⟨y, rfl⟩
    by_cases hy : y ≤ LPrime Y
    · exact mem_insert_of_mem (mem_image.mpr ⟨y, mem_range.mpr (by omega), rfl⟩)
    · rw [list_empty_from Y η R hR gut s i (by omega)]
      exact mem_insert_self _ _

theorem list_admissible (Y η : ℝ) (R : ℕ) (hR : 1 ≤ R) (gut : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) (i : Fin (k Y)) (y : ℕ) :
    list Y η R hR gut s i y ∈ admissible Y η R hR gut s i :=
  (mem_admissible_iff Y η R hR gut s i _).mpr ⟨y, rfl⟩

theorem unread_list (Y η : ℝ) (R : ℕ) (hR : 1 ≤ R) (gut : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) (i : Fin (k Y)) (hi : ¬read Y η gut s i.val) (y : ℕ) :
    list Y η R hR gut s i y = ∅ := by
  unfold list heightsList minusTargetList
  by_cases hb : retained Y gut s i.val
  · have hinc : shiftIncidences (words Y η) (LPrime Y) s.val i.val = ∅ :=
      not_nonempty_iff_eq_empty.mp (fun h => hi ⟨hb, h⟩)
    simp only [rawMinusTargetList, if_pos hb, hinc, image_empty, filter_empty,
      encode_list_empty, marks_list_lift_empty]
  · simp [rawMinusTargetList, hb]

theorem bad_s_empty_lists (Y η : ℝ) (R : ℕ) (hR : 1 ≤ R)
    (gut : Fin (Q Y) → Prop) (s : Fin (Q Y)) (hs : ¬gut s)
    (i : Fin (k Y)) (y : ℕ) : list Y η R hR gut s i y = ∅ := by
  apply unread_list
  intro h
  exact hs h.1.1

theorem list_one_read_value (Y η : ℝ) (R : ℕ) (hR : 1 ≤ R) (gut : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) (i : Fin (k Y)) {a : Fin (J Y η * G R)} {y y' : ℕ}
    (hy : a ∈ list Y η R hR gut s i y)
    (hy' : a ∈ list Y η R hR gut s i y') : y = y' := by
  have hbase := marks_list_lift_projection_mem hy
  have hbase' := marks_list_lift_projection_mem hy'
  exact minus_target_list_one_read_value (fun _ hd => dilations_pos hd) hbase hbase'

def field (Y η : ℝ) (R : ℕ) (hR : 1 ≤ R) (gut : Fin (Q Y) → Prop)
    (p : Fin (Q Y) → DiscreteDistribution (Fin (k Y) → ℕ))
    (q : Fin (Q Y) → Fin (k Y) → DiscreteDistribution ℕ)
    (hll : ∀ s x, (p s).mass x ≠ 0 → ∀ i, (q s i).mass (x i) ≠ 0) :
    LambertDigits.Arithmetic.Model.ReadField (Fin (Q Y)) (J Y η * G R) (k Y) :=
  readFieldFromDiscreteLaws (initialDistribution Y) p q
    (list Y η R hR gut) (admissible Y η R hR gut) (list_admissible Y η R hR gut) hll

theorem field_is_list_projection (Y η : ℝ) (R : ℕ) (hR : 1 ≤ R)
    (gut : Fin (Q Y) → Prop)
    (p : Fin (Q Y) → DiscreteDistribution (Fin (k Y) → ℕ))
    (q : Fin (Q Y) → Fin (k Y) → DiscreteDistribution ℕ)
    (hll : ∀ s x, (p s).mass x ≠ 0 → ∀ i, (q s i).mass (x i) ≠ 0) :
    isListProjection (field Y η R hR gut p q hll) p q (list Y η R hR gut) :=
  read_field_from_discrete_laws_is_list_projection (initialDistribution Y) p q
    (list Y η R hR gut) (admissible Y η R hR gut) (list_admissible Y η R hR gut) hll

@[simp] theorem initial_weights_unchanged (Y η : ℝ) (R : ℕ) (hR : 1 ≤ R)
    (gut : Fin (Q Y) → Prop)
    (p : Fin (Q Y) → DiscreteDistribution (Fin (k Y) → ℕ))
    (q : Fin (Q Y) → Fin (k Y) → DiscreteDistribution ℕ)
    (hll : ∀ s x, (p s).mass x ≠ 0 → ∀ i, (q s i).mass (x i) ≠ 0) (s : Fin (Q Y)) :
    (field Y η R hR gut p q hll).π s = initialWeight Y s := rfl

/-- All geometric bounds hold for every hypothetical list. -/
theorem geometry (Y η : ℝ) (R : ℕ) (hR : 1 ≤ R) (hη : η ≤ 1 / 2)
    (hdQ : ∀ d : ℕ, 0 < d → d ≤ D Y → d ∣ Q Y)
    (gut : Fin (Q Y) → Prop)
    (p : Fin (Q Y) → DiscreteDistribution (Fin (k Y) → ℕ))
    (q : Fin (Q Y) → Fin (k Y) → DiscreteDistribution ℕ)
    (hll : ∀ s x, (p s).mass x ≠ 0 → ∀ i, (q s i).mass (x i) ≠ 0) :
    LambertDigits.Arithmetic.Model.Geometry (field Y η R hR gut p q hll) (I Y η) (codegree Y) (mStar Y)
      (arrayMultiplicity Y η gut) := by
  constructor
  · intro s i z hz
    obtain ⟨y, rfl⟩ := (mem_admissible_iff Y η R hR gut s i z).mp hz
    change (marksListLift _ (heightsList Y η gut s i y)).card ≤ _
    rw [card_marks_list_lift]
    change (minusTargetList _ _ _ _ _ _ _ _ _).card ≤ _
    rw [card_minus_target_list]
    exact card_raw_minus_target_list_le _ _ _ _ _ _ _ _ _
  · intro s
    simpa only [arrayMultiplicity, Fin.sum_univ_eq_sum_range, I, M] using
      sum_lists_multiplicity_le (words Y η) (range (k Y)) (LPrime Y) s.val
        (retained Y gut s)
  · intro s i
    exact lists_multiplicity_le_to_deletion
      (fun _ hd => dilations_pos hd)
      (dilations_subset_half (D Y) hη) (LPrime Y) s.val (mStar Y)
      (retained Y gut s) (fun _ ht => ht.2.1) i.val
  · intro s i j hij z hz z' hz'
    obtain ⟨y, rfl⟩ := (mem_admissible_iff Y η R hR gut s i z).mp hz
    obtain ⟨y', rfl⟩ := (mem_admissible_iff Y η R hR gut s j z').mp hz'
    change (marksListLift _ (heightsList Y η gut s i y) ∩
      marksListLift _ (heightsList Y η gut s j y')).card ≤ _
    apply (marks_list_lift_inter_le _ _ _ _).trans
    unfold heightsList minusTargetList
    rw [← encode_list_inter, card_encode_list
      ((inter_subset_left).trans (raw_minus_target_list_subset _ _ _ _ _ _ _ _ _))]
    exact tau_hypothetical_minus_codegree
      (fun _ hd => dilations_pos hd) (fun _ hd => dilations_le hd)
      (smallPartial Y s) (fun t => (small_partial_pos Y s t).ne')
      (fun d hd t hdt => dvd_small_partial Y s d t
        (hdQ d (dilations_pos hd) (dilations_le hd)) hdt)
      (fun h => hij (Fin.ext h))
  · unfold codegree
    omega

/-- The same raw field of Poisson and remainder values, now projected to marked lists. -/
def kernelField (Y η : ℝ) (R : ℕ) (hR : 1 ≤ R) (gut : Fin (Q Y) → Prop)
    (K : ∀ s : Fin (Q Y), ModelCoupling Y s) :
    LambertDigits.Arithmetic.Model.ReadField (Fin (Q Y)) (J Y η * G R) (k Y) :=
  field Y η R hR gut (fun s => (budgetData Y η gut s (K s)).X)
    (fun s => (budgetData Y η gut s (K s)).q)
    (fun s => budget_data_raw_ac Y η gut s (K s))

theorem kernel_field_geometry (Y η : ℝ) (R : ℕ) (hR : 1 ≤ R) (hη : η ≤ 1 / 2)
    (hdQ : ∀ d : ℕ, 0 < d → d ≤ D Y → d ∣ Q Y)
    (gut : Fin (Q Y) → Prop) (K : ∀ s : Fin (Q Y), ModelCoupling Y s) :
    LambertDigits.Arithmetic.Model.Geometry (kernelField Y η R hR gut K) (I Y η) (codegree Y) (mStar Y)
      (arrayMultiplicity Y η gut) := geometry Y η R hR hη hdQ gut _ _ _

theorem kernel_field_projection (Y η : ℝ) (R : ℕ) (hR : 1 ≤ R)
    (gut : Fin (Q Y) → Prop) (K : ∀ s : Fin (Q Y), ModelCoupling Y s) :
    isListProjection (kernelField Y η R hR gut K)
      (fun s => (budgetData Y η gut s (K s)).X)
      (fun s => (budgetData Y η gut s (K s)).q) (list Y η R hR gut) :=
  field_is_list_projection Y η R hR gut _ _ _

/-- Reference events are checked anew for the new marked cells. -/
theorem kernel_field_atom (hBudget : kernelContractBudget)
    (hProjektion : kernelContractProjection)
    (Y η : ℝ) (R : ℕ) (hR : 1 ≤ R) (gut : Fin (Q Y) → Prop)
    (K : ∀ s : Fin (Q Y), ModelCoupling Y s) (hμ : 2 ≤ poissonMean Y) :
    ∀ s i a, (kernelField Y η R hR gut K).referenceHitMass s i a ≤
      2 / Real.sqrt (poissonMean Y) := by
  apply reference_hit_mass_le_atom hProjektion (kernelField Y η R hR gut K)
    (fun s => (budgetData Y η gut s (K s)).X)
    (fun s => (budgetData Y η gut s (K s)).q)
    (list Y η R hR gut) (kernel_field_projection Y η R hR gut K)
  · intro s
    exact (hBudget (k Y) (budgetData Y η gut s (K s))).1
  · intro s
    exact budget_data_raw_ac Y η gut s (K s)
  · exact list_one_read_value Y η R hR gut
  · positivity
  · intro s i y
    exact budget_data_q_atom_le Y η gut s (K s) _
      (poisson_mass_le_two_div_sqrt hμ) i y

/-- Only offsets actually read carry remainder entropy. -/
theorem kernel_field_budget_density (hBudget : kernelContractBudget)
    (hProjektion : kernelContractProjection)
    (Y η : ℝ) (R : ℕ) (hR : 1 ≤ R) (hη : η ≤ 1 / 2)
    (hdQ : ∀ d : ℕ, 0 < d → d ≤ D Y → d ∣ Q Y)
    (gut : Fin (Q Y) → Prop) (K : ∀ s : Fin (Q Y), ModelCoupling Y s) :
    (kernelField Y η R hR gut K).Kbar ≤
      2 * k Y * divisorDensity (D Y) * Real.log (w Y + 1) := by
  apply budget_le_read_density hBudget hProjektion (kernelField Y η R hR gut K)
    (fun s => budgetData Y η gut s (K s)) (list Y η R hR gut)
    (kernel_field_projection Y η R hR gut K)
    (fun s => budget_data_raw_ac Y η gut s (K s))
    (fun s i => read Y η gut s i.val)
    (fun s i => ∃ d ∈ Ioc (D Y / 2) (D Y), d ∣ s.val + i.val)
    (fun s i hi => read_has_divisor Y η hη gut s hi) (w Y)
    (fun s => budget_data_w_support Y η gut s (K s))
    (fun s => budget_data_w_unread Y η gut s (K s))
  intro i
  have hp : divisorModulus (D Y) ∣ Q Y := divisor_modulus_dvd fun d hd =>
    hdQ d (mem_Icc.mp hd).1 (mem_Icc.mp hd).2
  have heq : (∑ s, (kernelField Y η R hR gut K).π s *
      (@ite ℝ (∃ d ∈ Ioc (D Y / 2) (D Y), d ∣ s.val + i.val)
        (Classical.propDecidable _) 1 0)) = divisorDensity (D Y) := by
    convert fin_mean_divisor_support (Q_pos Y) hp i.val using 1
    apply sum_congr rfl
    intro s _
    dsimp only [kernelField, field, readFieldFromDiscreteLaws,
      initialDistribution, initialWeight]
    split_ifs <;> rfl
  exact heq.le

#print axioms kernel_field_geometry
#print axioms kernel_field_atom
#print axioms kernel_field_budget_density

end TauArray
end LambertDigits.Poisson.Hits
