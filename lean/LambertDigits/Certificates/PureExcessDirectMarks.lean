import LambertDigits.Certificates.PureExcessDirectField
import LambertDigits.Poisson.Hits.MarksLift

/-!
# Finite original-source marks on the rational-slope model

The label is fixed before the prime-count read and may depend on the
initial residue, source index, and physical cell. Thus it can carry arbitrary
finite local valuation data and a source phase. Marking preserves the
existing field geometry, source distribution, entropy budget and reference
atom estimate. No arithmetic moment or hitting limit is assumed here.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Certificates.PureDirectMarked
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Poisson.Hits PureDirectModel

def markedList (r τ : ℕ) (Y η : ℝ) (good : Fin (Q Y) → Prop) {G : ℕ}
    (label : Fin (Q Y) → Fin (k Y) → Fin (cellCount r Y η) → Fin G)
    (s : Fin (Q Y)) (i : Fin (k Y)) (y : ℕ) : Finset (Fin (cellCount r Y η * G)) :=
  marksListLift (label s i) (sourceList r τ Y η good s i y)

def markedAlphabet (r τ : ℕ) (Y η : ℝ) (good : Fin (Q Y) → Prop) {G : ℕ}
    (label : Fin (Q Y) → Fin (k Y) → Fin (cellCount r Y η) → Fin G)
    (s : Fin (Q Y)) (i : Fin (k Y)) : Finset (Finset (Fin (cellCount r Y η * G))) :=
  (sourceAlphabet r τ Y η good s i).image (marksListLift (label s i))

theorem markedList_mem {τ : ℕ} (r : ℕ) (hτ : 0 < τ) (Y η : ℝ)
    (good : Fin (Q Y) → Prop) {G : ℕ}
    (label : Fin (Q Y) → Fin (k Y) → Fin (cellCount r Y η) → Fin G)
    (s : Fin (Q Y)) (i : Fin (k Y)) (y : ℕ) :
    markedList r τ Y η good label s i y ∈ markedAlphabet r τ Y η good label s i :=
  mem_image.mpr ⟨_, sourceList_mem_alphabet r hτ Y η good s i y, rfl⟩

theorem markedList_one_read {τ : ℕ} (r : ℕ) (hτ : 0 < τ) (Y η : ℝ)
    (good : Fin (Q Y) → Prop) {G : ℕ}
    (label : Fin (Q Y) → Fin (k Y) → Fin (cellCount r Y η) → Fin G)
    (s : Fin (Q Y)) (i : Fin (k Y)) {a : Fin (cellCount r Y η * G)} {y y' : ℕ}
    (hy : a ∈ markedList r τ Y η good label s i y)
    (hy' : a ∈ markedList r τ Y η good label s i y') : y = y' :=
  sourceList_one_read r hτ Y η good s i
    (marks_list_lift_projection_mem hy) (marks_list_lift_projection_mem hy')

def field {τ : ℕ} (r : ℕ) (hτ : 0 < τ) (Y η : ℝ) (good : Fin (Q Y) → Prop) {G : ℕ}
    (label : Fin (Q Y) → Fin (k Y) → Fin (cellCount r Y η) → Fin G)
    (P : Fin (Q Y) → DiscreteDistribution (Fin (k Y) → ℕ))
    (q : Fin (Q Y) → Fin (k Y) → DiscreteDistribution ℕ)
    (hll : ∀ s x, (P s).mass x ≠ 0 → ∀ i, (q s i).mass (x i) ≠ 0) :
    ReadField (Fin (Q Y)) (cellCount r Y η * G) (k Y) :=
  readFieldFromDiscreteLaws (initialDistribution Y) P q
    (markedList r τ Y η good label) (markedAlphabet r τ Y η good label)
    (markedList_mem r hτ Y η good label) hll

theorem field_projection {τ : ℕ} (r : ℕ) (hτ : 0 < τ) (Y η : ℝ)
    (good : Fin (Q Y) → Prop) {G : ℕ}
    (label : Fin (Q Y) → Fin (k Y) → Fin (cellCount r Y η) → Fin G)
    (P : Fin (Q Y) → DiscreteDistribution (Fin (k Y) → ℕ))
    (q : Fin (Q Y) → Fin (k Y) → DiscreteDistribution ℕ)
    (hll : ∀ s x, (P s).mass x ≠ 0 → ∀ i, (q s i).mass (x i) ≠ 0) :
    isListProjection (field r hτ Y η good label P q hll) P q (markedList r τ Y η good label) :=
  read_field_from_discrete_laws_is_list_projection (initialDistribution Y) P q
    (markedList r τ Y η good label) (markedAlphabet r τ Y η good label)
    (markedList_mem r hτ Y η good label) hll

theorem field_geometry {τ : ℕ} (r : ℕ) (hτ : 0 < τ) (hr : 0 < r) (Y η : ℝ) (hη : η ≤ 1 / 2)
    (hdQ : ∀ d : ℕ, 0 < d → d ≤ D Y → d ∣ Q Y)
    (good : Fin (Q Y) → Prop) {G : ℕ}
    (label : Fin (Q Y) → Fin (k Y) → Fin (cellCount r Y η) → Fin G)
    (P : Fin (Q Y) → DiscreteDistribution (Fin (k Y) → ℕ))
    (q : Fin (Q Y) → Fin (k Y) → DiscreteDistribution ℕ)
    (hll : ∀ s x, (P s).mass x ≠ 0 → ∀ i, (q s i).mass (x i) ≠ 0) :
    Geometry (field r hτ Y η good label P q hll) (I Y η)
      (LambertDigits.Binary.ProxyModel.scaledCodegree τ Y) (mStar Y) (arrayMultiplicity Y η good) := by
  have hg := PureDirectModel.field_geometry hr hτ Y η hη hdQ good P q hll
  constructor
  · intro s i z hz
    obtain ⟨z', hz', rfl⟩ := mem_image.mp hz
    rw [card_marks_list_lift]
    exact hg.list s i z' hz'
  · exact hg.sum
  · exact hg.single
  · intro s i j hij z hz z' hz'
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hz
    obtain ⟨v', hv', rfl⟩ := mem_image.mp hz'
    exact (marks_list_lift_inter_le _ _ _ _).trans (hg.codegree s i j hij v hv v' hv')
  · exact hg.c_pos

def coupledField {τ : ℕ} (r : ℕ) (hτ : 0 < τ) (Y η : ℝ) (good : Fin (Q Y) → Prop) {G : ℕ}
    (label : Fin (Q Y) → Fin (k Y) → Fin (cellCount r Y η) → Fin G)
    (K : ∀ s : Fin (Q Y), ModelCoupling Y s) :
    ReadField (Fin (Q Y)) (cellCount r Y η * G) (k Y) :=
  field r hτ Y η good label (fun s => (budgetData Y η good s (K s)).X)
    (fun s => (budgetData Y η good s (K s)).q)
    (fun s => budget_data_raw_ac Y η good s (K s))

theorem coupledField_projection {τ : ℕ} (r : ℕ) (hτ : 0 < τ) (Y η : ℝ)
    (good : Fin (Q Y) → Prop) {G : ℕ}
    (label : Fin (Q Y) → Fin (k Y) → Fin (cellCount r Y η) → Fin G)
    (K : ∀ s : Fin (Q Y), ModelCoupling Y s) :
    isListProjection (coupledField r hτ Y η good label K)
      (fun s => (budgetData Y η good s (K s)).X)
      (fun s => (budgetData Y η good s (K s)).q) (markedList r τ Y η good label) :=
  field_projection r hτ Y η good label _ _ _

theorem coupledField_initial_weights {τ : ℕ} (r : ℕ) (hτ : 0 < τ) (Y η : ℝ)
    (good : Fin (Q Y) → Prop) {G : ℕ}
    (label : Fin (Q Y) → Fin (k Y) → Fin (cellCount r Y η) → Fin G)
    (K : ∀ s : Fin (Q Y), ModelCoupling Y s) (s : Fin (Q Y)) :
    (coupledField r hτ Y η good label K).π s = initialWeight Y s := rfl

theorem coupledField_geometry {τ : ℕ} (r : ℕ) (hτ : 0 < τ) (hr : 0 < r) (Y η : ℝ) (hη : η ≤ 1 / 2)
    (hdQ : ∀ d : ℕ, 0 < d → d ≤ D Y → d ∣ Q Y)
    (good : Fin (Q Y) → Prop) {G : ℕ}
    (label : Fin (Q Y) → Fin (k Y) → Fin (cellCount r Y η) → Fin G)
    (K : ∀ s : Fin (Q Y), ModelCoupling Y s) :
    Geometry (coupledField r hτ Y η good label K) (I Y η)
      (LambertDigits.Binary.ProxyModel.scaledCodegree τ Y) (mStar Y) (arrayMultiplicity Y η good) :=
  field_geometry r hτ hr Y η hη hdQ good label _ _ _

theorem coupledField_atom {τ : ℕ} (r : ℕ) (hτ : 0 < τ) (Y η : ℝ)
    (good : Fin (Q Y) → Prop) {G : ℕ}
    (label : Fin (Q Y) → Fin (k Y) → Fin (cellCount r Y η) → Fin G)
    (K : ∀ s : Fin (Q Y), ModelCoupling Y s) (hμ : 2 ≤ poissonMean Y) :
    ∀ s i a, (coupledField r hτ Y η good label K).referenceHitMass s i a ≤
      2 / Real.sqrt (poissonMean Y) := by
  apply reference_hit_mass_le_atom LambertDigits.Probability.Coupling.core_projection_contract
    (coupledField r hτ Y η good label K)
    (fun s => (budgetData Y η good s (K s)).X)
    (fun s => (budgetData Y η good s (K s)).q)
    (markedList r τ Y η good label) (coupledField_projection r hτ Y η good label K)
  · intro s
    exact (LambertDigits.Probability.Coupling.core_budget_contract (k Y) (budgetData Y η good s (K s))).1
  · intro s
    exact budget_data_raw_ac Y η good s (K s)
  · exact markedList_one_read r hτ Y η good label
  · positivity
  · intro s i y
    exact budget_data_q_atom_le Y η good s (K s) _ (poisson_mass_le_two_div_sqrt hμ) i y

theorem coupledField_budget_density {τ : ℕ} (r : ℕ) (hτ : 0 < τ) (Y η : ℝ) (hη : η ≤ 1 / 2)
    (hdQ : ∀ d : ℕ, 0 < d → d ≤ D Y → d ∣ Q Y)
    (good : Fin (Q Y) → Prop) {G : ℕ}
    (label : Fin (Q Y) → Fin (k Y) → Fin (cellCount r Y η) → Fin G)
    (K : ∀ s : Fin (Q Y), ModelCoupling Y s) :
    (coupledField r hτ Y η good label K).Kbar ≤
      2 * k Y * divisorDensity (D Y) * Real.log (w Y + 1) := by
  apply budget_le_read_density LambertDigits.Probability.Coupling.core_budget_contract LambertDigits.Probability.Coupling.core_projection_contract
    (coupledField r hτ Y η good label K) (fun s => budgetData Y η good s (K s))
    (markedList r τ Y η good label) (coupledField_projection r hτ Y η good label K)
    (fun s => budget_data_raw_ac Y η good s (K s))
    (fun s i => read Y η good s i.val)
    (fun s i => ∃ d ∈ Ioc (D Y / 2) (D Y), d ∣ s.val + i.val)
    (fun s i hi => read_has_divisor Y η hη good s hi) (w Y)
    (fun s => budget_data_w_support Y η good s (K s))
    (fun s => budget_data_w_unread Y η good s (K s))
  intro i
  have hp : divisorModulus (D Y) ∣ Q Y := divisor_modulus_dvd fun d hd =>
    hdQ d (mem_Icc.mp hd).1 (mem_Icc.mp hd).2
  have heq : (∑ s, (coupledField r hτ Y η good label K).π s *
      (@ite ℝ (∃ d ∈ Ioc (D Y / 2) (D Y), d ∣ s.val + i.val)
        (Classical.propDecidable _) 1 0)) = divisorDensity (D Y) := by
    convert fin_mean_divisor_support (Q_pos Y) hp i.val using 1
    apply sum_congr rfl
    intro s _
    rw [coupledField_initial_weights]
    dsimp only [initialWeight]
    split_ifs <;> rfl
  exact heq.le

#print axioms coupledField_geometry
#print axioms coupledField_atom
#print axioms coupledField_budget_density

end LambertDigits.Certificates.PureDirectMarked
