import LambertDigits.Certificates.PureExcessDirectGeometry
import LambertDigits.Binary.ProxyModel

/-!
# The unchanged prime-count coupling on the original rational-slope cells

Only the deterministic target projection is changed. Initial classes, raw
laws, divisibility data and the entropy budget are the established model.
The target has `r` physical subcells per original height.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Certificates.PureDirectModel
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray

def cellCount (r : ℕ) (Y η : ℝ) : ℕ :=
  (words Y η).card * (r*ell Y-r*x0 Y)

theorem cellCount_eq (r : ℕ) (Y η : ℝ) : cellCount r Y η = r*J Y η := by
  simp only [cellCount,J,M,Nat.mul_sub_left_distrib]
  ring

def sourceList (r t : ℕ) (Y η : ℝ) (good : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) (i : Fin (k Y)) (y : ℕ) : Finset (Fin (cellCount r Y η)) :=
  PureDirectLists.list r t (words Y η) (x0 Y) (ell Y) (LPrime Y) s.val
    (kappa Y s) (retained Y good s) i.val y

def sourceAlphabet (r t : ℕ) (Y η : ℝ) (good : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) (i : Fin (k Y)) : Finset (Finset (Fin (cellCount r Y η))) :=
  PureDirectLists.alphabet r t (words Y η) (x0 Y) (ell Y) (LPrime Y) s.val
    (kappa Y s) (retained Y good s) i.val

theorem sourceList_mem_alphabet {t : ℕ} (r : ℕ) (ht : 0 < t) (Y η : ℝ)
    (good : Fin (Q Y) → Prop) (s : Fin (Q Y)) (i : Fin (k Y)) (y : ℕ) :
    sourceList r t Y η good s i y ∈ sourceAlphabet r t Y η good s i :=
  (PureDirectLists.mem_alphabet_iff ht).mpr ⟨y,rfl⟩

theorem sourceList_one_read {t : ℕ} (r : ℕ) (ht : 0 < t) (Y η : ℝ)
    (good : Fin (Q Y) → Prop) (s : Fin (Q Y)) (i : Fin (k Y))
    {a : Fin (cellCount r Y η)} {y y' : ℕ}
    (hy : a ∈ sourceList r t Y η good s i y)
    (hy' : a ∈ sourceList r t Y η good s i y') : y = y' :=
  PureDirectLists.list_one_read_per_cell ht (fun _ hd => dilations_pos hd) hy hy'

def field {t : ℕ} (r : ℕ) (ht : 0 < t) (Y η : ℝ) (good : Fin (Q Y) → Prop)
    (P : Fin (Q Y) → DiscreteDistribution (Fin (k Y) → ℕ))
    (q : Fin (Q Y) → Fin (k Y) → DiscreteDistribution ℕ)
    (hll : ∀ s x, (P s).mass x ≠ 0 → ∀ i, (q s i).mass (x i) ≠ 0) :
    ReadField (Fin (Q Y)) (cellCount r Y η) (k Y) :=
  readFieldFromDiscreteLaws (initialDistribution Y) P q
    (sourceList r t Y η good) (sourceAlphabet r t Y η good)
    (sourceList_mem_alphabet r ht Y η good) hll

theorem field_projection {t : ℕ} (r : ℕ) (ht : 0 < t) (Y η : ℝ)
    (good : Fin (Q Y) → Prop)
    (P : Fin (Q Y) → DiscreteDistribution (Fin (k Y) → ℕ))
    (q : Fin (Q Y) → Fin (k Y) → DiscreteDistribution ℕ)
    (hll : ∀ s x, (P s).mass x ≠ 0 → ∀ i, (q s i).mass (x i) ≠ 0) :
    isListProjection (field r ht Y η good P q hll) P q (sourceList r t Y η good) :=
  read_field_from_discrete_laws_is_list_projection (initialDistribution Y) P q
    (sourceList r t Y η good) (sourceAlphabet r t Y η good)
    (sourceList_mem_alphabet r ht Y η good) hll

theorem field_geometry {r t : ℕ} (hr : 0 < r) (ht : 0 < t)
    (Y η : ℝ) (hη : η ≤ 1/2)
    (hdQ : ∀ d : ℕ, 0 < d → d ≤ D Y → d ∣ Q Y)
    (good : Fin (Q Y) → Prop)
    (P : Fin (Q Y) → DiscreteDistribution (Fin (k Y) → ℕ))
    (q : Fin (Q Y) → Fin (k Y) → DiscreteDistribution ℕ)
    (hll : ∀ s x, (P s).mass x ≠ 0 → ∀ i, (q s i).mass (x i) ≠ 0) :
    Geometry (field r ht Y η good P q hll) (I Y η)
      (LambertDigits.Binary.ProxyModel.scaledCodegree t Y) (mStar Y) (arrayMultiplicity Y η good) := by
  apply PureDirectLists.geometry_general_pure hr ht
    (fun _ hd => dilations_pos hd) (fun _ hd => dilations_le hd)
    (dilations_subset_half (D Y) hη) Fin.val good (smallPartial Y)
    (fun s v => (small_partial_pos Y s v).ne')
    (fun s d hd v hdv => dvd_small_partial Y s d v
      (hdQ d (dilations_pos hd) (dilations_le hd)) hdv)
  intro s i
  rfl

def coupledField {t : ℕ} (r : ℕ) (ht : 0 < t) (Y η : ℝ)
    (good : Fin (Q Y) → Prop) (K : ∀ s : Fin (Q Y), ModelCoupling Y s) :
    ReadField (Fin (Q Y)) (cellCount r Y η) (k Y) :=
  field r ht Y η good (fun s => (budgetData Y η good s (K s)).X)
    (fun s => (budgetData Y η good s (K s)).q)
    (fun s => budget_data_raw_ac Y η good s (K s))

theorem coupledField_projection {t : ℕ} (r : ℕ) (ht : 0 < t) (Y η : ℝ)
    (good : Fin (Q Y) → Prop) (K : ∀ s : Fin (Q Y), ModelCoupling Y s) :
    isListProjection (coupledField r ht Y η good K)
      (fun s => (budgetData Y η good s (K s)).X)
      (fun s => (budgetData Y η good s (K s)).q) (sourceList r t Y η good) :=
  field_projection r ht Y η good _ _ _

theorem coupledField_initial_weights {t : ℕ} (r : ℕ) (ht : 0 < t) (Y η : ℝ)
    (good : Fin (Q Y) → Prop) (K : ∀ s : Fin (Q Y), ModelCoupling Y s)
    (s : Fin (Q Y)) : (coupledField r ht Y η good K).π s = initialWeight Y s := rfl

theorem coupledField_geometry {r t : ℕ} (hr : 0 < r) (ht : 0 < t)
    (Y η : ℝ) (hη : η ≤ 1/2)
    (hdQ : ∀ d : ℕ, 0 < d → d ≤ D Y → d ∣ Q Y)
    (good : Fin (Q Y) → Prop) (K : ∀ s : Fin (Q Y), ModelCoupling Y s) :
    Geometry (coupledField r ht Y η good K) (I Y η)
      (LambertDigits.Binary.ProxyModel.scaledCodegree t Y) (mStar Y) (arrayMultiplicity Y η good) :=
  field_geometry hr ht Y η hη hdQ good _ _ _

theorem coupledField_atom {t : ℕ} (r : ℕ) (ht : 0 < t) (Y η : ℝ)
    (good : Fin (Q Y) → Prop) (K : ∀ s : Fin (Q Y), ModelCoupling Y s)
    (hμ : 2 ≤ poissonMean Y) :
    ∀ s i a, (coupledField r ht Y η good K).referenceHitMass s i a ≤
      2/Real.sqrt (poissonMean Y) := by
  apply reference_hit_mass_le_atom LambertDigits.Probability.Coupling.core_projection_contract
    (coupledField r ht Y η good K)
    (fun s => (budgetData Y η good s (K s)).X)
    (fun s => (budgetData Y η good s (K s)).q)
    (sourceList r t Y η good) (coupledField_projection r ht Y η good K)
  · intro s
    exact (LambertDigits.Probability.Coupling.core_budget_contract (k Y) (budgetData Y η good s (K s))).1
  · intro s
    exact budget_data_raw_ac Y η good s (K s)
  · exact sourceList_one_read r ht Y η good
  · positivity
  · intro s i y
    exact budget_data_q_atom_le Y η good s (K s) _ (poisson_mass_le_two_div_sqrt hμ) i y

theorem coupledField_budget_density {t : ℕ} (r : ℕ) (ht : 0 < t)
    (Y η : ℝ) (hη : η ≤ 1/2)
    (hdQ : ∀ d : ℕ, 0 < d → d ≤ D Y → d ∣ Q Y)
    (good : Fin (Q Y) → Prop) (K : ∀ s : Fin (Q Y), ModelCoupling Y s) :
    (coupledField r ht Y η good K).Kbar ≤
      2*k Y*divisorDensity (D Y)*Real.log (w Y+1) := by
  apply budget_le_read_density LambertDigits.Probability.Coupling.core_budget_contract LambertDigits.Probability.Coupling.core_projection_contract
    (coupledField r ht Y η good K) (fun s => budgetData Y η good s (K s))
    (sourceList r t Y η good) (coupledField_projection r ht Y η good K)
    (fun s => budget_data_raw_ac Y η good s (K s))
    (fun s i => read Y η good s i.val)
    (fun s i => ∃ d ∈ Ioc (D Y/2) (D Y), d ∣ s.val+i.val)
    (fun s i hi => read_has_divisor Y η hη good s hi) (w Y)
    (fun s => budget_data_w_support Y η good s (K s))
    (fun s => budget_data_w_unread Y η good s (K s))
  intro i
  have hp : divisorModulus (D Y) ∣ Q Y := divisor_modulus_dvd fun d hd =>
    hdQ d (mem_Icc.mp hd).1 (mem_Icc.mp hd).2
  have heq : (∑ s, (coupledField r ht Y η good K).π s*
      (@ite ℝ (∃ d ∈ Ioc (D Y/2) (D Y), d ∣ s.val+i.val)
        (Classical.propDecidable _) 1 0)) = divisorDensity (D Y) := by
    convert fin_mean_divisor_support (Q_pos Y) hp i.val using 1
    apply sum_congr rfl
    intro s _
    rw [coupledField_initial_weights]
    dsimp only [initialWeight]
    split_ifs <;> rfl
  exact heq.le

end LambertDigits.Certificates.PureDirectModel

#print axioms LambertDigits.Certificates.PureDirectModel.coupledField_geometry
#print axioms LambertDigits.Certificates.PureDirectModel.coupledField_atom
#print axioms LambertDigits.Certificates.PureDirectModel.coupledField_budget_density
