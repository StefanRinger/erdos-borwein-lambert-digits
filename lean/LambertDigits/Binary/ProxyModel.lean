import LambertDigits.Binary.ProxyLists
import LambertDigits.Arithmetic.Model.MinusArrayParameter
import LambertDigits.Arithmetic.Model.ModelConnection
import LambertDigits.Arithmetic.Model.ReadBudget
import LambertDigits.Arithmetic.Model.ParameterRatios
import LambertDigits.Arithmetic.Model.Deletion
import LambertDigits.Probability.Coupling.Budget
import LambertDigits.Probability.Coupling.Projection

/-! # The existing prime-count coupling with scaled binary proxy lists

The raw coupling, initial weights and masked remainder are projected to the concrete lists
for `n-t*ω(n)`. The geometry, entropy budget and reference atom estimate are
proved for that actual projection. No first/pair moment limit is assumed or
proved here, and hence no hitting law is claimed.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Binary.ProxyModel
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray

def sourceList (τ : ℕ) (Y η : ℝ) (good : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) (i : Fin (k Y)) (y : ℕ) : Finset (Fin (J Y η)) :=
  ProxyLists.list τ (words Y η) (x0 Y) (ell Y) (LPrime Y) s.val
    (kappa Y s) (retained Y good s) i.val y

def sourceAlphabet (τ : ℕ) (Y η : ℝ) (good : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) (i : Fin (k Y)) : Finset (Finset (Fin (J Y η))) :=
  ProxyLists.alphabet τ (words Y η) (x0 Y) (ell Y) (LPrime Y) s.val
    (kappa Y s) (retained Y good s) i.val

theorem sourceList_mem_alphabet {τ : ℕ} (hτ : 0 < τ) (Y η : ℝ)
    (good : Fin (Q Y) → Prop) (s : Fin (Q Y)) (i : Fin (k Y)) (y : ℕ) :
    sourceList τ Y η good s i y ∈ sourceAlphabet τ Y η good s i :=
  (ProxyLists.mem_alphabet_iff hτ).mpr ⟨y, rfl⟩

theorem sourceList_one_read {τ : ℕ} (hτ : 0 < τ) (Y η : ℝ)
    (good : Fin (Q Y) → Prop) (s : Fin (Q Y)) (i : Fin (k Y))
    {a : Fin (J Y η)} {y y' : ℕ}
    (hy : a ∈ sourceList τ Y η good s i y)
    (hy' : a ∈ sourceList τ Y η good s i y') : y = y' :=
  ProxyLists.list_one_read_per_cell hτ (fun _ hd => dilations_pos hd) hy hy'

/-- Projection of arbitrary raw laws on the actual scaled source lists. -/
def field {τ : ℕ} (hτ : 0 < τ) (Y η : ℝ) (good : Fin (Q Y) → Prop)
    (P : Fin (Q Y) → DiscreteDistribution (Fin (k Y) → ℕ))
    (q : Fin (Q Y) → Fin (k Y) → DiscreteDistribution ℕ)
    (hll : ∀ s x, (P s).mass x ≠ 0 → ∀ i, (q s i).mass (x i) ≠ 0) :
    ReadField (Fin (Q Y)) (J Y η) (k Y) :=
  readFieldFromDiscreteLaws (initialDistribution Y) P q
    (sourceList τ Y η good) (sourceAlphabet τ Y η good)
    (sourceList_mem_alphabet hτ Y η good) hll

theorem field_projection {τ : ℕ} (hτ : 0 < τ) (Y η : ℝ)
    (good : Fin (Q Y) → Prop)
    (P : Fin (Q Y) → DiscreteDistribution (Fin (k Y) → ℕ))
    (q : Fin (Q Y) → Fin (k Y) → DiscreteDistribution ℕ)
    (hll : ∀ s x, (P s).mass x ≠ 0 → ∀ i, (q s i).mass (x i) ≠ 0) :
    isListProjection (field hτ Y η good P q hll) P q (sourceList τ Y η good) :=
  read_field_from_discrete_laws_is_list_projection (initialDistribution Y) P q
    (sourceList τ Y η good) (sourceAlphabet τ Y η good)
    (sourceList_mem_alphabet hτ Y η good) hll

def scaledCodegree (τ : ℕ) (Y : ℝ) : ℕ := 2 * (τ * smallBudget Y) + 1

theorem field_geometry {τ : ℕ} (hτ : 0 < τ) (Y η : ℝ) (hη : η ≤ 1 / 2)
    (hdQ : ∀ d : ℕ, 0 < d → d ≤ D Y → d ∣ Q Y)
    (good : Fin (Q Y) → Prop)
    (P : Fin (Q Y) → DiscreteDistribution (Fin (k Y) → ℕ))
    (q : Fin (Q Y) → Fin (k Y) → DiscreteDistribution ℕ)
    (hll : ∀ s x, (P s).mass x ≠ 0 → ∀ i, (q s i).mass (x i) ≠ 0) :
    Geometry (field hτ Y η good P q hll) (I Y η) (scaledCodegree τ Y) (mStar Y)
      (arrayMultiplicity Y η good) := by
  apply ProxyLists.geometry_scaled_minus hτ
    (fun _ hd => dilations_pos hd)
    (fun _ hd => dilations_le hd)
    (dilations_subset_half (D Y) hη)
    Fin.val good (smallPartial Y)
    (fun s t => (small_partial_pos Y s t).ne')
    (fun s d hd t hdt => dvd_small_partial Y s d t
      (hdQ d (dilations_pos hd) (dilations_le hd)) hdt)
  intro s i
  rfl

/-- The genuine coupled model, using the existing unscaled prime-count and
remainder laws and projecting onto the scaled proxy cells. -/
def coupledField {τ : ℕ} (hτ : 0 < τ) (Y η : ℝ) (good : Fin (Q Y) → Prop)
    (K : ∀ s : Fin (Q Y), ModelCoupling Y s) :
    ReadField (Fin (Q Y)) (J Y η) (k Y) :=
  field hτ Y η good (fun s => (budgetData Y η good s (K s)).X)
    (fun s => (budgetData Y η good s (K s)).q)
    (fun s => budget_data_raw_ac Y η good s (K s))

theorem coupledField_projection {τ : ℕ} (hτ : 0 < τ) (Y η : ℝ)
    (good : Fin (Q Y) → Prop) (K : ∀ s : Fin (Q Y), ModelCoupling Y s) :
    isListProjection (coupledField hτ Y η good K)
      (fun s => (budgetData Y η good s (K s)).X)
      (fun s => (budgetData Y η good s (K s)).q) (sourceList τ Y η good) :=
  field_projection hτ Y η good _ _ _

theorem coupledField_initial_weights {τ : ℕ} (hτ : 0 < τ) (Y η : ℝ)
    (good : Fin (Q Y) → Prop) (K : ∀ s : Fin (Q Y), ModelCoupling Y s)
    (s : Fin (Q Y)) : (coupledField hτ Y η good K).π s = initialWeight Y s := rfl

theorem coupledField_geometry {τ : ℕ} (hτ : 0 < τ) (Y η : ℝ) (hη : η ≤ 1 / 2)
    (hdQ : ∀ d : ℕ, 0 < d → d ≤ D Y → d ∣ Q Y)
    (good : Fin (Q Y) → Prop) (K : ∀ s : Fin (Q Y), ModelCoupling Y s) :
    Geometry (coupledField hτ Y η good K) (I Y η) (scaledCodegree τ Y) (mStar Y)
      (arrayMultiplicity Y η good) := field_geometry hτ Y η hη hdQ good _ _ _

theorem coupledField_atom {τ : ℕ} (hτ : 0 < τ) (Y η : ℝ)
    (good : Fin (Q Y) → Prop) (K : ∀ s : Fin (Q Y), ModelCoupling Y s)
    (hμ : 2 ≤ poissonMean Y) :
    ∀ s i a, (coupledField hτ Y η good K).referenceHitMass s i a ≤
      2 / Real.sqrt (poissonMean Y) := by
  apply reference_hit_mass_le_atom LambertDigits.Probability.Coupling.core_projection_contract
    (coupledField hτ Y η good K)
    (fun s => (budgetData Y η good s (K s)).X)
    (fun s => (budgetData Y η good s (K s)).q)
    (sourceList τ Y η good) (coupledField_projection hτ Y η good K)
  · intro s
    exact (LambertDigits.Probability.Coupling.core_budget_contract (k Y) (budgetData Y η good s (K s))).1
  · intro s
    exact budget_data_raw_ac Y η good s (K s)
  · intro s i a y y' hy hy'
    exact sourceList_one_read hτ Y η good s i hy hy'
  · positivity
  · intro s i y
    exact budget_data_q_atom_le Y η good s (K s) _ (poisson_mass_le_two_div_sqrt hμ) i y

theorem coupledField_entropy_budget {τ : ℕ} (hτ : 0 < τ) (Y η : ℝ)
    (good : Fin (Q Y) → Prop) (K : ∀ s : Fin (Q Y), ModelCoupling Y s) :
    (coupledField hτ Y η good K).Kbar ≤
      2 * ∑ s, initialWeight Y s * ∑ i, discreteEntropy ((budgetData Y η good s (K s)).W i) :=
  budget_to_list_projection LambertDigits.Probability.Coupling.core_budget_contract LambertDigits.Probability.Coupling.core_projection_contract
    (coupledField hτ Y η good K) (fun s => budgetData Y η good s (K s))
    (sourceList τ Y η good) (coupledField_projection hτ Y η good K)
    (fun s => budget_data_raw_ac Y η good s (K s))

theorem coupledField_budget_density {τ : ℕ} (hτ : 0 < τ) (Y η : ℝ) (hη : η ≤ 1 / 2)
    (hdQ : ∀ d : ℕ, 0 < d → d ≤ D Y → d ∣ Q Y)
    (good : Fin (Q Y) → Prop) (K : ∀ s : Fin (Q Y), ModelCoupling Y s) :
    (coupledField hτ Y η good K).Kbar ≤
      2 * k Y * divisorDensity (D Y) * Real.log (w Y + 1) := by
  apply budget_le_read_density LambertDigits.Probability.Coupling.core_budget_contract LambertDigits.Probability.Coupling.core_projection_contract
    (coupledField hτ Y η good K) (fun s => budgetData Y η good s (K s))
    (sourceList τ Y η good) (coupledField_projection hτ Y η good K)
    (fun s => budget_data_raw_ac Y η good s (K s))
    (fun s i => read Y η good s i.val)
    (fun s i => ∃ d ∈ Ioc (D Y / 2) (D Y), d ∣ s.val + i.val)
    (fun s i hi => read_has_divisor Y η hη good s hi) (w Y)
    (fun s => budget_data_w_support Y η good s (K s))
    (fun s => budget_data_w_unread Y η good s (K s))
  intro i
  have hp : divisorModulus (D Y) ∣ Q Y := divisor_modulus_dvd fun d hd =>
    hdQ d (mem_Icc.mp hd).1 (mem_Icc.mp hd).2
  have heq : (∑ s, (coupledField hτ Y η good K).π s *
      (@ite ℝ (∃ d ∈ Ioc (D Y / 2) (D Y), d ∣ s.val + i.val)
        (Classical.propDecidable _) 1 0)) = divisorDensity (D Y) := by
    convert fin_mean_divisor_support (Q_pos Y) hp i.val using 1
    apply sum_congr rfl
    intro s _
    rw [coupledField_initial_weights]
    dsimp only [initialWeight]
    split_ifs <;> rfl
  exact heq.le

#print axioms field_geometry
#print axioms coupledField_projection
#print axioms coupledField_atom
#print axioms coupledField_entropy_budget
#print axioms coupledField_budget_density

end LambertDigits.Binary.ProxyModel
