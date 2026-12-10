import LambertDigits.Binary.FiniteTypes
import LambertDigits.Binary.PoissonGrouping
import LambertDigits.Binary.ProxyModelBudget
import Mathlib.Data.Finsupp.Encodable

/-!
# The literal finite-label Poisson model is the cutoff proxy model

The aggregation retains the bilateral column and subcell and replaces the
full type by its finite valuation/source label. Its fiber rates are exactly
the actual finite source densities; possible types have exactly the decoded
cutoff weight. Countable Poisson superposition therefore identifies the
actual circle measures and transports their absolute circle-norm budget.
-/

noncomputable section
open Filter Finset MeasureTheory
open scoped BigOperators Topology NNReal Classical

namespace LambertDigits.Binary

abbrev FiniteProxyIndex {c r t : ℕ} (d : GeneralLocalData (c ^ t))
    (sites : Finset ℕ) (k : ℕ) :=
  ℤ × Fin r × FiniteProxyLabel d sites k (phasePeriod r t)

def finiteProxyModelRate {c r t : ℕ} (d : GeneralLocalData (c ^ t))
    (sites : Finset ℕ) (k ψ : ℕ) (i : FiniteProxyIndex (r := r) d sites k) : ℝ≥0 :=
  finiteProxyRate d sites k ψ i.1 i.2.1 i.2.2

def finiteProxyModelJump {c r t : ℕ} (d : GeneralLocalData (c ^ t))
    (sites : Finset ℕ) (k : ℕ) (i : FiniteProxyIndex (r := r) d sites k) : ℝ :=
  (c : ℝ) ^ i.2.1.val * (finiteProxyWeight d sites k (phasePeriod r t) i.2.2 : ℝ) *
    ((c ^ r : ℕ) : ℝ) ^ (-i.1)

def finiteProxyModelMeasure {c r t : ℕ} (d : GeneralLocalData (c ^ t))
    (sites : Finset ℕ) (k ψ : ℕ) : Measure UnitAddCircle :=
  poissonCircleLaw (finiteProxyModelRate (r := r) d sites k ψ)
    (finiteProxyModelJump (r := r) d sites k)

instance finiteProxyModelMeasure_isProbability {c r t : ℕ} (d : GeneralLocalData (c ^ t))
    (sites : Finset ℕ) (k ψ : ℕ) :
    IsProbabilityMeasure (finiteProxyModelMeasure (r := r) d sites k ψ) := by
  unfold finiteProxyModelMeasure
  infer_instance

def finiteProxyModelLaw {c r t : ℕ} (d : GeneralLocalData (c ^ t))
    (sites : Finset ℕ) (k ψ : ℕ) : FiniteMeasure UnitAddCircle :=
  ⟨finiteProxyModelMeasure (r := r) d sites k ψ, inferInstance⟩

def finiteProxyGroupLabel {c r t : ℕ} (d : GeneralLocalData (c ^ t))
    (sites : Finset ℕ) (k : ℕ) (hq : 0 < phasePeriod r t) (i : ProxyIndex r) :
    FiniteProxyIndex (r := r) d sites k :=
  (i.1, i.2.1, typeFiniteLabel d sites k hq i.2.2)

/-- A grouping fiber only varies its full local type. -/
def finiteProxyGroupFiberEquiv {c r t : ℕ} (d : GeneralLocalData (c ^ t))
    (sites : Finset ℕ) (k : ℕ) (hq : 0 < phasePeriod r t)
    (i : FiniteProxyIndex (r := r) d sites k) :
    (finiteProxyGroupLabel d sites k hq ⁻¹' {i}) ≃
      {T : LocalType // typeFiniteLabel d sites k hq T = i.2.2} where
  toFun z := ⟨z.1.2.2, congrArg (fun j : FiniteProxyIndex (r := r) d sites k => j.2.2) z.property⟩
  invFun T := ⟨(i.1, i.2.1, T.1), by
    change (i.1, i.2.1, typeFiniteLabel d sites k hq T.1) = i
    rw [T.property]⟩
  left_inv z := by
    apply Subtype.ext
    have hz : finiteProxyGroupLabel d sites k hq z.1 = i := z.property
    have h1 := congrArg Prod.fst hz
    have h2 := congrArg (fun j : FiniteProxyIndex (r := r) d sites k => j.2.1) hz
    apply Prod.ext
    · exact h1.symm
    · exact Prod.ext h2.symm rfl
  right_inv T := by apply Subtype.ext; rfl

theorem finiteProxyDensity_eq_tsum_typeFiber {a : ℕ} (d : GeneralLocalData a)
    {sites : Finset ℕ} (k : ℕ) {q : ℕ} (hq : 0 < q)
    (hprime : ∀ p ∈ sites, Nat.Prime p) (γ : FiniteProxyLabel d sites k q) :
    finiteProxyDensity d sites k q γ =
      ∑' T : {T : LocalType // typeFiniteLabel d sites k hq T = γ}, typeDensity d q T.1 := by
  rw [finiteProxyDensity_eq_tsum_typeFiniteLabel d k hq hprime]
  symm
  refine (tsum_subtype {T : LocalType | typeFiniteLabel d sites k hq T = γ}
    (typeDensity d q)).trans ?_
  apply tsum_congr
  intro T
  by_cases hT : typeFiniteLabel d sites k hq T = γ <;> simp [Set.indicator, hT]

theorem proxyRate_cut_typeFiber_coe {c r t : ℕ} (d : GeneralLocalData (c ^ t))
    (sites : Finset ℕ) (k : ℕ) (hq : 0 < phasePeriod r t) (ψ : ℕ) (j : ℤ) (ρ : Fin r)
    (γ : FiniteProxyLabel d sites k (phasePeriod r t)) (T : LocalType)
    (hT : typeFiniteLabel d sites k hq T = γ) :
    (proxyRate (d.cut sites k) ψ (j, ρ, T) : ℝ) =
      if Int.ModEq (t : ℤ) ((ρ.val : ℤ) - (r : ℤ) * ((ψ : ℤ) + j))
          (-(r : ℤ) * γ.2.val) then
        (t : ℝ) / r * typeDensity d (phasePeriod r t) T else 0 := by
  by_cases hπ : typeDensity d (phasePeriod r t) T = 0
  · simp [proxyRate_cut, proxyRate, hπ]
  · have hξ : T.2 = γ.2.val :=
      (typeFiniteLabel_residue_of_density_ne_zero d sites k hq T hπ).symm.trans
        (congrArg (fun z : FiniteProxyLabel d sites k (phasePeriod r t) => z.2.val) hT)
    have hn : 0 ≤ (t : ℝ) / r * typeDensity d (phasePeriod r t) T :=
      mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (typeDensity_nonneg d _ _)
    rw [proxyRate_cut]
    unfold proxyRate
    simp only [hξ]
    split_ifs <;> simp only [Real.coe_toNNReal _ hn, NNReal.coe_zero]

/-- Exact real-valued rate summation in every finite-label fiber. -/
theorem finiteProxyModelRate_eq_fiber_sum {c r t : ℕ} (d : GeneralLocalData (c ^ t))
    {sites : Finset ℕ} (k : ℕ) (hq : 0 < phasePeriod r t)
    (hprime : ∀ p ∈ sites, Nat.Prime p) (ψ : ℕ)
    (i : FiniteProxyIndex (r := r) d sites k) :
    (finiteProxyModelRate d sites k ψ i : ℝ) =
      ∑' z : finiteProxyGroupLabel d sites k hq ⁻¹' {i},
        (proxyRate (d.cut sites k) ψ z.1 : ℝ) := by
  have hfiber : (∑' z : finiteProxyGroupLabel d sites k hq ⁻¹' {i},
        (proxyRate (d.cut sites k) ψ z.1 : ℝ)) =
      ∑' T : {T : LocalType // typeFiniteLabel d sites k hq T = i.2.2},
        if Int.ModEq (t : ℤ) ((i.2.1.val : ℤ) - (r : ℤ) * ((ψ : ℤ) + i.1))
            (-(r : ℤ) * i.2.2.2.val) then
          (t : ℝ) / r * typeDensity d (phasePeriod r t) T.1 else 0 := by
    calc
      _ = ∑' T : {T : LocalType // typeFiniteLabel d sites k hq T = i.2.2},
          (proxyRate (d.cut sites k) ψ (i.1, i.2.1, T.1) : ℝ) :=
        ((finiteProxyGroupFiberEquiv d sites k hq i).symm.tsum_eq
          (fun z : finiteProxyGroupLabel d sites k hq ⁻¹' {i} =>
            (proxyRate (d.cut sites k) ψ z.1 : ℝ))).symm
      _ = _ := tsum_congr (fun T =>
        proxyRate_cut_typeFiber_coe d sites k hq ψ i.1 i.2.1 i.2.2 T.1 T.property)
  have hn : 0 ≤ (t : ℝ) / r * finiteProxyDensity d sites k (phasePeriod r t) i.2.2 :=
    mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (finiteProxyDensity_nonneg d sites k _ _)
  rw [hfiber, finiteProxyModelRate, finiteProxyRate]
  split_ifs with hcond
  · rw [Real.coe_toNNReal _ hn, tsum_mul_left,
      ← finiteProxyDensity_eq_tsum_typeFiber d k hq hprime i.2.2]
  · simp only [hcond, if_false, NNReal.coe_zero, tsum_zero]

/-- The finite decoder changes no positive-rate cutoff jump. -/
theorem finiteProxyGroup_jump_match {c r t : ℕ} (d : GeneralLocalData (c ^ t))
    (sites : Finset ℕ) (k : ℕ) (hq : 0 < phasePeriod r t) (hS : d.S₀ ⊆ sites)
    (ψ : ℕ) (i : ProxyIndex r) :
    proxyRate (d.cut sites k) ψ i = 0 ∨
      (proxyJump (d.cut sites k) i : UnitAddCircle) =
        (finiteProxyModelJump d sites k (finiteProxyGroupLabel d sites k hq i) : UnitAddCircle) := by
  by_cases hπ : typeDensity d (phasePeriod r t) i.2.2 = 0
  · left
    simp [proxyRate_cut, proxyRate, hπ]
  · right
    apply congrArg (fun x : ℝ => (x : UnitAddCircle))
    change (c : ℝ) ^ i.2.1.val * (typeWeight (d.cut sites k) i.2.2 : ℝ) *
        ((c ^ r : ℕ) : ℝ) ^ (-i.1) =
      (c : ℝ) ^ i.2.1.val *
        (finiteProxyWeight d sites k (phasePeriod r t) (typeFiniteLabel d sites k hq i.2.2) : ℝ) *
          ((c ^ r : ℕ) : ℝ) ^ (-i.1)
    rw [typeWeight_cut_eq_finiteProxyWeight d sites k hq hS i.2.2 hπ]

/-- The absolute circle-norm budget transfers to the literal finite labels. -/
theorem finiteProxyModel_circle_budget_summable {c r t : ℕ} (d : GeneralLocalData (c ^ t))
    (hc : 2 ≤ c) (hr : 1 ≤ r) (ht : 1 ≤ t) {sites : Finset ℕ}
    (hprime : ∀ p ∈ sites, Nat.Prime p) (hS : d.S₀ ⊆ sites) (k ψ : ℕ) :
    Summable (fun i : FiniteProxyIndex (r := r) d sites k =>
      (finiteProxyModelRate d sites k ψ i : ℝ) *
        ‖(finiteProxyModelJump d sites k i : UnitAddCircle)‖) := by
  have hq : 0 < phasePeriod r t := Nat.div_pos (Nat.gcd_le_right r (by omega))
    (Nat.gcd_pos_of_pos_right r (by omega))
  exact (poisson_grouped_circleMoment (proxyRate (r := r) (d.cut sites k) ψ)
    (proxyJump (r := r) (d.cut sites k)) (finiteProxyModelRate (r := r) d sites k ψ)
    (finiteProxyModelJump (r := r) d sites k) (finiteProxyGroupLabel d sites k hq)
    (proxy_circle_budget_summable (d.cut sites k) hc hr ht ψ)
    (finiteProxyGroup_jump_match d sites k hq hS ψ)
    (finiteProxyModelRate_eq_fiber_sum d k hq hprime ψ)).summable

/-- Equality of the actual cutoff measure and the finite-label Poisson law. -/
theorem proxyCircleMeasure_cut_eq_finiteProxyModel {c r t : ℕ} (d : GeneralLocalData (c ^ t))
    (hc : 2 ≤ c) (hr : 1 ≤ r) (ht : 1 ≤ t) {sites : Finset ℕ}
    (hprime : ∀ p ∈ sites, Nat.Prime p) (hS : d.S₀ ⊆ sites) (k ψ : ℕ) :
    proxyCircleMeasure (r := r) (d.cut sites k) ψ =
      finiteProxyModelMeasure (r := r) d sites k ψ := by
  have hq : 0 < phasePeriod r t := Nat.div_pos (Nat.gcd_le_right r (by omega))
    (Nat.gcd_pos_of_pos_right r (by omega))
  change poissonCircleLaw (proxyRate (r := r) (d.cut sites k) ψ)
    (proxyJump (r := r) (d.cut sites k)) =
      poissonCircleLaw (finiteProxyModelRate (r := r) d sites k ψ)
        (finiteProxyModelJump (r := r) d sites k)
  exact poissonCircleLaw_grouped (proxyRate (r := r) (d.cut sites k) ψ)
    (proxyJump (r := r) (d.cut sites k)) (finiteProxyModelRate (r := r) d sites k ψ)
    (finiteProxyModelJump (r := r) d sites k) (finiteProxyGroupLabel d sites k hq)
    (proxy_circle_budget_summable (d.cut sites k) hc hr ht ψ)
    (finiteProxyGroup_jump_match d sites k hq hS ψ)
    (finiteProxyModelRate_eq_fiber_sum d k hq hprime ψ)

theorem proxyCircleLaw_cut_eq_finiteProxyModelLaw {c r t : ℕ} (d : GeneralLocalData (c ^ t))
    (hc : 2 ≤ c) (hr : 1 ≤ r) (ht : 1 ≤ t) {sites : Finset ℕ}
    (hprime : ∀ p ∈ sites, Nat.Prime p) (hS : d.S₀ ⊆ sites) (k ψ : ℕ) :
    proxyCircleLaw (r := r) (d.cut sites k) ψ = finiteProxyModelLaw (r := r) d sites k ψ := by
  apply Subtype.ext
  exact proxyCircleMeasure_cut_eq_finiteProxyModel d hc hr ht hprime hS k ψ

#print axioms finiteProxyModelRate_eq_fiber_sum
#print axioms finiteProxyGroup_jump_match
#print axioms finiteProxyModel_circle_budget_summable
#print axioms proxyCircleMeasure_cut_eq_finiteProxyModel

end LambertDigits.Binary
