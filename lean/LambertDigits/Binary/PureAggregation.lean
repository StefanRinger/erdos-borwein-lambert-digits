import LambertDigits.Binary.PureCoordinates
import LambertDigits.Binary.CircleOrbit
import Mathlib.Data.Finsupp.Encodable

/-!
# Actual pure Poisson rates from type aggregation

For the comparison it is convenient to retain all integer columns and all
integer unit labels at first. Nonpositive columns and the zero unit have
zero jump on the circle; impossible non-coprime units have zero density.
-/

noncomputable section
open Filter MeasureTheory
open scoped Topology NNReal ENNReal BigOperators

namespace LambertDigits.Binary

abbrev PureAllIndex (r : ℕ) := ℤ × Fin r × ℤ

def pureAllRate {c r t : ℕ} {d : GeneralLocalData (c ^ t)}
    (s : PureLocalData d) (ψ : ℕ) (i : PureAllIndex r) : ℝ≥0 :=
  Real.toNNReal ((t : ℝ) / r * pureMarkDensity s r i.2.2
    ((i.2.1.val : ℤ) - (r : ℤ) * ((ψ : ℤ) + i.1)))

def pureAllJump (c r : ℕ) (i : PureAllIndex r) : ℝ :=
  (i.2.2 : ℝ) * (c : ℝ)^i.2.1.val * ((c^r : ℕ) : ℝ)^(-i.1)

def pureJump (c r : ℕ) (i : PureIndex r) : ℝ :=
  (i.2.2 : ℝ) * (c : ℝ)^i.2.1.val / ((c^r : ℕ) : ℝ)^(i.1+1)

def pureGroupLabel {c r t : ℕ} {d : GeneralLocalData (c ^ t)}
    (s : PureLocalData d) (i : ProxyIndex r) : PureAllIndex r :=
  (i.1, i.2.1, typePureUnit s i.2.2)

/-- At fixed column and subcell, the aggregation fiber is exactly its set of unit types. -/
def pureGroupFiberEquiv {c r t : ℕ} {d : GeneralLocalData (c ^ t)}
    (s : PureLocalData d) (i : PureAllIndex r) :
    (pureGroupLabel s ⁻¹' {i}) ≃ {T : LocalType // typePureUnit s T = i.2.2} where
  toFun z := ⟨z.1.2.2, congrArg (fun j : PureAllIndex r => j.2.2) z.property⟩
  invFun T := ⟨(i.1, i.2.1, T.1), by
    change (i.1, i.2.1, typePureUnit s T.1) = i
    rw [T.property]⟩
  left_inv z := by
    apply Subtype.ext
    have h : pureGroupLabel s z.1 = i := z.property
    have h1 := congrArg Prod.fst h
    have h2 := congrArg (fun j : PureAllIndex r => j.2.1) h
    apply Prod.ext
    · exact h1.symm
    · apply Prod.ext
      · exact h2.symm
      · rfl
  right_inv T := by apply Subtype.ext; rfl

theorem pureMarkDensity_nonneg {c t : ℕ} {d : GeneralLocalData (c ^ t)}
    (s : PureLocalData d) (r : ℕ) (hq : 0 < phasePeriod r t) (u φ : ℤ) :
    0 ≤ pureMarkDensity s r u φ := by
  rw [pureMarkDensity_eq_tsum_types s r hq]
  apply tsum_nonneg
  intro T
  split_ifs
  · exact typeDensity_nonneg d _ T
  · rfl

theorem pureMarkDensity_eq_zero_of_not_coprime {c t : ℕ} {d : GeneralLocalData (c ^ t)}
    (s : PureLocalData d) (hc : 2 ≤ c) (r : ℕ) (hq : 0 < phasePeriod r t)
    (u φ : ℤ) (hu : u ≠ 0) (hcop : ¬ Nat.Coprime u.natAbs c) :
    pureMarkDensity s r u φ = 0 := by
  classical
  rw [pureMarkDensity_eq_tsum_types s r hq]
  have hz : ∀ T : LocalType, (if typePureUnit s T = u ∧ typePurePhase s r T = φ % t then
      typeDensity d (phasePeriod r t) T else 0) = 0 := by
    intro T
    split_ifs with hT
    · by_contra hπ
      have hprime : ∀ p ∈ T.1.support, Nat.Prime p :=
        fun p hp => typeDensity_ne_zero_support_prime d hq hπ hp
      have hU : typePureUnit s T ≠ 0 := by rwa [hT.1]
      have hh := typePureUnit_coprime s hc T hprime hU
      rw [hT.1] at hh
      exact hcop hh
    · rfl
  simp only [hz, tsum_zero]

/-- The two-sided pure jump is integral in every nonpositive column. -/
theorem pureAllJump_circle_eq_zero_of_nonpos (c r : ℕ) (i : PureAllIndex r)
    (hj : i.1 ≤ 0) : (pureAllJump c r i : UnitAddCircle) = 0 := by
  have hnj : 0 ≤ -i.1 := neg_nonneg.mpr hj
  have hz : -i.1 = ((-i.1).toNat : ℤ) := (Int.toNat_of_nonneg hnj).symm
  rw [pureAllJump, hz, zpow_natCast]
  convert circle_intCast_eq_zero (i.2.2 * (c : ℤ)^i.2.1.val * (c^r : ℕ)^(-i.1).toNat) using 1 <;>
    push_cast <;> rfl

/-- Positive columns are naturally indexed by `n+1`, exactly as in the pure law. -/
def purePositiveIndexEquiv (r : ℕ) :
    PureIndex r ≃ {i : PureAllIndex r // 0 < i.1} where
  toFun i := ⟨((i.1+1 : ℕ), i.2.1, i.2.2), by positivity⟩
  invFun i := ((i.1.1 - 1).toNat, i.1.2.1, i.1.2.2)
  left_inv i := by
    apply Prod.ext
    · simp
    · rfl
  right_inv i := by
    apply Subtype.ext
    apply Prod.ext
    · dsimp
      rw [Int.toNat_of_nonneg (by omega : 0 ≤ i.1.1 - 1)]
      ring
    · rfl

/-- Real form of the phase-dependent type rate. -/
theorem typePureRate_coe {c r t : ℕ} {d : GeneralLocalData (c ^ t)}
    (s : PureLocalData d) (ψ : ℕ) (i : ProxyIndex r) :
    (typePureRate s ψ i : ℝ) =
      if typePurePhase s r i.2.2 =
          ((i.2.1.val : ℤ) - (r : ℤ) * ((ψ : ℤ) + i.1)) % t then
        (t : ℝ) / r * typeDensity d (phasePeriod r t) i.2.2 else 0 := by
  have hn : 0 ≤ (t : ℝ) / r * typeDensity d (phasePeriod r t) i.2.2 :=
    mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (typeDensity_nonneg d _ _)
  have hcnd : Int.ModEq (t : ℤ)
      ((i.2.1.val : ℤ) - (r : ℤ) * ((ψ : ℤ) + i.1))
      (typePureDelta s i.2.2 - (r : ℤ) * i.2.2.2) ↔
      typePurePhase s r i.2.2 =
        ((i.2.1.val : ℤ) - (r : ℤ) * ((ψ : ℤ) + i.1)) % t := by
    exact eq_comm
  unfold typePureRate
  simp only [hcnd]
  split_ifs <;> simp only [Real.coe_toNNReal _ hn, NNReal.coe_zero]

/-- The all-column pure rate is exactly the sum of the original type rates in its fiber. -/
theorem pureAllRate_eq_fiber_sum {c r t : ℕ} {d : GeneralLocalData (c ^ t)}
    (s : PureLocalData d) (hq : 0 < phasePeriod r t) (ψ : ℕ) (i : PureAllIndex r) :
    (pureAllRate s ψ i : ℝ) =
      ∑' z : pureGroupLabel s ⁻¹' {i}, (typePureRate s ψ z.1 : ℝ) := by
  classical
  have hn : 0 ≤ (t : ℝ) / r * pureMarkDensity s r i.2.2
      ((i.2.1.val : ℤ) - (r : ℤ) * ((ψ : ℤ) + i.1)) :=
    mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (pureMarkDensity_nonneg s r hq _ _)
  rw [pureAllRate, Real.coe_toNNReal _ hn, pureMarkDensity_eq_tsum_types s r hq, ← tsum_mul_left]
  symm
  calc
    _ = ∑' T : {T : LocalType // typePureUnit s T = i.2.2},
        (typePureRate s ψ (i.1, i.2.1, T.1) : ℝ) :=
      ((pureGroupFiberEquiv s i).symm.tsum_eq
        (fun z : pureGroupLabel s ⁻¹' {i} => (typePureRate s ψ z.1 : ℝ))).symm
    _ = ∑' T : {T : LocalType // typePureUnit s T = i.2.2},
        (if typePurePhase s r T.1 =
          ((i.2.1.val : ℤ) - (r : ℤ) * ((ψ : ℤ) + i.1)) % t then
          (t : ℝ) / r * typeDensity d (phasePeriod r t) T.1 else 0) := by
      apply tsum_congr
      intro T
      exact typePureRate_coe s ψ (i.1, i.2.1, T.1)
    _ = _ := by
      refine (tsum_subtype {T : LocalType | typePureUnit s T = i.2.2}
        (fun T : LocalType => if typePurePhase s r T =
          ((i.2.1.val : ℤ) - (r : ℤ) * ((ψ : ℤ) + i.1)) % t then
          (t : ℝ) / r * typeDensity d (phasePeriod r t) T else 0)).trans ?_
      apply tsum_congr
      intro T
      by_cases hU : typePureUnit s T = i.2.2 <;>
        by_cases hP : typePurePhase s r T =
          ((i.2.1.val : ℤ) - (r : ℤ) * ((ψ : ℤ) + i.1)) % t <;>
        simp [Set.indicator, hU, hP]

#print axioms pureGroupFiberEquiv
#print axioms pureMarkDensity_eq_zero_of_not_coprime
#print axioms pureAllJump_circle_eq_zero_of_nonpos
#print axioms purePositiveIndexEquiv
#print axioms typePureRate_coe
#print axioms pureAllRate_eq_fiber_sum

end LambertDigits.Binary
