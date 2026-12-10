import LambertDigits.Binary.PureTypes

/-!
# Pure mark densities are aggregated actual type densities
-/

noncomputable section

open Filter Finset
open scoped BigOperators Topology Classical

namespace LambertDigits.Binary

def typePureLabel {c t : ℕ} {d : GeneralLocalData (c ^ t)}
    (s : PureLocalData d) (r : ℕ) (T : LocalType) : ℤ × ℤ :=
  (typePureUnit s T, typePurePhase s r T)

theorem typePureLabel_source_eq {c r t : ℕ} {d : GeneralLocalData (c ^ t)}
    (s : PureLocalData d) (n : ℕ) :
    typePureLabel s r (sourceType d (phasePeriod r t) n) =
      (s.unitMark n, ((s.exponent n : ℤ) - (r : ℤ) * n) % t) := by
  exact Prod.ext (typePureUnit_source_eq s _ n) (typePurePhase_source_eq s n)

theorem pureMarkDensity_eq_typePredicateDensity {c t : ℕ} {d : GeneralLocalData (c ^ t)}
    (s : PureLocalData d) (r : ℕ) (u φ : ℤ) :
    pureMarkDensity s r u φ = typePredicateDensity d (phasePeriod r t)
      (fun T => typePureUnit s T = u ∧ typePurePhase s r T = φ % t) := by
  classical
  unfold pureMarkDensity LambertDigits.Resonance.ZeroBlocks.supportDensity typePredicateDensity
  apply congrArg (fun f : ℕ → ℝ => Filter.liminf f atTop)
  funext N
  let P : ℕ → Prop := fun n =>
    s.unitMark n = u ∧ ((s.exponent n : ℤ) - (r : ℤ) * n) % t = φ % t
  let A : LocalType → Prop := fun T => typePureUnit s T = u ∧ typePurePhase s r T = φ % t
  have hset : (Ioc 0 N).filter (fun n => (if P n then (1 : ℤ) else 0) ≠ 0) =
      (Ioc 0 N).filter (fun n => A (sourceType d (phasePeriod r t) n)) := by
    apply filter_congr
    intro n hn
    dsimp [P, A]
    rw [typePureUnit_source_eq, typePurePhase_source_eq]
    simp
  unfold LambertDigits.Resonance.ZeroBlocks.supportProportion typePredicateProportion LambertDigits.Resonance.ZeroBlocks.predicateProportion
  convert congrArg (fun F : Finset ℕ => (F.card : ℝ) / N) hset using 1 <;> congr

/-- The density used by the pure Poisson model is exactly the sum over
the proxy types mapping to its unit and source phase. -/
theorem pureMarkDensity_eq_tsum_types {c t : ℕ} {d : GeneralLocalData (c ^ t)}
    (s : PureLocalData d) (r : ℕ) (hq : 0 < phasePeriod r t) (u φ : ℤ) :
    pureMarkDensity s r u φ =
      ∑' T : LocalType,
        if typePureUnit s T = u ∧ typePurePhase s r T = φ % t then
          typeDensity d (phasePeriod r t) T else 0 := by
  rw [pureMarkDensity_eq_typePredicateDensity, typePredicateDensity_eq_tsum d hq]
  congr
  funext T
  by_cases hT : typePureUnit s T = u ∧ typePurePhase s r T = φ % t <;> simp [hT]

theorem pureMarkProportion_tendsto {c t : ℕ} {d : GeneralLocalData (c ^ t)}
    (s : PureLocalData d) (r : ℕ) (hq : 0 < phasePeriod r t) (u φ : ℤ) :
    Tendsto (LambertDigits.Resonance.ZeroBlocks.predicateProportion (fun n => s.unitMark n = u ∧
      ((s.exponent n : ℤ) - (r : ℤ) * n) % t = φ % t)) atTop
      (𝓝 (pureMarkDensity s r u φ)) := by
  rw [pureMarkDensity_eq_typePredicateDensity]
  have hh := typePredicateProportion_tendsto d hq
    (fun T => typePureUnit s T = u ∧ typePurePhase s r T = φ % t)
  convert hh using 1
  funext N
  unfold typePredicateProportion
  congr 1
  funext n
  dsimp only
  rw [typePureUnit_source_eq, typePurePhase_source_eq]

theorem typeWeight_ne_zero_iff_pureUnit {c t : ℕ} {d : GeneralLocalData (c ^ t)}
    (s : PureLocalData d) (hc : 2 ≤ c) (T : LocalType)
    (hprime : ∀ p ∈ T.1.support, Nat.Prime p) :
    typeWeight d T ≠ 0 ↔ typePureUnit s T ≠ 0 := by
  have hc0 : (c : ℚ) ≠ 0 := by exact_mod_cast (by omega : c ≠ 0)
  rw [typeWeight_eq_power_mul_pureUnit s hc T hprime]
  rw [mul_ne_zero_iff]
  constructor
  · intro h
    exact_mod_cast h.2
  · intro h
    exact ⟨zpow_ne_zero _ hc0, by exact_mod_cast h⟩

/-- Every nonzero pure unit appearing at a possible type is coprime to `c`. -/
theorem typePureUnit_coprime {c t : ℕ} {d : GeneralLocalData (c ^ t)}
    (s : PureLocalData d) (hc : 2 ≤ c) (T : LocalType)
    (hprime : ∀ p ∈ T.1.support, Nat.Prime p) (hU : typePureUnit s T ≠ 0) :
    Nat.Coprime (typePureUnit s T).natAbs c := by
  classical
  have hc0 : (c : ℤ) ≠ 0 := by exact_mod_cast (by omega : c ≠ 0)
  have hparts := mul_ne_zero_iff.mp hU
  have hlocal (p v : ℕ) (hp : Nat.Prime p) (hu : s.u p v ≠ 0) :
      Nat.Coprime (s.u p v).natAbs c := by
    apply s.unit p hp v
    rw [s.factor p hp v]
    exact mul_ne_zero (pow_ne_zero _ hc0) hu
  have habs (F : Finset ℕ) (f : ℕ → ℤ) :
      (∏ p ∈ F, f p).natAbs = ∏ p ∈ F, (f p).natAbs := by
    induction F using Finset.induction_on with
    | empty => simp
    | @insert p F hp ih => simp only [prod_insert hp, Int.natAbs_mul, ih]
  unfold typePureUnit
  rw [Int.natAbs_mul, habs, habs]
  apply Nat.coprime_mul_iff_left.mpr
  constructor
  · apply Nat.coprime_prod_left_iff.mpr
    intro p hp
    exact hlocal p (T.1 p) (d.S₀_prime p hp) ((prod_ne_zero_iff.mp hparts.1) p hp)
  · apply Nat.coprime_prod_left_iff.mpr
    intro p hp
    by_cases hv : 2 ≤ T.1 p
    · simp only [hv, ↓reduceIte]
      apply hlocal p (T.1 p) (hprime p (mem_sdiff.mp hp).1)
      simpa only [hv, ↓reduceIte] using (prod_ne_zero_iff.mp hparts.2) p hp
    · simp only [hv, ↓reduceIte, Int.natAbs_one]
      exact Nat.coprime_one_left c

#print axioms pureMarkDensity_eq_tsum_types
#print axioms pureMarkProportion_tendsto
#print axioms typePureUnit_coprime

end LambertDigits.Binary
