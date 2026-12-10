import LambertDigits.Foundations.Canonical.Binary.TypeSupport
import Mathlib.Data.Int.ModEq

/-!
# A positive-rate geometric progression in each proxy phase

The subcell is zero and the column step is `t`. This avoids any extra
coprimality requirement on a rational type weight.
-/

noncomputable section

open scoped NNReal

namespace LambertDigits.Binary

def typeProgressionIndex {r : ℕ} (hr : 1 ≤ r) (t ψ : ℕ) (T : LocalType) (k : ℕ) :
    ProxyIndex r :=
  (((T.2 : ℤ) - (ψ : ℤ)) + (k : ℤ) * t, ⟨0, by omega⟩, T)

theorem typeProgressionIndex_injective {r t : ℕ} (hr : 1 ≤ r) (ht : 1 ≤ t)
    (ψ : ℕ) (T : LocalType) : Function.Injective (typeProgressionIndex hr t ψ T) := by
  intro k l hkl
  have h := congrArg Prod.fst hkl
  change ((T.2 : ℤ) - ψ) + (k : ℤ) * t = ((T.2 : ℤ) - ψ) + (l : ℤ) * t at h
  have ht0 : (t : ℤ) ≠ 0 := by exact_mod_cast (by omega : t ≠ 0)
  exact_mod_cast mul_right_cancel₀ ht0 (add_left_cancel h)

theorem proxyRate_typeProgression {c r t : ℕ} (d : GeneralLocalData (c ^ t))
    (hr : 1 ≤ r) (ψ : ℕ) (T : LocalType) (k : ℕ) :
    proxyRate d ψ (typeProgressionIndex hr t ψ T k) =
      Real.toNNReal ((t : ℝ) / r * typeDensity d (phasePeriod r t) T) := by
  have hmod : Int.ModEq (t : ℤ)
      (0 - (r : ℤ) * ((ψ : ℤ) + (((T.2 : ℤ) - ψ) + (k : ℤ) * t)))
      (-(r : ℤ) * T.2) := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨(r : ℤ) * k, ?_⟩
    ring
  simp only [proxyRate, typeProgressionIndex, Nat.cast_zero, hmod, ↓reduceIte]

theorem proxyRate_typeProgression_pos {c r t : ℕ} (d : GeneralLocalData (c ^ t))
    (hr : 1 ≤ r) (ht : 1 ≤ t) (ψ : ℕ) {T : LocalType}
    (hT : 0 < typeDensity d (phasePeriod r t) T) (k : ℕ) :
    0 < proxyRate d ψ (typeProgressionIndex hr t ψ T k) := by
  rw [proxyRate_typeProgression]
  apply Real.toNNReal_pos.mpr
  apply mul_pos _ hT
  apply div_pos <;> exact_mod_cast (by omega : 0 < _)

/-- The selected jumps are an exact geometric series with ratio `B^(-t)`. -/
theorem proxyJump_typeProgression {c r t : ℕ} (d : GeneralLocalData (c ^ t))
    (hc : 2 ≤ c) (hr : 1 ≤ r) (ψ : ℕ) (T : LocalType) (k : ℕ) :
    proxyJump d (typeProgressionIndex hr t ψ T k) =
      ((typeWeight d T : ℝ) * ((c ^ r : ℕ) : ℝ) ^ (-((T.2 : ℤ) - ψ))) /
        (((c ^ r : ℕ) : ℝ) ^ t) ^ k := by
  have hB : ((c ^ r : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast pow_ne_zero r (by omega : c ≠ 0)
  have he : -(((T.2 : ℤ) - ψ) + (k : ℤ) * t) =
      -((T.2 : ℤ) - ψ) - ((t * k : ℕ) : ℤ) := by
    push_cast
    ring
  simp only [proxyJump, typeProgressionIndex, pow_zero, one_mul]
  rw [he, zpow_sub₀ hB, zpow_natCast, pow_mul, mul_div_assoc]

/-- A single nonzero rational type supplies a positive-rate independent
Poisson progression in every phase. -/
theorem exists_positive_proxy_progression {c r t : ℕ} (d : GeneralLocalData (c ^ t))
    (hr : 1 ≤ r) (ht : 1 ≤ t) (hq : 0 < phasePeriod r t) (ψ : ℕ) :
    ∃ T : LocalType, typeWeight d T ≠ 0 ∧
      Function.Injective (typeProgressionIndex hr t ψ T) ∧
      ∀ k : ℕ, 0 < proxyRate d ψ (typeProgressionIndex hr t ψ T k) := by
  obtain ⟨T, hπ, hW⟩ := exists_typeDensity_pos_weight_ne_zero d hq
  exact ⟨T, hW, typeProgressionIndex_injective hr ht ψ T,
    proxyRate_typeProgression_pos d hr ht ψ hπ⟩

/-- The exact interface for a generic geometric Poisson atomlessness lemma. -/
theorem exists_geometric_proxy_progression {c r t : ℕ} (d : GeneralLocalData (c ^ t))
    (hc : 2 ≤ c) (hr : 1 ≤ r) (ht : 1 ≤ t) (hq : 0 < phasePeriod r t) (ψ : ℕ) :
    ∃ f : ℕ → ProxyIndex r, ∃ rate : ℝ≥0, ∃ A : ℝ, ∃ b : ℕ,
      Function.Injective f ∧ 0 < rate ∧ A ≠ 0 ∧ 2 ≤ b ∧
      ∀ k : ℕ, proxyRate d ψ (f k) = rate ∧ proxyJump d (f k) = A / (b : ℝ) ^ k := by
  obtain ⟨T, hπ, hW⟩ := exists_typeDensity_pos_weight_ne_zero d hq
  have hB : 2 ≤ c ^ r := by
    calc
      _ ≤ c := hc
      _ = c ^ 1 := (pow_one _).symm
      _ ≤ c ^ r := Nat.pow_le_pow_right (by omega) hr
  have hb : 2 ≤ (c ^ r) ^ t := by
    calc
      _ ≤ c ^ r := hB
      _ = (c ^ r) ^ 1 := (pow_one _).symm
      _ ≤ (c ^ r) ^ t := Nat.pow_le_pow_right (by omega) ht
  have hRate : 0 < Real.toNNReal ((t : ℝ) / r * typeDensity d (phasePeriod r t) T) := by
    apply Real.toNNReal_pos.mpr
    apply mul_pos _ hπ
    apply div_pos <;> exact_mod_cast (by omega : 0 < _)
  have hB0 : ((c ^ r : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : c ^ r ≠ 0)
  have hWreal : (typeWeight d T : ℝ) ≠ 0 := by exact_mod_cast hW
  refine ⟨typeProgressionIndex hr t ψ T,
    Real.toNNReal ((t : ℝ) / r * typeDensity d (phasePeriod r t) T),
    (typeWeight d T : ℝ) * ((c ^ r : ℕ) : ℝ) ^ (-((T.2 : ℤ) - ψ)), (c ^ r) ^ t,
    typeProgressionIndex_injective hr ht ψ T, hRate,
    mul_ne_zero hWreal (zpow_ne_zero _ hB0), hb, ?_⟩
  intro k
  refine ⟨proxyRate_typeProgression d hr ψ T k, ?_⟩
  simpa only [Nat.cast_pow] using proxyJump_typeProgression d hc hr ψ T k

#print axioms proxyJump_typeProgression
#print axioms exists_positive_proxy_progression
#print axioms exists_geometric_proxy_progression

end LambertDigits.Binary
