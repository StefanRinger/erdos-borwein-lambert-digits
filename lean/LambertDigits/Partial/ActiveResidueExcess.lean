import LambertDigits.Partial.ActiveClassExcess

/-! Residue-test definitions for the low-frequency comparison. -/

noncomputable section
open Finset Filter Real LambertDigits.Arithmetic.Model LambertDigits.Collision MeasureTheory
open LambertDigits.Binary.ProxyScaleTransfer
open scoped BigOperators Topology Classical

namespace LambertDigits.NumberFields.Galois

def residueClassesTest (L : ℕ) (ξ : Fin L) (n : ℕ) : ℝ :=
  if n % L = ξ.val then 1 else 0

theorem residue_classes_test_periodic (L : ℕ) (ξ : Fin L) :
    Function.Periodic (residueClassesTest L ξ) L := by
  intro n
  simp [residueClassesTest, Nat.add_mod]

theorem residue_classes_test_binary (L : ℕ) (ξ : Fin L) (n : ℕ) :
    residueClassesTest L ξ n = 0 ∨ residueClassesTest L ξ n = 1 := by
  by_cases h : n % L = ξ.val <;> simp [residueClassesTest, h]

theorem residue_classes_test_mean (L : ℕ) (ξ : Fin L) :
    residueAverage L (residueClassesTest L ξ) = 1 / (L : ℝ) := by
  unfold residueAverage
  congr 1
  calc
    _ = residueClassesTest L ξ ξ.val := by
      apply sum_eq_single ξ.val
      · intro n hn hne
        simp only [residueClassesTest, Nat.mod_eq_of_lt (mem_range.mp hn), if_neg hne]
      · intro hnot
        exact False.elim (hnot (mem_range.mpr ξ.isLt))
    _ = 1 := by simp [residueClassesTest, Nat.mod_eq_of_lt ξ.isLt]

theorem residue_classes_test_phase {t L : ℕ} (ht : 0 < t) (hdiv : t ∣ L)
    (ξ : Fin L) (n : ℕ) (hn : residueClassesTest L ξ n ≠ 0) :
    n % t = ξ.val % t := by
  have hξ : n % L = ξ.val := by
    by_contra h
    simp only [residueClassesTest, if_neg h] at hn
    exact hn rfl
  rw [← Nat.mod_mod_of_dvd n hdiv, hξ]

namespace PartiallyActiveData

variable {c t : ℕ} (d : PartiallyActiveData c t)

def activeResidueClassesExcess (L : ℕ) (ξ : Fin L) : ℝ → ℝ :=
  d.activeClassesExcess (fun n => n % L = ξ.val)
    ((t : ℝ) * (1 / (L : ℝ)) ^ 2 / 2)

end PartiallyActiveData
end LambertDigits.NumberFields.Galois

namespace LambertDigits.Partial
open LambertDigits.NumberFields.Galois
variable {c t : ℕ} (d : PartiallyActiveData c t)

/-- Paper: thm:res-partial (Theorem 3.19(ii)), each genuine active
source residue has vanishing positive collision excess on all real scales.
-/
theorem activeResidueExcessOfHighInput
    (hhigh : UniformHighFrequencyInput d.activeProxyHighSum)
    {L : ℕ} (hL : 0 < L) (htL : t ∣ L) (ξ : Fin L) :
    Tendsto (d.activeResidueClassesExcess L ξ) atTop (𝓝 0) := by
  obtain ⟨M, rfl⟩ := htL
  have hM : 0 < M := Nat.pos_of_ne_zero (fun h => by simp [h] at hL)
  letI : NeZero M := ⟨hM.ne'⟩
  have hh := classExcessTendstoOfHighInput d hhigh
    (residueClassesTest (t * M) ξ) (residue_classes_test_periodic _ ξ)
    (residue_classes_test_binary _ ξ)
    (⟨ξ.val % t, Nat.mod_lt _ d.one_le_t⟩ : Fin t)
    (residue_classes_test_phase d.one_le_t (dvd_mul_right _ _) ξ)
  rw [residue_classes_test_mean] at hh
  simpa only [PartiallyActiveData.activeResidueClassesExcess, residueClassesTest,
    ite_eq_left_iff, zero_ne_one, imp_false, not_not] using hh

/-- Paper: thm:res-partial (Theorem 3.19(ii)), nonhalf activity closes
the actual residue excess with no remaining arithmetic input.
-/
theorem activeResidueExcessTendsto
    (hAS : LambertDigits.Correlation.Interface.TheoremASPartialUniform)
    (hhalf : d.factors.κ₀ ≠ (1 / 2 : ℝ))
    {L : ℕ} (hL : 0 < L) (htL : t ∣ L) (ξ : Fin L) :
    Tendsto (d.activeResidueClassesExcess L ξ) atTop (𝓝 0) :=
  activeResidueExcessOfHighInput d (partialUniformHighFrequencyInput d hAS hhalf)
    hL htL ξ

end LambertDigits.Partial
