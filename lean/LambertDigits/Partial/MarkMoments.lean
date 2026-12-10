import LambertDigits.NumberFields.Galois.UnitDensities
import LambertDigits.NumberFields.Galois.UnitSums
import LambertDigits.NumberFields.Galois.ResonanceEmptyDensity
import LambertDigits.NumberFields.Galois.Series
import LambertDigits.Foundations.Canonical.Resonance_ZeroBlocks.SupportDensityFormula

/-! # Exact partially active mark densities and their finite first moment -/
noncomputable section
open Filter Finset
open scoped Classical Topology BigOperators
namespace LambertDigits.Partial
variable {c t : ℕ} (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t)

/-- Paper: lem:res-local-densities (Lemma 3.2), as extended by
thm:res-partial (Theorem 3.19(i)), every original exact mark density is nonnegative.
-/
theorem partialMarkDensityNonnegative (r : ℕ) (u φ : ℤ) :
    0 ≤ d.markDensity r u φ :=
  LambertDigits.Resonance.ZeroBlocks.supportDensity_nonneg _

/-- Paper: lem:res-local-densities (Lemma 3.2), the exact class density
is the countable sum of the actual integer-mark densities. -/
alias partialClassDensityAggregateMarks :=
  LambertDigits.NumberFields.Galois.PartiallyActiveData.classDensity_aggregate_marks

/-- Paper: lem:res-local-densities (Lemma 3.2), total nonzero mark mass
is precisely the original coefficient support density. -/
theorem partialTotalMarkMass (r : ℕ) :
    d.supportDensity = ∑ φ ∈ range t,
      ∑' u : ℤ, if u ≠ 0 then d.markDensity r u (φ : ℤ) else 0 := by
  rw [d.supportDensity_eq_phaseSum r]
  apply sum_congr rfl
  intro φ hφ
  simpa only [pow_zero, Nat.cast_one, Int.emod_one, Nat.cast_zero,
    and_true] using d.classDensity_aggregate_marks r 0 0 φ (mem_range.mp hφ)

/-- Paper: lem:res-local-densities (Lemma 3.2), the true original
support has strictly positive natural density, including signed local factors. -/
theorem partialSupportDensityPositive : 0 < d.supportDensity := by
  have hp := LambertDigits.Resonance.ZeroBlocks.supportDensity_pos
    (show LambertDigits.Resonance.ZeroBlocks.IsMStar (c ^ t) d.factors.absStar.coeff from
      ⟨d.factors.absStar, fun _ _ => rfl⟩)
  have he : LambertDigits.Resonance.ZeroBlocks.supportDensity d.factors.absStar.coeff =
      d.supportDensity := by
    change LambertDigits.Resonance.ZeroBlocks.supportDensity d.factors.absStar.coeff =
      LambertDigits.Resonance.ZeroBlocks.supportDensity d.factors.coeff
    unfold LambertDigits.Resonance.ZeroBlocks.supportDensity
    congr 1
    funext N
    simp only [LambertDigits.Resonance.ZeroBlocks.supportProportion, d.factors.absStar_coeff, abs_ne_zero]
  exact he ▸ hp

/-- Paper: lem:res-local-densities (Lemma 3.2), finite original mark
moments at one source phase are bounded by the same uniform prefix constant. -/
theorem partialFiniteMarkMomentBound (r : ℕ) (φ : ℤ) {A : ℝ} (hA : 0 ≤ A)
    (hprefix : ∀ N : ℕ, (∑ n ∈ Ioc 0 N, |(d.unitMark n : ℝ)|) ≤ A * N)
    (F : Finset ℤ) :
    (∑ u ∈ F, d.markDensity r u φ * |(u : ℝ)|) ≤ A := by
  let P (u : ℤ) (n : ℕ) := d.unitMark n = u ∧
    ((d.exponent n : ℤ) - (r : ℤ) * n) % t = φ % t
  have hterm (u : ℤ) (N : ℕ) :
      LambertDigits.Resonance.ZeroBlocks.predicateProportion (P u) N * |(u : ℝ)| =
        (∑ n ∈ Ioc 0 N, if P u n then |(u : ℝ)| else 0) / N := by
    rw [← sum_filter]
    simp only [LambertDigits.Resonance.ZeroBlocks.predicateProportion, sum_const, nsmul_eq_mul]
    dsimp [P]
    simp only [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm]
    apply congrArg (fun S : Finset ℕ => |(u : ℝ)| * ((N : ℝ)⁻¹ * (S.card : ℝ)))
    ext n
    simp only [mem_filter]
  have hsum (N : ℕ) :
      (∑ u ∈ F, LambertDigits.Resonance.ZeroBlocks.predicateProportion (P u) N * |(u : ℝ)|) ≤ A := by
    simp_rw [hterm]
    rw [← sum_div, sum_comm]
    calc
      _ ≤ (∑ n ∈ Ioc 0 N, |(d.unitMark n : ℝ)|) / N := by
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
        apply sum_le_sum
        intro n hn
        by_cases hφ : ((d.exponent n : ℤ) - (r : ℤ) * n) % t = φ % t
        · simp only [P, hφ, and_true]
          rw [sum_ite_eq]
          split_ifs <;> simp only [le_refl, abs_nonneg]
        · simp [P, hφ]
      _ ≤ (A * N) / N := div_le_div_of_nonneg_right (hprefix N) (Nat.cast_nonneg N)
      _ ≤ A := by
        by_cases hN : N = 0
        · simp [hN, hA]
        · exact le_of_eq (mul_div_cancel_right₀ A (by exact_mod_cast hN))
  have hlim := tendsto_finsetSum (x := atTop) F
    (fun u hu => (d.markProportion_tendsto r u φ).mul_const |(u : ℝ)|)
  exact le_of_tendsto hlim (Eventually.of_forall hsum)

/-- Paper: lem:res-local-densities (Lemma 3.2), the mark first moment
is genuinely summable over all integer marks and all original source phases. -/
theorem partialMarkFirstMoment (r : ℕ) :
    Summable (fun z : Fin t × ℤ => |(z.2 : ℝ)| * d.markDensity r z.2 (z.1.val : ℤ)) := by
  obtain ⟨A, hA, hpref⟩ := d.exists_unitMark_linear_prefix
  apply (summable_prod_of_nonneg (fun z =>
    mul_nonneg (abs_nonneg _) (partialMarkDensityNonnegative d r _ _))).2
  refine ⟨?_, (hasSum_fintype _).summable⟩
  intro φ
  apply summable_of_sum_le
    (fun u => mul_nonneg (abs_nonneg _) (partialMarkDensityNonnegative d r u φ.val))
  intro F
  simpa only [mul_comm] using partialFiniteMarkMomentBound d r φ.val hA.le hpref F

/-- Paper: lem:res-local-densities (Lemma 3.2), the literal prefix
bound holds for every real cutoff x>=1 with one fixed positive constant. -/
theorem partialUnitMarkRealPrefix :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x →
      (∑ n ∈ Ioc 0 ⌊x⌋₊, |(d.unitMark n : ℝ)|) ≤ C * x := by
  obtain ⟨C, hC, hbound⟩ := d.exists_unitMark_linear_prefix
  refine ⟨C, hC, ?_⟩
  intro x hx
  exact (hbound ⌊x⌋₊).trans
    (mul_le_mul_of_nonneg_left (Nat.floor_le (by linarith : 0 ≤ x)) hC.le)

end LambertDigits.Partial
#print axioms LambertDigits.Partial.partialMarkDensityNonnegative
#print axioms LambertDigits.Partial.partialClassDensityAggregateMarks
#print axioms LambertDigits.Partial.partialTotalMarkMass
#print axioms LambertDigits.Partial.partialSupportDensityPositive
#print axioms LambertDigits.Partial.partialFiniteMarkMomentBound
#print axioms LambertDigits.Partial.partialMarkFirstMoment
#print axioms LambertDigits.Partial.partialUnitMarkRealPrefix
