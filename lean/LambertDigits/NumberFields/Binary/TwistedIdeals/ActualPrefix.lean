import LambertDigits.NumberFields.Binary.TwistedIdeals.ClassPrefixBound
import LambertDigits.Applications.Classical.IdealsArithmetic

/-! # The uniform asymptotic for the actual twisted ideal coefficients -/
noncomputable section
open Finset NumberField Module
open scoped Classical nonZeroDivisors
namespace LambertDigits.NumberFields.Binary.TwistedIdeals
variable (K : Type*) [Field K] [NumberField K]

/-- One actual nonzero integral ideal in the inverse of each ideal class. -/
def inverseClassRepresentative (C : ClassGroup (𝓞 K)) : (Ideal (𝓞 K))⁰ :=
  (ClassGroup.mk0_surjective C⁻¹).choose

theorem inverseClassRepresentative_mk (C : ClassGroup (𝓞 K)) :
    ClassGroup.mk0 (inverseClassRepresentative K C) = C⁻¹ :=
  (ClassGroup.mk0_surjective C⁻¹).choose_spec

/-- The actual norm fibre with the multiplicative nonzero-ideal carrier. -/
abbrev FullNormFiber (n : ℕ) := {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) = n}

/-- The new and existing actual norm-fibre carriers differ only by their nonzero proof. -/
def fullNormFiberEquivExisting (n : ℕ) : FullNormFiber K n ≃ LambertDigits.Applications.Classical.IdealNormFiber K n where
  toFun I := ⟨⟨I.1.1, nonZeroDivisors.coe_ne_zero I.1⟩, I.2⟩
  invFun I := ⟨⟨I.1.1, mem_nonZeroDivisors_of_ne_zero I.1.2⟩, I.2⟩
  left_inv I := rfl
  right_inv I := rfl

instance fullNormFiber_finite (n : ℕ) : Finite (FullNormFiber K n) :=
  Finite.of_equiv (LambertDigits.Applications.Classical.IdealNormFiber K n) (fullNormFiberEquivExisting K n).symm

/-- The actual ideal-norm coefficient is the sum of its genuine ideal-class fibres. -/
theorem idealNormCount_eq_sum_inverseClasses (n : ℕ) :
    LambertDigits.Applications.Classical.idealNormCount K n =
      ∑ C : ClassGroup (𝓞 K), inverseClassNormCount K (inverseClassRepresentative K C) n := by
  have he : LambertDigits.Applications.Classical.idealNormCount K n = Nat.card (FullNormFiber K n) :=
    (Nat.card_congr (fullNormFiberEquivExisting K n)).symm
  rw [he, ← Nat.card_congr (Equiv.sigmaFiberEquiv (fun I : FullNormFiber K n => ClassGroup.mk0 I.1)),
    Nat.card_sigma]
  apply Finset.sum_congr rfl
  intro C hC
  unfold inverseClassNormCount
  apply Nat.card_congr
  refine ⟨fun I => ⟨I.1.1, ?_, I.1.2⟩,
    fun I => ⟨⟨I.1, I.2.2⟩, ?_⟩, fun I => rfl, fun I => rfl⟩
  · simpa only [inverseClassRepresentative_mk, inv_inv] using I.2
  · simpa only [inverseClassRepresentative_mk, inv_inv] using I.2.1

/-- The genuine twisted ideal-counting prefix, with r_K(n) from the existing tree. -/
def twistedIdealPrefix (q : ℕ) (χ : ZMod q → ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, (LambertDigits.Applications.Classical.idealNormCount K n : ℝ) * χ (n : ZMod q)

/-- Its actual linear coefficient is a finite sum of residue means times volumes. -/
def twistedIdealMainCoefficient (q : ℕ) (χ : ZMod q → ℝ) : ℝ :=
  ∑ C : ClassGroup (𝓞 K), inverseClassMainCoefficient K (inverseClassRepresentative K C) q χ

theorem twistedIdealPrefix_eq_sum_classes (q : ℕ) (χ : ZMod q → ℝ) (N : ℕ) :
    twistedIdealPrefix K q χ N =
      ∑ C : ClassGroup (𝓞 K), inverseClassWeightedSum K (inverseClassRepresentative K C) q χ N := by
  unfold twistedIdealPrefix inverseClassWeightedSum
  simp_rw [idealNormCount_eq_sum_inverseClasses, Nat.cast_sum, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- Qualitative case IV, section 3: every genuine periodic norm twist has its
actual linear main term and the uniform error `C_K(q^d + q N^(1−1/d))`.
The constant depends only on the number field, not on the period or the weight. -/
theorem twistedIdealPrefix_with_main_term :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℕ, 0 < q → ∀ χ : ZMod q → ℝ,
      (∀ z, |χ z| ≤ 1) → ∀ N : ℕ, 0 < N →
      |twistedIdealPrefix K q χ N - twistedIdealMainCoefficient K q χ * N| ≤
        C * ((q : ℝ) ^ finrank ℚ K + q * (N : ℝ) ^ idealBoundaryExponent K) := by
  choose C hC h using (fun c : ClassGroup (𝓞 K) =>
    inverseClassWeightedSum_with_main_term K (inverseClassRepresentative K c))
  refine ⟨∑ c, C c, Finset.sum_nonneg (fun c hc => hC c), ?_⟩
  intro q hq χ hχ N hN
  rw [twistedIdealPrefix_eq_sum_classes, twistedIdealMainCoefficient,
    Finset.sum_mul, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ c : ClassGroup (𝓞 K),
        |inverseClassWeightedSum K (inverseClassRepresentative K c) q χ N -
          inverseClassMainCoefficient K (inverseClassRepresentative K c) q χ * N| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ c : ClassGroup (𝓞 K),
        C c * ((q : ℝ) ^ finrank ℚ K + q * (N : ℝ) ^ idealBoundaryExponent K) :=
      Finset.sum_le_sum (fun c hc => h c q hq χ hχ N hN)
    _ = _ := (Finset.sum_mul ..).symm

end LambertDigits.NumberFields.Binary.TwistedIdeals
