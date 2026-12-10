import LambertDigits.Pairs.Arithmetic.FiniteClassLimits
import LambertDigits.NumberFields.Binary.Law.SourceComparison

import LambertDigits.NumberFields.Binary.Law.ResonanceUField
import LambertDigits.NumberFields.Binary.Law.ArithmeticInterfaceJointPairMeans
import LambertDigits.NumberFields.Binary.Law.ArithmeticInterfacePairClosure

/-! # Joint P2 excess from the original Ex_R -/
noncomputable section
open LambertDigits.NumberFields.Galois LambertDigits.Pairs.Arithmetic
open Finset Filter LambertDigits.Arithmetic.Model
open scoped BigOperators Topology Classical
namespace LambertDigits.NumberFields.Binary.Law.PartiallyActiveUField
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Additive.Model.TameModel
open LambertDigits.NumberFields.Binary.Law.PartiallyActiveField
variable {c t : ℕ} (d : PartiallyActiveData c t)

theorem Ptwo_upper_eventually (r C R : ℕ) (hr : 0 < r) (hC : d.C ≤ (C : ℝ)) :
    ∀ᶠ Y : ℝ in atTop,
      ∀ K : ∀ s : Fin (Q Y), DataSourceModel.Coupling d C Y s,
      (field d r C R Y (1 / 2) (goodClass C Y) K).Ptwo /
          LambertDigits.Additive.Model.TameParameters.J C Y (1 / 2) ≤
        PartiallyActiveClassField.pairFactor C (1 / 2) Y *
          (∑ γ : Fin ((c ^ r) ^ R), d.collisionMean r R γ.val (1 / 2) Y) +
        ((c ^ r) ^ R : ℕ) * PartiallyActiveClassField.pairError d C (1 / 2) Y := by
  have hh : ∀ᶠ Y : ℝ in atTop, ∀ γ : Fin ((c ^ r) ^ R),
      ∀ K : ∀ s : Fin (Q Y), DataSourceModel.Coupling d C Y s,
      (PartiallyActiveClassField.field d r C R γ.val Y (1 / 2) (goodClass C Y) K).Ptwo /
          LambertDigits.Additive.Model.TameParameters.J C Y (1 / 2) ≤
        PartiallyActiveClassField.pairFactor C (1 / 2) Y *
          d.collisionMean r R γ.val (1 / 2) Y +
        PartiallyActiveClassField.pairError d C (1 / 2) Y := by
    rw [Filter.eventually_all]
    intro γ
    exact PartiallyActiveClassField.field_Ptwo_transfer_eventually d r C R γ.val hr hC
      (1 / 2) (by norm_num) le_rfl
  filter_upwards [hh] with Y hY
  intro K
  rw [Ptwo_sum, sum_div]
  calc
    _ ≤ ∑ γ : Fin ((c ^ r) ^ R),
        (PartiallyActiveClassField.pairFactor C (1 / 2) Y *
          d.collisionMean r R γ.val (1 / 2) Y +
        PartiallyActiveClassField.pairError d C (1 / 2) Y) :=
      sum_le_sum (fun γ _ => hY γ K)
    _ = _ := by simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]

theorem positive_pair_excess_of_paperExcess (r C R : ℕ)
    (hr : 0 < r) (hR : 0 < R) (hC : d.C ≤ (C : ℝ))
    {l : Filter ℝ} (hl : l ≤ atTop)
    (hex : Tendsto (d.paperExcess r R) l (𝓝 0))
    (F : ∀ Y, ReadField (Fin (Q Y)) (cellCount r C Y (1 / 2) * ((c ^ r) ^ R)) (k C Y))
    (hmodel : ∀ᶠ Y in l,
      ∃ K : ∀ s : Fin (Q Y), DataSourceModel.Coupling d C Y s,
        F Y = field d r C R Y (1 / 2) (goodClass C Y) K)
    (q : ∀ Y, Fin (Q Y) → Fin (cellCount r C Y (1 / 2) * ((c ^ r) ^ R)) → ℝ)
    (hQ : Tendsto (fun Y => (F Y).qTarget (q Y) /
        LambertDigits.Additive.Model.TameParameters.J C Y (1 / 2)) l
      (𝓝 (2 * ∑ γ : Fin ((c ^ r) ^ R), d.collisionConstant r R γ.val))) :
    Tendsto (fun Y => max 0 (((F Y).Ptwo - (F Y).qTarget (q Y)) /
      LambertDigits.Additive.Model.TameParameters.J C Y (1 / 2))) l (𝓝 0) := by
  have hC0 : 0 < C := by
    have hh := d.one_le_C.trans hC
    exact_mod_cast (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hh)
  have hA := (PartiallyActiveClassField.pairFactor_tendsto C
    (by norm_num : (0 : ℝ) < 1 / 2) le_rfl).mono_left hl
  have he := (PartiallyActiveClassField.pairError_tendsto d C hC0
    (by norm_num : (0 : ℝ) < 1 / 2) le_rfl).mono_left hl
  have hmean := d.all_sum_collisionMean_tendsto_of_paperExcess r R hr hR hl hex
  have hu := (hA.mul hmean).add (he.const_mul (((c ^ r) ^ R : ℕ) : ℝ))
  have hlimit : Tendsto (fun Y => max 0
      (PartiallyActiveClassField.pairFactor C (1 / 2) Y *
        (∑ γ : Fin ((c ^ r) ^ R), d.collisionMean r R γ.val (1 / 2) Y) +
      ((c ^ r) ^ R : ℕ) * PartiallyActiveClassField.pairError d C (1 / 2) Y -
      (F Y).qTarget (q Y) / LambertDigits.Additive.Model.TameParameters.J C Y (1 / 2))) l (𝓝 0) := by
    simpa only [mul_zero, add_zero, sub_self, max_self] using
      (tendsto_const_nhds (x := (0 : ℝ))).max (hu.sub hQ)
  apply squeeze_zero' (Eventually.of_forall (fun _ => le_max_left _ _)) _ hlimit
  filter_upwards [hmodel, (Ptwo_upper_eventually d r C R hr hC).filter_mono hl]
    with Y hF hY
  obtain ⟨K, hFK⟩ := hF
  apply max_le_max le_rfl
  rw [sub_div, hFK]
  exact sub_le_sub_right (hY K) _

end LambertDigits.NumberFields.Binary.Law.PartiallyActiveUField
