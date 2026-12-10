import LambertDigits.NumberFields.Binary.Law.SourceComparison
import LambertDigits.NumberFields.Binary.Law.ResonanceUField
import LambertDigits.NumberFields.Binary.Law.ResonanceCollisionModel

/-! # Uncapped actual U-targets and finite moment continuity -/
noncomputable section
open LambertDigits.NumberFields.Galois
open Finset Filter LambertDigits.Arithmetic.Model
open scoped BigOperators Topology Classical
namespace LambertDigits.NumberFields.Binary.Law
namespace PartiallyActiveClassField
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Additive.Model.TameModel LambertDigits.NumberFields.Binary.Law.PartiallyActiveField
variable {c t : ℕ} (d : PartiallyActiveData c t)

def limitRate (r R γ φ : ℕ) : ℝ := (t : ℝ) / r * d.classDensity r R γ φ

def limitTarget (r C R γ : ℕ) (Y η : ℝ) (s : Fin (Q Y))
    (a : Fin (cellCount r C Y η)) : ℝ :=
  let az := physicalCell r C Y η a
  limitRate d r R γ (d.phaseIndex (-(r : ℤ) * coverIndex az.1 s.val - az.2))

theorem limitRate_bounds (r R γ φ : ℕ) :
    0 ≤ limitRate d r R γ φ ∧ limitRate d r R γ φ ≤ (t : ℝ) / r := by
  have h0 : 0 ≤ d.classDensity r R γ φ := LambertDigits.Resonance.ZeroBlocks.supportDensity_nonneg _
  have h1 : d.classDensity r R γ φ ≤ 1 := LambertDigits.Resonance.ZeroBlocks.supportDensity_le_one _
  constructor
  · exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) h0
  · simpa [limitRate] using mul_le_mul_of_nonneg_left h1
      (div_nonneg (Nat.cast_nonneg t) (Nat.cast_nonneg r))

theorem limitTarget_bounds (r C R γ : ℕ) (Y η : ℝ) (s) (a) :
    0 ≤ limitTarget d r C R γ Y η s a ∧
      limitTarget d r C R γ Y η s a ≤ (t : ℝ) / r := limitRate_bounds d _ _ _ _

theorem target_tendsto (r C R γ : ℕ) (Y η : ℝ) (s) (a) :
    Tendsto (fun P : ℕ => target d r C R γ P (2*P) Y η s a) atTop
      (𝓝 (limitTarget d r C R γ Y η s a)) :=
  (d.cappedClassDensity_tendsto _ _ _ _).const_mul _

theorem target_error (r C R γ P k₀ : ℕ) (Y η : ℝ)
    (hS : ∀ p ∈ d.factors.S₀, p ≤ P) (s) (a) :
    |target d r C R γ P k₀ Y η s a - limitTarget d r C R γ Y η s a| ≤
      ((t : ℝ) / r) * LambertDigits.Binary.badTypeError P k₀ := by
  change |((t : ℝ) / r) * _ - ((t : ℝ) / r) * _| ≤ _
  rw [← mul_sub, abs_mul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  rw [abs_sub_comm]
  exact d.classDensity_capped_error _ _ _ _ P k₀ hS

theorem f_target_target_tendsto (r C R γ : ℕ) (Y η : ℝ)
    (F : ReadField (Fin (Q Y)) (cellCount r C Y η) (k C Y)) :
    Tendsto (fun P : ℕ => F.fTarget (target d r C R γ P (2*P) Y η)) atTop
      (𝓝 (F.fTarget (limitTarget d r C R γ Y η))) := by
  unfold ReadField.fTarget
  exact tendsto_finsetSum univ (fun s _ =>
    (tendsto_finsetSum univ (fun a _ =>
      (target_tendsto d r C R γ Y η s a).mul_const _)).const_mul _)

theorem q_target_target_tendsto (r C R γ : ℕ) (Y η : ℝ)
    (F : ReadField (Fin (Q Y)) (cellCount r C Y η) (k C Y)) :
    Tendsto (fun P : ℕ => F.qTarget (target d r C R γ P (2*P) Y η)) atTop
      (𝓝 (F.qTarget (limitTarget d r C R γ Y η))) := by
  unfold ReadField.qTarget
  exact tendsto_finsetSum univ (fun s _ =>
    (tendsto_finsetSum univ (fun a _ =>
      (target_tendsto d r C R γ Y η s a).pow 2)).const_mul _)

theorem limit_q_target_error {r : ℕ} (hr : 0 < r) (C R γ : ℕ) (Y η : ℝ)
    (hmargin : LambertDigits.Additive.Model.TameParameters.x0 C Y ≤ ell Y)
    (F : ReadField (Fin (Q Y)) (cellCount r C Y η) (k C Y))
    (hπ : ∀ s, F.π s = initialWeight Y s) :
    |F.qTarget (limitTarget d r C R γ Y η) -
      (LambertDigits.Additive.Model.TameParameters.J C Y η : ℝ) * (2*d.collisionConstant r R γ)| ≤
      (M Y η : ℝ) * ((2 * (t : ℝ)) * ∑ φ ∈ range t, (limitRate d r R γ φ)^2) := by
  have hleft := ((q_target_target_tendsto d r C R γ Y η F).sub
    ((d.classSquareMass_tendsto r R γ).const_mul
      (LambertDigits.Additive.Model.TameParameters.J C Y η : ℝ))).abs
  have hright := (tendsto_finsetSum (range t) (fun φ _ =>
    ((d.cappedClassDensity_tendsto r R γ φ).const_mul ((t:ℝ)/r)).pow 2)).const_mul
      (2*(t:ℝ)) |>.const_mul (M Y η : ℝ)
  exact le_of_tendsto_of_tendsto hleft hright
    (Eventually.of_forall (fun P => q_target_error d hr C R γ P (2*P) Y η hmargin F hπ))
end PartiallyActiveClassField

namespace MomentContinuity
variable {S : Type} [Fintype S] {J k I degree mStar : ℕ}
    (F : ReadField S J k)

theorem f_target_error (lam mu : S → Fin J → ℝ) (δ : ℝ) (hδ : 0 ≤ δ)
    (hd : ∀ s a, |lam s a-mu s a| ≤ δ) (hJ : 0<J)
    {m : S → Fin k → ℕ} (hG : Geometry F I degree mStar m) :
    |F.fTarget lam-F.fTarget mu| ≤ δ*I := by
  have hh (s) (a) : 0 ≤ F.expectation s (fun x => ReadField.hits x a) :=
    sum_nonneg (fun x _ => mul_nonneg (F.P_nonneg s x) (Nat.cast_nonneg _))
  have hsum : (∑ s, F.π s * ∑ a, F.expectation s (fun x => ReadField.hits x a)) ≤ I := by
    have h := ReadField.b_le_incidences hG
    exact (div_le_div_iff_of_pos_right (by exact_mod_cast hJ : (0:ℝ)<J)).mp h
  have he : F.fTarget lam-F.fTarget mu =
      ∑ s, F.π s * ∑ a, (lam s a-mu s a) * F.expectation s (fun x => ReadField.hits x a) := by
    simp [ReadField.fTarget, sub_mul, mul_sub, sum_sub_distrib]
  rw [he]
  calc
    _ ≤ ∑ s, |F.π s * ∑ a, (lam s a-mu s a)*F.expectation s (fun x=>ReadField.hits x a)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ s, F.π s * (δ * ∑ a, F.expectation s (fun x=>ReadField.hits x a)) := by
      apply sum_le_sum
      intro s _
      rw [abs_mul, abs_of_nonneg (F.π_nonneg s)]
      apply mul_le_mul_of_nonneg_left _ (F.π_nonneg s)
      calc
        _ ≤ ∑ a, |(lam s a-mu s a)*F.expectation s (fun x=>ReadField.hits x a)| := abs_sum_le_sum_abs _ _
        _ ≤ _ := by
          rw [mul_sum]
          apply sum_le_sum
          intro a _
          rw [abs_mul, abs_of_nonneg (hh s a)]
          exact mul_le_mul_of_nonneg_right (hd s a) (hh s a)
    _ = δ * (∑ s, F.π s * ∑ a, F.expectation s (fun x=>ReadField.hits x a)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro s _
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum hδ
end MomentContinuity

namespace PartiallyActiveUField
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Additive.Model.TameModel LambertDigits.NumberFields.Binary.Law.PartiallyActiveField
variable {c t : ℕ} (d : PartiallyActiveData c t)
def limitTarget (r C R : ℕ) (Y η : ℝ) (s : Fin (Q Y))
    (a : Fin (cellCount r C Y η * ((c^r)^R))) : ℝ :=
  ListData.jointTarget (fun s (γ : Fin ((c^r)^R)) b =>
    PartiallyActiveClassField.limitTarget d r C R γ.val Y η s b) s a
end PartiallyActiveUField
end LambertDigits.NumberFields.Binary.Law
