import LambertDigits.Partial.WeightedKernel
import LambertDigits.Partial.RationalKernelHalving

/-! # The periodic model kernel on the original rational grid

The original rational slope is retained in every summation. This copies only the general
summability, residue splitting and absolute-tail arguments from
LambertDigits.Collision, with the original slope `r/t` retained throughout.
-/

noncomputable section
open Finset Filter Real LambertDigits.Arithmetic.Model LambertDigits.Collision
open scoped BigOperators Topology Classical

namespace LambertDigits.Partial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

/-- Paper: prop:res-collision-upper (Proposition 3.4), absolute
summability before the residue splitting on the original rational grid. -/
theorem rationalPeriodicKernelSummable {r t : ℕ} (hr : 0 < r) (ht : 0 < t)
    {L M : ℝ} (hL : 1 ≤ L) (A : ℤ → ℂ) (hA : ∀ b, ‖A b‖ ≤ M) (J : ℤ) :
    Summable (fun b : ℤ => A b * kernel L ((J : ℝ) - (r : ℝ) * b / t)) := by
  obtain ⟨C, hC, hbound⟩ := rationalKernelNormSumBound
  have hs : Summable (fun b : ℤ => ‖kernel L ((J : ℝ) - (r : ℝ) * b / t)‖) :=
    summable_of_sum_le (fun b => norm_nonneg _)
      (fun S => hbound r t hr ht L hL S J)
  apply (hs.mul_left M).of_norm_bounded
  intro b
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hA b) (norm_nonneg _)

/-- Paper: prop:res-collision-upper (Proposition 3.4), exact Poisson
summation at every integer Poisson centre. The factor is literally t/r. -/
theorem rationalPeriodicKernelTsum {r t q : ℕ}
    (hr : 0 < r) (ht : 0 < t) (hq : 0 < q) {L M : ℝ}
    (hL : 1 ≤ L) (hgrid : 2 * ((r : ℝ) * q / t) ≤ L)
    (A : ℤ → ℂ) (hper : Function.Periodic A (q : ℤ))
    (hA : ∀ b, ‖A b‖ ≤ M) (J : ℤ) :
    (∑' b : ℤ, A b * kernel L ((J : ℝ) - (r : ℝ) * b / t)) =
      ((t : ℂ) / r) * periodicWeightMean q A := by
  letI : NeZero q := ⟨hq.ne'⟩
  let f : ℤ → ℂ := fun b => A b * kernel L ((J : ℝ) - (r : ℝ) * b / t)
  have hf : Summable f := rationalPeriodicKernelSummable hr ht hL A hA J
  let e : Fin q × ℤ ≃ ℤ :=
    (Equiv.prodComm (Fin q) ℤ).trans (Int.divModEquiv q).symm
  have he (p : Fin q × ℤ) : e p = p.2 * q + (p.1 : ℕ) := rfl
  have hp (p : Fin q × ℤ) : A (e p) = A (p.1 : ℕ) := by
    rw [he, add_comm]
    exact hper.int_mul p.2 _
  have hfe : Summable (fun p : Fin q × ℤ => f (e p)) := e.summable_iff.mpr hf
  calc
    _ = ∑' p : Fin q × ℤ, f (e p) := (e.tsum_eq f).symm
    _ = ∑' b : Fin q, ∑' n : ℤ, f (e (b, n)) := hfe.tsum_prod
    _ = ∑ b : Fin q, A (b : ℕ) * ((t : ℂ) / ((r : ℂ) * q)) := by
      rw [tsum_fintype]
      apply sum_congr rfl
      intro b hb
      have hfn (n : ℤ) : f (e (b, n)) =
          A (b : ℕ) * kernel L
            ((J : ℝ) - (r : ℝ) * ((b : ℕ) + (q : ℝ) * n) / t) := by
        dsimp only [f]
        rw [hp, he]
        push_cast
        congr 2
        ring
      simp_rw [hfn]
      rw [tsum_mul_left]
      simpa only [Int.cast_natCast] using congrArg (fun z : ℂ => A (b : ℕ) * z)
        (rationalKernelResidueSum hr ht hq hgrid J (b : ℕ))
    _ = _ := by
      rw [← sum_mul, periodicWeightMean]
      have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
      have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
      field_simp

/-- Absolute two-sided rational-grid tail, parametrized by natural gaps. -/
def rationalKernelTailTerm (r t : ℕ) (L J : ℝ) (H n : ℕ) : ℝ :=
  ‖kernel L (J - (r : ℝ) * (H + n + 1 : ℕ) / t)‖ +
    ‖kernel L (J + (r : ℝ) * (H + n + 1 : ℕ) / t)‖

/-- Paper: prop:res-collision-upper (Proposition 3.4), the absolute
large-gap kernel tail. Its constant depends only on the fixed slope. -/
theorem rationalKernelTailBound {r t : ℕ} (hr : 0 < r) (ht : 0 < t) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 0 < L → ∀ H : ℕ, 1 ≤ H → ∀ J : ℝ,
      |J| ≤ ((r : ℝ) / t) * H / 2 →
      Summable (rationalKernelTailTerm r t L J H) ∧
        (∑' n : ℕ, rationalKernelTailTerm r t L J H n) ≤ C * L / (H : ℝ) := by
  obtain ⟨C, hC, hdecay⟩ := kernel_polynomial_decay 2
  let α : ℝ := (r : ℝ) / t
  have hα : 0 < α := by dsimp [α]; positivity
  refine ⟨8 * C / α ^ 2, by positivity, ?_⟩
  intro L hL H hH J hJ
  have hHpos : (0 : ℝ) < H := by exact_mod_cast hH
  have hwidth : 0 < 2 * L / α := by positivity
  have hprofile (b : ℝ) :
      inverseSquareProfile (2 * L) (α * b) =
        inverseSquareProfile (2 * L / α) b := by
    unfold inverseSquareProfile
    congr 2
    field_simp
  have hpoint (n : ℕ) : rationalKernelTailTerm r t L J H n ≤
      (2 * C / L) * inverseSquareProfile (2 * L / α) (H + n + 1 : ℕ) := by
    let b : ℝ := (H + n + 1 : ℕ)
    have hb : (H : ℝ) ≤ b := by
      dsimp [b]
      exact_mod_cast (show H ≤ H + n + 1 by omega)
    have hk (T : ℝ) (hT : |T| ≤ α * H / 2) :
        ‖kernel L (T - α * b)‖ ≤ (C / L) * inverseSquareProfile (2 * L / α) b := by
      calc
        _ ≤ (C / L) * gridProfile L (T - α * b) := by
          simpa only [gridProfile, inverseSquareProfile, div_eq_mul_inv, one_mul] using
            hdecay L hL (T - α * b)
        _ ≤ (C / L) * inverseSquareProfile (2 * L) (α * b) :=
          mul_le_mul_of_nonneg_left
            (gridProfile_large_gap_le hL (by positivity) hT
              (mul_le_mul_of_nonneg_left hb hα.le)) (by positivity)
        _ = _ := by rw [hprofile]
    have hm := hk J hJ
    have hp := hk (-J) (by simpa only [abs_neg] using hJ)
    have he : kernel L (J + α * b) = kernel L (-J - α * b) := by
      rw [show J + α * b = -(-J - α * b) by ring, kernel_even]
    unfold rationalKernelTailTerm
    change ‖kernel L (J - (r : ℝ) * b / t)‖ +
      ‖kernel L (J + (r : ℝ) * b / t)‖ ≤ _
    have ha : (r : ℝ) * b / t = α * b := by dsimp [α]; ring
    rw [ha, he]
    calc
      _ ≤ (C / L) * inverseSquareProfile (2 * L / α) b +
          (C / L) * inverseSquareProfile (2 * L / α) b := add_le_add hm hp
      _ = _ := by ring
  have hdom : Summable (fun n : ℕ =>
      (2 * C / L) * inverseSquareProfile (2 * L / α) (H + n + 1 : ℕ)) :=
    (inverseSquareProfile_tail_summable hwidth H).mul_left _
  have hs : Summable (rationalKernelTailTerm r t L J H) :=
    Summable.of_nonneg_of_le (fun n => by unfold rationalKernelTailTerm; positivity)
      hpoint hdom
  refine ⟨hs, ?_⟩
  calc
    _ ≤ ∑' n : ℕ, (2 * C / L) * inverseSquareProfile (2 * L / α) (H + n + 1 : ℕ) :=
      hs.tsum_le_tsum hpoint hdom
    _ = (2 * C / L) * ∑' n : ℕ, inverseSquareProfile (2 * L / α) (H + n + 1 : ℕ) :=
      tsum_mul_left
    _ ≤ (2 * C / L) * ((2 * L / α) ^ 2 / ((H : ℝ) + 2 * L / α)) :=
      mul_le_mul_of_nonneg_left (inverseSquareProfile_tsum_tail_le hwidth H) (by positivity)
    _ = (8 * C / α ^ 2) * L / ((H : ℝ) + 2 * L / α) := by field_simp <;> ring
    _ ≤ (8 * C / α ^ 2) * L / (H : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hHpos (by linarith)

/-- Paper: prop:res-collision-upper (Proposition 3.4), finite signed
kernel versus its exact periodic mean, with every original source gap. -/
theorem rationalSymmetricKernelCentralBound {r t : ℕ} (hr : 0 < r) (ht : 0 < t) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, 0 < q → ∀ L : ℝ, 1 ≤ L →
      2 * ((r : ℝ) * q / t) ≤ L → ∀ K : ℕ, 1 ≤ K →
      ∀ A : ℤ → ℂ, Function.Periodic A (q : ℤ) → (∀ b, ‖A b‖ ≤ 1) →
      ∀ J : ℤ, |(J : ℝ)| ≤ ((r : ℝ) / t) * K / 2 →
        ‖rationalSymmetricKernelSum r t A L K J -
          ((t : ℂ) / r) * periodicWeightMean q A‖ ≤ C * L / (K : ℝ) := by
  obtain ⟨C, hC, htail⟩ := rationalKernelTailBound hr ht
  refine ⟨C, hC, ?_⟩
  intro q hq L hL hgrid K hK A hper hA J hJ
  let f : ℤ → ℂ := fun b => A b * kernel L ((J : ℝ) - (r : ℝ) * b / t)
  let g : ℕ → ℂ := fun n => f ((K + n + 1 : ℕ) : ℤ) + f (-((K + n + 1 : ℕ) : ℤ))
  have hf : Summable f := rationalPeriodicKernelSummable hr ht hL A hA J
  have hpoisson : (∑' b : ℤ, f b) =
      ((t : ℂ) / r) * periodicWeightMean q A :=
    rationalPeriodicKernelTsum hr ht hq hL hgrid A hper hA J
  have hcenter : (f 0 + ∑ b ∈ Icc 1 K, (f (b : ℤ) + f (-(b : ℤ)))) =
      rationalSymmetricKernelSum r t A L K J := by
    simp only [f, rationalSymmetricKernelSum, Int.cast_zero, mul_zero, zero_div,
      sub_zero, Int.cast_natCast, Int.cast_neg, mul_neg, neg_div, sub_neg_eq_add]
  have hdecomp : rationalSymmetricKernelSum r t A L K J + ∑' n : ℕ, g n =
      ((t : ℂ) / r) * periodicWeightMean q A := by
    have h := tsum_int_symmetric hf K
    rw [hcenter] at h
    exact h.symm.trans hpoisson
  obtain ⟨habs, habound⟩ := htail L (by linarith) K hK (J : ℝ) hJ
  have hfbound (b : ℤ) : ‖f b‖ ≤ ‖kernel L ((J : ℝ) - (r : ℝ) * b / t)‖ := by
    change ‖A b * kernel L ((J : ℝ) - (r : ℝ) * b / t)‖ ≤ _
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (hA b) (norm_nonneg _)).trans_eq (one_mul _)
  have hgpoint (n : ℕ) : ‖g n‖ ≤ rationalKernelTailTerm r t L (J : ℝ) K n := by
    dsimp only [g]
    calc
      _ ≤ ‖f ((K + n + 1 : ℕ) : ℤ)‖ + ‖f (-((K + n + 1 : ℕ) : ℤ))‖ := norm_add_le _ _
      _ ≤ ‖kernel L ((J : ℝ) - (r : ℝ) * (K + n + 1 : ℕ) / t)‖ +
          ‖kernel L ((J : ℝ) - (r : ℝ) * (-((K + n + 1 : ℕ) : ℤ)) / t)‖ :=
        by
          simpa only [Int.cast_natCast, Int.cast_neg] using
            add_le_add (hfbound ((K + n + 1 : ℕ) : ℤ))
              (hfbound (-((K + n + 1 : ℕ) : ℤ)))
      _ = _ := by
        simp only [rationalKernelTailTerm, Int.cast_natCast,
          Int.cast_neg, mul_neg, neg_div, sub_neg_eq_add]
  have hgnorm : Summable (fun n : ℕ => ‖g n‖) :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) hgpoint habs
  have hgnormbound : ‖∑' n : ℕ, g n‖ ≤ C * L / (K : ℝ) := by
    calc
      _ ≤ ∑' n : ℕ, ‖g n‖ := norm_tsum_le_tsum_norm hgnorm
      _ ≤ ∑' n : ℕ, rationalKernelTailTerm r t L (J : ℝ) K n :=
        hgnorm.tsum_le_tsum hgpoint habs
      _ ≤ _ := habound
  have he : rationalSymmetricKernelSum r t A L K J -
      ((t : ℂ) / r) * periodicWeightMean q A = -(∑' n : ℕ, g n) := by
    rw [← hdecomp]
    abel
  rw [he, norm_neg]
  exact hgnormbound

/-- Paper: prop:res-collision-upper (Proposition 3.4), an absolute
finite signed-kernel bound independent of the source period and cutoff. -/
theorem rationalSymmetricKernelNormBound {r t : ℕ} (hr : 0 < r) (ht : 0 < t) :
    ∃ B : ℝ, 0 < B ∧ ∀ L : ℝ, 1 ≤ L → ∀ K : ℕ,
      ∀ A : ℤ → ℂ, (∀ b, ‖A b‖ ≤ 1) → ∀ J : ℤ,
        ‖rationalSymmetricKernelSum r t A L K J‖ ≤ B := by
  obtain ⟨C₀, hC₀, hnull⟩ := kernel_uniform_bound
  obtain ⟨C₁, hC₁, hsum⟩ := rationalKernelNormSumBound
  refine ⟨C₀ + 2 * (t : ℝ) * C₁, by positivity, ?_⟩
  intro L hL K A hA J
  have hLp : 0 < L := by linarith
  have hm (b : ℤ) (x : ℝ) : ‖A b * kernel L x‖ ≤ ‖kernel L x‖ := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (hA b) (norm_nonneg _)).trans_eq (one_mul _)
  have hzero : ‖A 0 * kernel L J‖ ≤ C₀ :=
    (hm 0 J).trans ((hnull L hLp J).trans (div_le_self hC₀.le hL))
  have hnat (J' : ℤ) :
      (∑ b ∈ Icc 1 K, ‖kernel L ((J' : ℝ) - (r : ℝ) * (b : ℝ) / t)‖) ≤
        (t : ℝ) * C₁ := by
    calc
      _ = ∑ z ∈ (Icc 1 K).image (fun b : ℕ => (b : ℤ)),
          ‖kernel L ((J' : ℝ) - (r : ℝ) * z / t)‖ := by
        rw [sum_image]
        · simp only [Int.cast_natCast]
        · intro a ha b hb hab
          change (a : ℤ) = (b : ℤ) at hab
          exact_mod_cast hab
      _ ≤ _ := hsum r t hr ht L hL _ J'
  have hminus := hnat J
  have hplus := hnat (-J)
  have he (b : ℕ) : kernel L (((-J : ℤ) : ℝ) - (r : ℝ) * (b : ℝ) / t) =
      kernel L ((J : ℝ) + (r : ℝ) * (b : ℝ) / t) := by
    rw [Int.cast_neg, show -(J : ℝ) - (r : ℝ) * (b : ℝ) / t =
      -((J : ℝ) + (r : ℝ) * (b : ℝ) / t) by ring, kernel_even]
  simp_rw [he] at hplus
  calc
    ‖rationalSymmetricKernelSum r t A L K J‖ ≤ ‖A 0 * kernel L J‖ +
        ‖∑ b ∈ Icc 1 K, (A b * kernel L ((J : ℝ) - (r : ℝ) * (b : ℝ) / t) +
          A (-(b : ℤ)) * kernel L ((J : ℝ) + (r : ℝ) * (b : ℝ) / t))‖ := norm_add_le _ _
    _ ≤ ‖A 0 * kernel L J‖ + ∑ b ∈ Icc 1 K,
        ‖A b * kernel L ((J : ℝ) - (r : ℝ) * (b : ℝ) / t) +
          A (-(b : ℤ)) * kernel L ((J : ℝ) + (r : ℝ) * (b : ℝ) / t)‖ :=
      add_le_add le_rfl (norm_sum_le _ _)
    _ ≤ C₀ + ∑ b ∈ Icc 1 K,
        (‖kernel L ((J : ℝ) - (r : ℝ) * (b : ℝ) / t)‖ +
          ‖kernel L ((J : ℝ) + (r : ℝ) * (b : ℝ) / t)‖) := by
      apply add_le_add hzero
      apply sum_le_sum
      intro b hb
      exact (norm_add_le _ _).trans (add_le_add (hm _ _) (hm _ _))
    _ = C₀ + ((∑ b ∈ Icc 1 K, ‖kernel L ((J : ℝ) - (r : ℝ) * (b : ℝ) / t)‖) +
        ∑ b ∈ Icc 1 K, ‖kernel L ((J : ℝ) + (r : ℝ) * (b : ℝ) / t)‖) := by
      rw [sum_add_distrib]
    _ ≤ _ := by linarith

end LambertDigits.Partial
