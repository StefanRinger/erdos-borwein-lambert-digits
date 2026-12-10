import LambertDigits.Pisot.Transfer.MultiplicativeTruncationRate

/-!
# Actual M3 for the full and common-cut bilateral arrays

Every observable is a function of the original arithmetic source index.
The two arrays use one real vector difference and its true outer matrix
iterates.  The separate M1 identity identifies the full point with the
original toral orbit.
-/

noncomputable section
open Finset Filter MeasureTheory
open scoped Classical BigOperators Topology

namespace LambertDigits.Pisot.Transfer

def multiplicativeTruncatedReal {q : ℕ}
    (E : (Fin q → ℝ) ≃ₗ[ℝ] (Fin q → ℝ)) (v w : Fin q → ℝ)
    (β : ℝ) (u : ℕ → ℤ) (η c : ℝ) (Y n d k : ℕ) : Fin q → ℝ :=
  (E ^ k) (bilateralTruncatedPoint β u v (fun j => (E ^ j) w)
    (LambertDigits.Arithmetic.Model.coverIndex d n) (multiplicativeEll Y + multiplicativeH η c Y)
    (multiplicativeH η c Y))

def multiplicativeTruncationDelta {q : ℕ}
    (E : (Fin q → ℝ) ≃ₗ[ℝ] (Fin q → ℝ)) (v w : Fin q → ℝ)
    (β : ℝ) (u : ℕ → ℤ) (η c : ℝ) (Y n d k : ℕ) : Fin q → ℝ :=
  (E ^ k) (bilateralTruncationError β u v (fun j => (E ^ j) w)
    (LambertDigits.Arithmetic.Model.coverIndex d n) (multiplicativeEll Y + multiplicativeH η c Y)
    (multiplicativeH η c Y))

theorem eventually_multiplicativeTruncationDelta_moment_le {q : ℕ}
    (E : (Fin q → ℝ) ≃ₗ[ℝ] (Fin q → ℝ)) {v : Fin q → ℝ} (w : Fin q → ℝ)
    {β η C B ρ c : ℝ} (hβ : 1 < β) (hη : 0 < η) (hη1 : η ≤ 1)
    (hC : 0 ≤ C) (hB : 0 ≤ B) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hc : 0 < c)
    (hv : E v = β • v) (u : ℕ → ℤ)
    (hs : HasSum (fun n : ℕ => (u (n + 1) : ℝ) / β ^ (n + 1)) (LambertDigits.Pisot.Geometry.betaSeries β u))
    (hprefix : ∀ X : ℕ, 0 < X → (∑ n ∈ Ioc 0 X, |(u n : ℝ)| ^ η) ≤ C * X * (1 + Real.log X))
    (hdecay : ∀ j, ‖(E ^ j) w‖ ≤ B * ρ ^ j) :
    ∀ᶠ Y : ℕ in atTop, ∀ d ∈ LambertDigits.Foundations.Entropy.dilations (multiplicativeD Y),
      ∀ k : ℕ, k < multiplicativeEll Y →
      (∑ n ∈ (multiplicativeArithmeticSourceSample Y).s,
        (multiplicativeArithmeticSourceSample Y).w n *
          (∑ i : Fin q, |multiplicativeTruncationDelta E v w β u η c Y n d k i|) ^ η) ≤
        multiplicativeTruncationErrorBound v β η C B ρ c Y := by
  filter_upwards [eventually_multiplicativeArithmeticSourceSample,
    eventually_four_multiplicative_modulus_le,
    eventually_multiplicative_commonCut_source_bounds hη hc,
    multiplicative_n_tendsto.eventually_ge_atTop 1] with Y hS hQ hsize hN1
  intro d hd k hk
  let S := multiplicativeArithmeticSourceSample Y
  let A := multiplicativeSourceMoment C Y
  have hN : 0 < multiplicativeN Y := by
    have hh : 1 ≤ multiplicativeN Y := by exact_mod_cast hN1
    omega
  have hA : 0 ≤ A := by
    have hh := Real.log_nonneg (show (1 : ℝ) ≤ 4 * multiplicativeN Y by linarith)
    dsimp [A, multiplicativeSourceMoment]
    positivity
  have hm : ∀ n ∈ S.s, LambertDigits.Arithmetic.Model.coverIndex d n ≤ multiplicativeN Y := by
    intro n hn
    exact (hsize.2 d hd n (hS.1 ▸ hn)).2
  have hplus (j : ℕ) (hj : j < multiplicativeN Y) :
      (∑ n ∈ S.s, S.w n * |(u (LambertDigits.Arithmetic.Model.coverIndex d n + j + 1) : ℝ)| ^ η) ≤ A := by
    have hjR : ((j + 1 : ℕ) : ℝ) ≤ multiplicativeN Y := by exact_mod_cast hj
    have hh := multiplicative_source_fractional_shift_moment_le hη hC hprefix hN
      (LambertDigits.Foundations.Entropy.dilatation_pos hd) (LambertDigits.Foundations.Entropy.dilatation_le hd) hQ
      (j := ((j + 1 : ℕ) : ℤ)) (by
        rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (j + 1))]
        exact hjR)
    change _ ≤ A at hh
    rw [show S.s = LambertDigits.Arithmetic.Model.sample (multiplicativeN Y) from hS.1,
      show S.w = LambertDigits.Arithmetic.Model.pointMass (multiplicativeN Y)
        (LambertDigits.Foundations.Entropy.frameworkModulus (multiplicativeD Y)) from hS.2]
    convert hh using 1
    apply sum_congr rfl
    intro n _
    congr 3
    have heq : (LambertDigits.Arithmetic.Model.coverIndex d n : ℤ) + ((j + 1 : ℕ) : ℤ) =
        ((LambertDigits.Arithmetic.Model.coverIndex d n + j + 1 : ℕ) : ℤ) := by omega
    rw [heq, zeroExtendedCoefficient_nat _ (by omega)]
  have hminus (j : ℕ) (hj : j < multiplicativeN Y) :
      (∑ n ∈ S.s, S.w n *
        |zeroExtendedCoefficient (fun m => (u m : ℝ)) ((LambertDigits.Arithmetic.Model.coverIndex d n : ℤ) - j)| ^ η) ≤ A := by
    have hjR : (j : ℝ) ≤ multiplicativeN Y := by exact_mod_cast hj.le
    have hh := multiplicative_source_fractional_shift_moment_le hη hC hprefix hN
      (LambertDigits.Foundations.Entropy.dilatation_pos hd) (LambertDigits.Foundations.Entropy.dilatation_le hd) hQ (j := -(j : ℤ))
      (by simpa using hjR)
    simpa only [S, hS.1, hS.2, sub_eq_add_neg] using hh
  have hnorm := equiv_commonTruncation_fractional_moment_le S E hβ hη hη1 hC hA hB hρ0 hρ1 hv w
    u hs (fractional_prefix_pointwise_le_square hC hprefix) (LambertDigits.Arithmetic.Model.coverIndex d)
    hm hplus hminus hdecay hk.le hsize.1 (multiplicativeH η c Y)
  calc
    _ ≤ (q : ℝ) ^ η * ∑ n ∈ S.s, S.w n *
        ‖multiplicativeTruncationDelta E v w β u η c Y n d k‖ ^ η := by
      rw [mul_sum]
      apply sum_le_sum
      intro n hn
      calc
        _ ≤ S.w n * ((q : ℝ) * ‖multiplicativeTruncationDelta E v w β u η c Y n d k‖) ^ η :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (sum_nonneg (fun i _ => abs_nonneg _))
              (coordinateL1_le_dim_norm _) hη.le) (S.w_nonneg n hn)
        _ = _ := by rw [Real.mul_rpow (Nat.cast_nonneg _) (norm_nonneg _)]; ring
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_left hnorm (Real.rpow_nonneg (Nat.cast_nonneg q) η)
      simpa only [multiplicativeTruncationErrorBound, multiplicativeTruncationDelta,
        show (2 : ℝ) ^ (2 : ℕ) = 4 by norm_num] using hh

abbrev MultiplicativeCubeIndex (Y : ℕ) :=
  ↥(LambertDigits.Foundations.Entropy.dilations (multiplicativeD Y)) × Fin (multiplicativeEll Y)

def multiplicativeTruncatedCubeArray {q : ℕ}
    (E : (Fin q → ℝ) ≃ₗ[ℝ] (Fin q → ℝ)) (v w : Fin q → ℝ)
    (β : ℝ) (u : ℕ → ℤ) (η c : ℝ) (J : ℕ) (hJ : 0 < J) (Y : ℕ)
    (θ : LambertDigits.Pisot.Geometry.CubeTheta q J) (n : ℕ) (dk : MultiplicativeCubeIndex Y) : Fin q → Fin J :=
  LambertDigits.Pisot.Geometry.cubeLabel J hJ θ.val (LambertDigits.Pisot.Geometry.torusQuotient
    (multiplicativeTruncatedReal E v w β u η c Y n dk.1.val dk.2.val))

def multiplicativeTrueCubeArray {q : ℕ}
    (E : (Fin q → ℝ) ≃ₗ[ℝ] (Fin q → ℝ)) (v w : Fin q → ℝ)
    (β : ℝ) (u : ℕ → ℤ) (J : ℕ) (hJ : 0 < J) (Y : ℕ)
    (θ : LambertDigits.Pisot.Geometry.CubeTheta q J) (n : ℕ) (dk : MultiplicativeCubeIndex Y) : Fin q → Fin J :=
  LambertDigits.Pisot.Geometry.cubeLabel J hJ θ.val (LambertDigits.Pisot.Geometry.torusQuotient
    ((E ^ dk.2.val) (bilateralFullPoint β u v (fun j => (E ^ j) w)
      (LambertDigits.Arithmetic.Model.coverIndex dk.1.val n))))

theorem multiplicativeTrueCubeArray_eq {q : ℕ}
    (E : (Fin q → ℝ) ≃ₗ[ℝ] (Fin q → ℝ)) (v w : Fin q → ℝ)
    (β : ℝ) (u : ℕ → ℤ) (η c : ℝ) (J : ℕ) (hJ : 0 < J) (Y : ℕ)
    (θ : LambertDigits.Pisot.Geometry.CubeTheta q J) (n : ℕ) (dk : MultiplicativeCubeIndex Y) :
    multiplicativeTrueCubeArray E v w β u J hJ Y θ n dk =
      LambertDigits.Pisot.Geometry.cubeLabel J hJ θ.val (LambertDigits.Pisot.Geometry.torusQuotient
        (multiplicativeTruncatedReal E v w β u η c Y n dk.1.val dk.2.val +
          multiplicativeTruncationDelta E v w β u η c Y n dk.1.val dk.2.val)) := by
  apply congrArg (LambertDigits.Pisot.Geometry.cubeLabel J hJ θ.val)
  apply congrArg LambertDigits.Pisot.Geometry.torusQuotient
  dsimp only [multiplicativeTruncatedReal, multiplicativeTruncationDelta]
  rw [← map_add]
  unfold bilateralTruncationError
  congr 1
  abel

def multiplicativeRecoveryRate {q : ℕ} (v : Fin q → ℝ)
    (β η C B ρ c : ℝ) (J : ℕ) (Y : ℕ) : ℝ :=
  perturbationEntropyCost (J ^ q)
    ((J : ℝ) ^ η * multiplicativeTruncationErrorBound v β η C B ρ c Y)

theorem multiplicativeRecoveryRate_tendsto_zero {q : ℕ} (v : Fin q → ℝ)
    {β η C B ρ c : ℝ} (hβ : 1 < β) (hη : 0 < η)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hc : 0 < c)
    (hcβ : c ≤ Real.log β) (hcρ : c ≤ -Real.log ρ) (J : ℕ) :
    Tendsto (multiplicativeRecoveryRate v β η C B ρ c J) atTop (𝓝 0) := by
  exact (perturbationEntropyCost_tendsto_zero _).comp
    (by simpa only [mul_zero] using
      (multiplicativeTruncationErrorBound_tendsto_zero (C := C) (B := B) v
        hβ hη hρ0 hρ1 hc hcβ hcρ).const_mul ((J : ℝ) ^ η))

/-- Both recovery directions for the genuine common-cut and full bilateral
arrays, averaged over the actual translated cube partition. -/
theorem eventually_multiplicativeCube_M3 {q : ℕ}
    (E : (Fin q → ℝ) ≃ₗ[ℝ] (Fin q → ℝ)) {v : Fin q → ℝ} (w : Fin q → ℝ)
    {β η C B ρ c : ℝ} (hβ : 1 < β) (hη : 0 < η) (hη1 : η ≤ 1)
    (hC : 0 ≤ C) (hB : 0 ≤ B) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hc : 0 < c)
    (hcβ : c ≤ Real.log β) (hcρ : c ≤ -Real.log ρ)
    (hv : E v = β • v) (u : ℕ → ℤ)
    (hs : HasSum (fun n : ℕ => (u (n + 1) : ℝ) / β ^ (n + 1)) (LambertDigits.Pisot.Geometry.betaSeries β u))
    (hprefix : ∀ X : ℕ, 0 < X → (∑ n ∈ Ioc 0 X, |(u n : ℝ)| ^ η) ≤ C * X * (1 + Real.log X))
    (hdecay : ∀ j, ‖(E ^ j) w‖ ≤ B * ρ ^ j)
    (J : ℕ) (hJ : 0 < J) :
    ∀ᶠ Y : ℕ in atTop,
      (∫ θ, LambertDigits.Foundations.Entropy.conditionalEntropyBit
        (LambertDigits.Foundations.Entropy.samplesMass (multiplicativeArithmeticSourceSample Y))
        (multiplicativeTruncatedCubeArray E v w β u η c J hJ Y θ)
        (multiplicativeTrueCubeArray E v w β u J hJ Y θ)
        ∂LambertDigits.Pisot.Geometry.cubeThetaMeasure q J) ≤
        ((LambertDigits.Foundations.Entropy.dilations (multiplicativeD Y)).card : ℝ) * (multiplicativeEll Y : ℝ) *
          multiplicativeRecoveryRate v β η C B ρ c J Y ∧
      (∫ θ, LambertDigits.Foundations.Entropy.conditionalEntropyBit
        (LambertDigits.Foundations.Entropy.samplesMass (multiplicativeArithmeticSourceSample Y))
        (multiplicativeTrueCubeArray E v w β u J hJ Y θ)
        (multiplicativeTruncatedCubeArray E v w β u η c J hJ Y θ)
        ∂LambertDigits.Pisot.Geometry.cubeThetaMeasure q J) ≤
        ((LambertDigits.Foundations.Entropy.dilations (multiplicativeD Y)).card : ℝ) * (multiplicativeEll Y : ℝ) *
          multiplicativeRecoveryRate v β η C B ρ c J Y := by
  have hsmall := (multiplicativeTruncationErrorBound_tendsto_zero (C := C) (B := B) v
    hβ hη hρ0 hρ1 hc hcβ hcρ).const_mul ((J : ℝ) ^ η)
  simp only [mul_zero] at hsmall
  filter_upwards [eventually_multiplicativeTruncationDelta_moment_le E w hβ hη hη1
    hC hB hρ0 hρ1 hc hv u hs hprefix hdecay,
    hsmall.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with Y hmoment hε
  let x := fun n : ℕ => fun dk : MultiplicativeCubeIndex Y =>
    multiplicativeTruncatedReal E v w β u η c Y n dk.1.val dk.2.val
  let δ := fun n : ℕ => fun dk : MultiplicativeCubeIndex Y =>
    multiplicativeTruncationDelta E v w β u η c Y n dk.1.val dk.2.val
  have hh := cube_array_M3 J hJ (multiplicativeArithmeticSourceSample Y) x δ
    hη.le hη1 (fun dk => hmoment dk.1.val dk.1.property dk.2.val dk.2.isLt) hε.le
  have heq (θ : LambertDigits.Pisot.Geometry.CubeTheta q J) :
      (fun n dk => LambertDigits.Pisot.Geometry.cubeLabel J hJ θ.val (LambertDigits.Pisot.Geometry.torusQuotient (x n dk + δ n dk))) =
        multiplicativeTrueCubeArray E v w β u J hJ Y θ := by
    funext n dk
    exact (multiplicativeTrueCubeArray_eq E v w β u η c J hJ Y θ n dk).symm
  dsimp only at hh
  simp only [heq, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, Nat.cast_mul] at hh
  exact hh

end LambertDigits.Pisot.Transfer

#print axioms LambertDigits.Pisot.Transfer.eventually_multiplicativeTruncationDelta_moment_le
#print axioms LambertDigits.Pisot.Transfer.eventually_multiplicativeCube_M3
