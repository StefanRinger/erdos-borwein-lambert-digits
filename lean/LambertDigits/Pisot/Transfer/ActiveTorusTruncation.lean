import LambertDigits.Pisot.Transfer.ActiveTruncationRate

/-!
# The additive common cut under the actual source law

The finite arithmetic sample is totalized only at the finitely irrelevant
small scales. Every eventual assertion uses exactly the original two-stage
source and the literal companion orbit.
-/

noncomputable section
open Finset Filter MeasureTheory
open scoped Classical BigOperators Topology

namespace LambertDigits.Pisot.Transfer

def activeArithmeticSourceSample (f : ℕ → ℤ) (Y : ℝ) : LambertDigits.Averages.Sample ℕ :=
  if h : 2 * (LambertDigits.Foundations.Entropy.frameworkModulus (activeD f Y) : ℝ) ≤ activeN f Y then
    arithmeticSourceSample (activeN f Y) (LambertDigits.Foundations.Entropy.frameworkModulus (activeD f Y))
      (LambertDigits.Foundations.Entropy.framework_modulus_pos _) h
  else LambertDigits.Averages.Sample.uniformOn {0} (by simp)

theorem eventually_activeArithmeticSourceSample {f : ℕ → ℤ}
    (hdiv : LambertDigits.Pisot.Geometry.ActivePrimeDivergence f) :
    ∀ᶠ Y : ℝ in atTop,
      (activeArithmeticSourceSample f Y).s = LambertDigits.Arithmetic.Model.sample (activeN f Y) ∧
      (activeArithmeticSourceSample f Y).w =
        LambertDigits.Arithmetic.Model.pointMass (activeN f Y) (LambertDigits.Foundations.Entropy.frameworkModulus (activeD f Y)) := by
  filter_upwards [eventually_four_active_modulus_le hdiv] with Y hQ
  have hQ2 : 2 * (LambertDigits.Foundations.Entropy.frameworkModulus (activeD f Y) : ℝ) ≤ activeN f Y := by
    have hQ0 : (0 : ℝ) ≤ LambertDigits.Foundations.Entropy.frameworkModulus (activeD f Y) := Nat.cast_nonneg _
    linarith
  simp only [activeArithmeticSourceSample, dif_pos hQ2, arithmeticSourceSample, and_self]

def activeTruncatedReal {β : ℝ} (hβ : LambertDigits.Pisot.Geometry.IsPisot β)
    (f : ℕ → ℤ) (c Y : ℝ) (n d k : ℕ) : Fin (LambertDigits.Pisot.Geometry.pisotDegree β) → ℝ :=
  (pisotRealEquiv hβ ^ k) (bilateralTruncatedPoint β
    (LambertDigits.Averages.stronglyAdditiveCompanion f)
    (LambertDigits.Pisot.Geometry.powerVector (LambertDigits.Pisot.Geometry.pisotDegree β) β) (LambertDigits.Pisot.Geometry.pisotStableSums hβ)
    (LambertDigits.Arithmetic.Model.coverIndex d n) (activeEll f Y + activeH f c Y) (activeH f c Y))

def activeTruncationDelta {β : ℝ} (hβ : LambertDigits.Pisot.Geometry.IsPisot β)
    (f : ℕ → ℤ) (c Y : ℝ) (n d k : ℕ) : Fin (LambertDigits.Pisot.Geometry.pisotDegree β) → ℝ :=
  (pisotRealEquiv hβ ^ k) (bilateralTruncationError β
    (LambertDigits.Averages.stronglyAdditiveCompanion f)
    (LambertDigits.Pisot.Geometry.powerVector (LambertDigits.Pisot.Geometry.pisotDegree β) β) (LambertDigits.Pisot.Geometry.pisotStableSums hβ)
    (LambertDigits.Arithmetic.Model.coverIndex d n) (activeEll f Y + activeH f c Y) (activeH f c Y))

/-- All dilations and all times in the block satisfy the same vanishing
L1-error estimate on the original arithmetic probability space. -/
theorem eventually_activeTruncationDelta_moment_le {β C B ρ c : ℝ}
    (hβ : LambertDigits.Pisot.Geometry.IsPisot β) {f : ℕ → ℤ}
    (hC : 0 ≤ C) (hbound : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C)
    (hdiv : LambertDigits.Pisot.Geometry.ActivePrimeDivergence f)
    (hB : 0 ≤ B) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hc : 0 < c)
    (hdecay : ∀ j, ‖LambertDigits.Pisot.Geometry.pisotStableSums hβ j‖ ≤ B * ρ ^ j) :
    ∀ᶠ Y : ℝ in atTop, ∀ d ∈ LambertDigits.Foundations.Entropy.dilations (activeD f Y),
      ∀ k : ℕ, k < activeEll f Y →
      (∑ n ∈ (activeArithmeticSourceSample f Y).s, (activeArithmeticSourceSample f Y).w n *
        ∑ i : Fin (LambertDigits.Pisot.Geometry.pisotDegree β), |activeTruncationDelta hβ f c Y n d k i|) ≤
          activeTruncationErrorBound f β C B ρ c Y := by
  filter_upwards [eventually_activeArithmeticSourceSample hdiv,
    eventually_active_source_shift_moment_le hC hbound hdiv,
    eventually_commonCut_source_bounds hc hdiv, eventually_ge_atTop (1 : ℝ)]
    with Y hS hmoment hsize hY
  intro d hd k hk
  let S := activeArithmeticSourceSample f Y
  let u := LambertDigits.Averages.stronglyAdditiveCompanion f
  let A := 16 * C * (activeD f Y : ℝ) * activeMass f Y
  have hA : 0 ≤ A := by
    have hmass : 0 ≤ activeMass f Y := le_trans (by norm_num) (active_mass_ge_two f Y)
    positivity
  have hN0 : 0 ≤ activeN f Y := (active_n_pos f (by linarith)).le
  have hs : HasSum (fun n : ℕ => (u (n + 1) : ℝ) / β ^ (n + 1)) (LambertDigits.Pisot.Geometry.betaSeries β u) :=
    LambertDigits.Pisot.Geometry.hasSum_betaSeries_of_linear_bound hβ.1 (stronglyAdditiveCompanion_linear_bound hC hbound)
  have hm : ∀ n ∈ S.s, LambertDigits.Arithmetic.Model.coverIndex d n ≤ ⌊activeN f Y⌋₊ := by
    intro n hn
    exact hsize.2 d hd n (hS.1 ▸ hn)
  have hplus (j : ℕ) (hj : j < ⌊activeN f Y⌋₊) :
      (∑ n ∈ S.s, S.w n * |(u (LambertDigits.Arithmetic.Model.coverIndex d n + j + 1) : ℝ)|) ≤ A := by
    have hjR : ((j + 1 : ℕ) : ℝ) ≤ activeN f Y :=
      (show ((j + 1 : ℕ) : ℝ) ≤ ⌊activeN f Y⌋₊ from by exact_mod_cast hj).trans
        (Nat.floor_le hN0)
    have h := hmoment d (LambertDigits.Foundations.Entropy.dilatation_pos hd) (LambertDigits.Foundations.Entropy.dilatation_le hd)
      ((j + 1 : ℕ) : ℤ) (by
        rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (j + 1))]
        exact hjR)
    change _ ≤ A at h
    rw [show S.s = LambertDigits.Arithmetic.Model.sample (activeN f Y) from hS.1,
      show S.w = LambertDigits.Arithmetic.Model.pointMass (activeN f Y)
        (LambertDigits.Foundations.Entropy.frameworkModulus (activeD f Y)) from hS.2]
    convert h using 1
    apply sum_congr rfl
    intro n _
    congr 2
    have heq : (LambertDigits.Arithmetic.Model.coverIndex d n : ℤ) + ((j + 1 : ℕ) : ℤ) =
        ((LambertDigits.Arithmetic.Model.coverIndex d n + j + 1 : ℕ) : ℤ) := by omega
    rw [heq, zeroExtendedCoefficient_nat _ (by omega)]
  have hminus (j : ℕ) (hj : j < ⌊activeN f Y⌋₊) :
      (∑ n ∈ S.s, S.w n *
        |zeroExtendedCoefficient (fun m => (u m : ℝ)) ((LambertDigits.Arithmetic.Model.coverIndex d n : ℤ) - j)|) ≤ A := by
    have hjR : (j : ℝ) ≤ activeN f Y :=
      (show (j : ℝ) ≤ ⌊activeN f Y⌋₊ from by exact_mod_cast hj.le).trans (Nat.floor_le hN0)
    have h := hmoment d (LambertDigits.Foundations.Entropy.dilatation_pos hd) (LambertDigits.Foundations.Entropy.dilatation_le hd)
      (-(j : ℤ)) (by simpa using hjR)
    simpa only [S, hS.1, hS.2, u, sub_eq_add_neg] using h
  have hnorm := pisot_commonTruncation_moment_le S hβ hC hA hB hρ0 hρ1 u hs
    (stronglyAdditiveCompanion_linear_bound hC hbound) (LambertDigits.Arithmetic.Model.coverIndex d) hm
    hplus hminus hdecay hk.le hsize.1 (activeH f c Y)
  calc
    _ ≤ (LambertDigits.Pisot.Geometry.pisotDegree β : ℝ) * ∑ n ∈ S.s, S.w n *
        ‖activeTruncationDelta hβ f c Y n d k‖ := by
      rw [mul_sum]
      apply sum_le_sum
      intro n hn
      calc
        _ ≤ S.w n * ((LambertDigits.Pisot.Geometry.pisotDegree β : ℝ) * ‖activeTruncationDelta hβ f c Y n d k‖) :=
          mul_le_mul_of_nonneg_left (coordinateL1_le_dim_norm _) (S.w_nonneg n hn)
        _ = _ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hnorm (Nat.cast_nonneg _)

abbrev ActiveCubeIndex (f : ℕ → ℤ) (Y : ℝ) :=
  ↥(LambertDigits.Foundations.Entropy.dilations (activeD f Y)) × Fin (activeEll f Y)

def activeTruncatedCubeArray {β : ℝ} (hβ : LambertDigits.Pisot.Geometry.IsPisot β)
    (f : ℕ → ℤ) (c : ℝ) (J : ℕ) (hJ : 0 < J) (Y : ℝ)
    (θ : LambertDigits.Pisot.Geometry.CubeTheta (LambertDigits.Pisot.Geometry.pisotDegree β) J) (n : ℕ)
    (dk : ActiveCubeIndex f Y) : Fin (LambertDigits.Pisot.Geometry.pisotDegree β) → Fin J :=
  LambertDigits.Pisot.Geometry.cubeLabel J hJ θ.val
    (LambertDigits.Pisot.Geometry.torusQuotient (activeTruncatedReal hβ f c Y n dk.1.val dk.2.val))

def activeTrueCubeArray {β : ℝ} (hβ : LambertDigits.Pisot.Geometry.IsPisot β)
    (f : ℕ → ℤ) (J : ℕ) (hJ : 0 < J) (Y : ℝ)
    (θ : LambertDigits.Pisot.Geometry.CubeTheta (LambertDigits.Pisot.Geometry.pisotDegree β) J) (n : ℕ)
    (dk : ActiveCubeIndex f Y) : Fin (LambertDigits.Pisot.Geometry.pisotDegree β) → Fin J :=
  LambertDigits.Pisot.Geometry.cubeLabel J hJ θ.val
    ((LambertDigits.Pisot.Geometry.integerTorusEndomorphism (LambertDigits.Pisot.Geometry.companionMatrix (minpoly ℤ β)))^[dk.2.val]
      (LambertDigits.Pisot.Geometry.torusPowerOrbit β (LambertDigits.Pisot.Geometry.betaSeries β (LambertDigits.Averages.stronglyAdditiveCompanion f))
        (LambertDigits.Pisot.Geometry.pisotDegree β) (LambertDigits.Arithmetic.Model.coverIndex dk.1.val n)))

theorem activeTrueCubeArray_eq {β C : ℝ} (hβ : LambertDigits.Pisot.Geometry.IsPisot β)
    (f : ℕ → ℤ) (hC : 0 ≤ C) (hbound : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C)
    (c : ℝ) (J : ℕ) (hJ : 0 < J) (Y : ℝ)
    (θ : LambertDigits.Pisot.Geometry.CubeTheta (LambertDigits.Pisot.Geometry.pisotDegree β) J) (n : ℕ)
    (dk : ActiveCubeIndex f Y) :
    activeTrueCubeArray hβ f J hJ Y θ n dk =
      LambertDigits.Pisot.Geometry.cubeLabel J hJ θ.val (LambertDigits.Pisot.Geometry.torusQuotient
        (activeTruncatedReal hβ f c Y n dk.1.val dk.2.val +
          activeTruncationDelta hβ f c Y n dk.1.val dk.2.val)) := by
  apply congrArg (LambertDigits.Pisot.Geometry.cubeLabel J hJ θ.val)
  exact pisot_commonTruncation_M1 hβ (LambertDigits.Averages.stronglyAdditiveCompanion f)
    (LambertDigits.Pisot.Geometry.hasSum_betaSeries_of_linear_bound hβ.1 (stronglyAdditiveCompanion_linear_bound hC hbound))
    _ _ _ _

def activeRecoveryRate (f : ℕ → ℤ) (β C B ρ c : ℝ) (J : ℕ) (Y : ℝ) : ℝ :=
  perturbationEntropyCost (J ^ LambertDigits.Pisot.Geometry.pisotDegree β)
    ((J : ℝ) * activeTruncationErrorBound f β C B ρ c Y)

theorem activeRecoveryRate_tendsto_zero {f : ℕ → ℤ} {β C B ρ c : ℝ}
    (hdiv : LambertDigits.Pisot.Geometry.ActivePrimeDivergence f) (hβ : 1 < β)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hc : 0 < c)
    (hcβ : c ≤ Real.log β) (hcρ : c ≤ -Real.log ρ) (J : ℕ) :
    Tendsto (activeRecoveryRate f β C B ρ c J) atTop (𝓝 0) := by
  exact (perturbationEntropyCost_tendsto_zero _).comp
    (by simpa only [mul_zero] using
      (activeTruncationErrorBound_tendsto_zero (C := C) (B := B)
        hdiv hβ hρ0 hρ1 hc hcβ hcρ).const_mul (J : ℝ))

/-- Both conditional recovery directions, for the literal full and common
truncated itinerary arrays, with a rate already proved to vanish. -/
theorem eventually_activeCube_M3 {β C B ρ c : ℝ} (hβ : LambertDigits.Pisot.Geometry.IsPisot β)
    {f : ℕ → ℤ} (hC : 0 ≤ C) (hbound : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C)
    (hdiv : LambertDigits.Pisot.Geometry.ActivePrimeDivergence f) (hB : 0 ≤ B)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hc : 0 < c)
    (hcβ : c ≤ Real.log β) (hcρ : c ≤ -Real.log ρ)
    (hdecay : ∀ j, ‖LambertDigits.Pisot.Geometry.pisotStableSums hβ j‖ ≤ B * ρ ^ j)
    (J : ℕ) (hJ : 0 < J) :
    ∀ᶠ Y : ℝ in atTop,
      (∫ θ, LambertDigits.Foundations.Entropy.conditionalEntropyBit (LambertDigits.Foundations.Entropy.samplesMass (activeArithmeticSourceSample f Y))
        (activeTruncatedCubeArray hβ f c J hJ Y θ) (activeTrueCubeArray hβ f J hJ Y θ)
        ∂LambertDigits.Pisot.Geometry.cubeThetaMeasure (LambertDigits.Pisot.Geometry.pisotDegree β) J) ≤
        ((LambertDigits.Foundations.Entropy.dilations (activeD f Y)).card : ℝ) * (activeEll f Y : ℝ) *
          activeRecoveryRate f β C B ρ c J Y ∧
      (∫ θ, LambertDigits.Foundations.Entropy.conditionalEntropyBit (LambertDigits.Foundations.Entropy.samplesMass (activeArithmeticSourceSample f Y))
        (activeTrueCubeArray hβ f J hJ Y θ) (activeTruncatedCubeArray hβ f c J hJ Y θ)
        ∂LambertDigits.Pisot.Geometry.cubeThetaMeasure (LambertDigits.Pisot.Geometry.pisotDegree β) J) ≤
        ((LambertDigits.Foundations.Entropy.dilations (activeD f Y)).card : ℝ) * (activeEll f Y : ℝ) *
          activeRecoveryRate f β C B ρ c J Y := by
  have hsmall := (activeTruncationErrorBound_tendsto_zero (C := C) (B := B)
    hdiv hβ.1 hρ0 hρ1 hc hcβ hcρ).const_mul (J : ℝ)
  simp only [mul_zero] at hsmall
  filter_upwards [eventually_activeTruncationDelta_moment_le hβ hC hbound hdiv hB hρ0.le hρ1 hc hdecay,
    hsmall.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with Y hmoment hε
  let x := fun n : ℕ => fun dk : ActiveCubeIndex f Y => activeTruncatedReal hβ f c Y n dk.1.val dk.2.val
  let δ := fun n : ℕ => fun dk : ActiveCubeIndex f Y => activeTruncationDelta hβ f c Y n dk.1.val dk.2.val
  have h := cube_array_M3 J hJ (activeArithmeticSourceSample f Y) x δ
    (η := 1) (e := activeTruncationErrorBound f β C B ρ c Y) zero_le_one le_rfl
    (fun dk => by simpa only [Real.rpow_one] using hmoment dk.1.val dk.1.property dk.2.val dk.2.isLt)
    (by simpa only [Real.rpow_one] using hε.le)
  have heq (θ : LambertDigits.Pisot.Geometry.CubeTheta (LambertDigits.Pisot.Geometry.pisotDegree β) J) :
      (fun n dk => LambertDigits.Pisot.Geometry.cubeLabel J hJ θ.val (LambertDigits.Pisot.Geometry.torusQuotient (x n dk + δ n dk))) =
        activeTrueCubeArray hβ f J hJ Y θ := by
    funext n dk
    exact (activeTrueCubeArray_eq hβ f hC hbound c J hJ Y θ n dk).symm
  dsimp only at h
  simp only [heq, Real.rpow_one, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin,
    Nat.cast_mul] at h
  exact h

#print axioms eventually_activeTruncationDelta_moment_le
#print axioms eventually_activeCube_M3

end LambertDigits.Pisot.Transfer
