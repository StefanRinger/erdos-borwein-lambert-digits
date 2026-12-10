

import LambertDigits.Foundations.Analytic.CommonTruncationL1
import LambertDigits.Normality.Divergence.PisotSeries
import LambertDigits.Normality.Divergence.PisotBilateral
import LambertDigits.Arithmetic.Model.Positions

noncomputable section
open Finset Filter LambertDigits.Pisot.Transfer
open scoped Classical BigOperators Topology
namespace LambertDigits.Foundations.Analytic

/-- Paper: lem:truncation (Lemma A.12), ordinary polynomial growth
implies fractional polynomial growth for every 0 < η ≤ 1. -/
theorem polynomialFractionalBound (u : ℕ → ℤ) {C η : ℝ} (e : ℕ)
    (hC : 0 ≤ C) (hη : 0 < η) (hη1 : η ≤ 1)
    (hbound : ∀ n : ℕ, 0 < n → |(u n : ℝ)| ≤ C * (n : ℝ) ^ e)
    (n : ℕ) (hn : 0 < n) :
    |(u n : ℝ)| ^ η ≤ (C + 1) * (n : ℝ) ^ e := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : (1 : ℝ) ≤ (n : ℝ) ^ e := one_le_pow₀ hn1
  by_cases hu : |(u n : ℝ)| ≤ 1
  · calc
      _ ≤ 1 := Real.rpow_le_one (abs_nonneg _) hu hη.le
      _ ≤ (C + 1) * (n : ℝ) ^ e := by nlinarith
  · exact (Real.rpow_le_self_of_one_le (le_of_not_ge hu) hη1).trans
      ((hbound n hn).trans (by nlinarith))

/-- Paper: lem:truncation (Lemma A.12), the actual ceiling index stays
below floor N on the full real sample. No sample point or edge window is removed. -/
theorem arithmeticCeilingLeFloor {N : ℝ} {D d n : ℕ}
    (hN : 6 ≤ N) (hD : 4 ≤ D) (hd : d ∈ LambertDigits.Foundations.Entropy.dilations D)
    (hn : n ∈ LambertDigits.Arithmetic.Model.sample N) : LambertDigits.Arithmetic.Model.coverIndex d n ≤ ⌊N⌋₊ := by
  have hd3 : 3 ≤ d := by
    change d ∈ Ioc (D / 2) D at hd
    have h := (mem_Ioc.mp hd).1
    omega
  have hdr : (3 : ℝ) ≤ d := by exact_mod_cast hd3
  have hd0 : (0 : ℝ) < d := by linarith
  have hnN : (n : ℝ) ≤ 2 * N := by
    have hh := (mem_Ioc.mp hn).2
    exact (by exact_mod_cast hh : (n : ℝ) ≤ ⌊2 * N⌋₊).trans
      (Nat.floor_le (by linarith : 0 ≤ 2 * N))
  have hf := Nat.lt_floor_add_one N
  unfold LambertDigits.Arithmetic.Model.coverIndex
  apply Nat.ceil_le.mpr
  apply (div_le_iff₀ hd0).mpr
  have hfloor0 : (0 : ℝ) ≤ ⌊N⌋₊ := Nat.cast_nonneg _
  have hmul := mul_le_mul_of_nonneg_left hdr hfloor0
  nlinarith

/-- Paper: lem:truncation (Lemma A.12), the backward common cut is
literally the full range 0≤j≤H after zero extension, including H≥m. -/
theorem commonBackwardCutZeroExtension {q : ℕ} (u : ℕ → ℤ)
    (b : ℕ → Fin q → ℝ) (m H : ℕ) :
    (∑ j ∈ (range m).filter (fun j => j ≤ H), (u (m-j):ℝ) • b j) =
      ∑ j ∈ range (H+1),
        zeroExtendedCoefficient (fun k => (u k:ℝ)) ((m:ℤ)-j) • b j := by
  have hsub : (range m).filter (fun j => j ≤ H) ⊆ range (H+1) := by
    intro j hj
    exact mem_range.mpr (by have := (mem_filter.mp hj).2; omega)
  calc
    _ = ∑ j ∈ (range m).filter (fun j => j ≤ H),
        zeroExtendedCoefficient (fun k => (u k:ℝ)) ((m:ℤ)-j) • b j := by
      apply sum_congr rfl
      intro j hj
      rw [zeroExtendedCoefficient_sub _ (mem_range.mp (mem_filter.mp hj).1)]
    _ = _ := sum_subset hsub (by
      intro j hj hnot
      have hjm : m ≤ j := by
        by_contra hn
        exact hnot (mem_filter.mpr ⟨mem_range.mpr (by omega),by
          have := mem_range.mp hj
          omega⟩)
      have hz : ¬(0:ℤ) < (m:ℤ)-j := by omega
      simp only [zeroExtendedCoefficient, if_neg hz, zero_smul])

/-- Paper: lem:truncation (Lemma A.12), the geometric prefactor depends
only on the fixed matrix spectral data, vector and fractional exponent. -/
def commonTruncationConstant {q : ℕ} (v : Fin q → ℝ)
    (β ρ η B : ℝ) : ℝ :=
  (q : ℝ) ^ η * ‖v‖ ^ η / (1 - (β ^ η)⁻¹) +
  (q : ℝ) ^ η * B ^ η / (1 - ρ ^ η) + 1

/-- Paper: lem:truncation (Lemma A.12), the far-field error is independent
of the moment A, all rows, every outer iterate and both truncation lengths. -/
def commonTruncationFarError {q : ℕ} (v : Fin q → ℝ)
    (β η C : ℝ) (e : ℕ) (N : ℝ) : ℝ :=
  (q : ℝ) ^ η * ‖v‖ ^ η * ((2 : ℝ) ^ e * C * (β ^ η)⁻¹) *
    LambertDigits.Pisot.Transfer.natTail (fun j : ℕ => ((j : ℝ) + 1) ^ e *
      (Real.sqrt ((β ^ η)⁻¹)) ^ j) ⌊N⌋₊

/-- Paper: lem:truncation (Lemma A.12), positivity of the fixed constant. -/
theorem commonTruncationConstantPos {q : ℕ} (v : Fin q → ℝ)
    {β ρ η B : ℝ} (hβ : 1 < β) (hη : 0 < η) (hB : 0 ≤ B)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    0 < commonTruncationConstant v β ρ η B := by
  have hdenβ : 0 < 1 - (β ^ η)⁻¹ :=
    sub_pos.mpr (inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hβ hη))
  have hdenρ : 0 < 1 - ρ ^ η :=
    sub_pos.mpr (Real.rpow_lt_one hρ0.le hρ1 hη)
  unfold commonTruncationConstant
  positivity

/-- Paper: lem:truncation (Lemma A.12), the o(1) term vanishes through
all positive real scales, without a lower bound on the growth of H. -/
theorem commonTruncationFarErrorTendsto {q : ℕ} (v : Fin q → ℝ)
    {β η : ℝ} (hβ : 1 < β) (hη : 0 < η) (C : ℝ) (e : ℕ) :
    Tendsto (commonTruncationFarError v β η C e) atTop (𝓝 0) := by
  have hp := Real.one_lt_rpow hβ hη
  have hr0 : 0 < (β ^ η)⁻¹ := inv_pos.mpr (zero_lt_one.trans hp)
  have hr1 : (β ^ η)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp
  have hs0 : 0 < Real.sqrt ((β ^ η)⁻¹) := Real.sqrt_pos.mpr hr0
  have hsn : ‖Real.sqrt ((β ^ η)⁻¹)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hs0.le]
    simpa using Real.sqrt_lt_sqrt hr0.le hr1
  have ht := (LambertDigits.Pisot.Transfer.natTail_tendsto_zero
    (LambertDigits.Pisot.Transfer.summable_shifted_polynomial_geometric e hs0 hsn)).comp
      (tendsto_nat_floor_atTop (α := ℝ))
  change Tendsto (fun N : ℝ => commonTruncationFarError v β η C e N) atTop (𝓝 0)
  simpa only [commonTruncationFarError, Function.comp_def, mul_zero] using
    ht.const_mul ((q : ℝ) ^ η * ‖v‖ ^ η * ((2 : ℝ) ^ e * C * (β ^ η)⁻¹))

/-- Paper: lem:truncation (Lemma A.12), the explicit original majorant has
exactly the two geometric factors printed.
-/
theorem commonTruncationMajorantLe {q : ℕ} (v : Fin q → ℝ)
    {β ρ η C A B N : ℝ} (e H : ℕ)
    (hβ : 1 < β) (hη : 0 < η) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    commonTruncationL1Majorant v β ρ η C A B e ⌊N⌋₊ H ≤
      commonTruncationConstant v β ρ η B * A *
        (β ^ (-η * (H : ℝ)) + ρ ^ (η * (H : ℝ))) +
      commonTruncationFarError v β η C e N := by
  let r : ℝ := (β ^ η)⁻¹
  let s : ℝ := ρ ^ η
  let a : ℝ := (q : ℝ) ^ η * ‖v‖ ^ η / (1-r)
  let b : ℝ := (q : ℝ) ^ η * B ^ η / (1-s)
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hr0 : 0 < r := inv_pos.mpr (Real.rpow_pos_of_pos hβ0 η)
  have hr1 : r < 1 := inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hβ hη)
  have hs0 : 0 < s := Real.rpow_pos_of_pos hρ0 η
  have hs1 : s < 1 := Real.rpow_lt_one hρ0.le hρ1 hη
  have ha0 : 0 ≤ a := by dsimp [a]; positivity
  have hb0 : 0 ≤ b := by dsimp [b]; positivity
  have hra : r ^ (H+1) ≤ r ^ H :=
    pow_le_pow_of_le_one hr0.le hr1.le (Nat.le_succ H)
  have hsa : s ^ (H+1) ≤ s ^ H :=
    pow_le_pow_of_le_one hs0.le hs1.le (Nat.le_succ H)
  have hrpow : r ^ H = β ^ (-η * (H : ℝ)) := by
    dsimp [r]
    rw [inv_pow, ← Real.rpow_mul_natCast hβ0.le,
      ← Real.rpow_neg hβ0.le]
    congr 1
    ring
  have hspow : s ^ H = ρ ^ (η * (H : ℝ)) :=
    (Real.rpow_mul_natCast hρ0.le η H).symm
  have hconst : commonTruncationConstant v β ρ η B = a+b+1 := rfl
  have haK : a ≤ commonTruncationConstant v β ρ η B := by rw [hconst]; linarith
  have hbK : b ≤ commonTruncationConstant v β ρ η B := by rw [hconst]; linarith
  have heq : commonTruncationL1Majorant v β ρ η C A B e ⌊N⌋₊ H =
      a*A*r^(H+1) + b*A*s^(H+1) + commonTruncationFarError v β η C e N := by
    dsimp [commonTruncationL1Majorant, commonTruncationFarError, a, b, r, s]
    ring
  rw [heq]
  calc
    _ ≤ a*A*r^H + b*A*s^H + commonTruncationFarError v β η C e N :=
      add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left hra (mul_nonneg ha0 hA))
        (mul_le_mul_of_nonneg_left hsa (mul_nonneg hb0 hA))) le_rfl
    _ ≤ commonTruncationConstant v β ρ η B * A * r^H +
        commonTruncationConstant v β ρ η B * A * s^H +
        commonTruncationFarError v β η C e N := by
      apply add_le_add _ le_rfl
      exact add_le_add
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right haK hA)
          (pow_nonneg hr0.le _))
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbK hA)
          (pow_nonneg hs0.le _))
    _ = _ := by rw [hrpow,hspow]; ring

/-- Paper: lem:truncation (Lemma A.12), the full original real-scale
sample and every integer shift |j| ≤ N. The cut H is any natural number;
no moment is silently lost by flooring N. -/
theorem commonTruncationRealSampleBound {q : ℕ}
    (E : (Fin q → ℝ) ≃ₗ[ℝ] (Fin q → ℝ)) {β ρ η C A B N : ℝ}
    {e D Q ell : ℕ} (hβ : 1 < β) (hη : 0 < η) (hη1 : η ≤ 1)
    (hC : 0 ≤ C) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {v : Fin q → ℝ} (hv : E v = β • v) (w : Fin q → ℝ)
    (u : ℕ → ℤ)
    (hpoly : ∀ n : ℕ, 0 < n → |(u n : ℝ)| ≤ C * (n : ℝ) ^ e)
    (hN : 6 ≤ N) (hD : 4 ≤ D) (hQ : 0 < Q) (hQN : 2*(Q:ℝ) ≤ N)
    (hell : 2*(ell:ℝ) ≤ N)
    (hmoment : ∀ d ∈ LambertDigits.Foundations.Entropy.dilations D, ∀ j : ℤ, |(j:ℝ)| ≤ N →
      (∑ n ∈ LambertDigits.Arithmetic.Model.sample N, LambertDigits.Arithmetic.Model.pointMass N Q n *
        |zeroExtendedCoefficient (fun k => (u k : ℝ))
          ((LambertDigits.Arithmetic.Model.coverIndex d n : ℤ)+j)|^η) ≤ A)
    (hdecay : ∀ j, ‖(E ^ j) w‖ ≤ B * ρ ^ j) (H : ℕ) :
    finiteRealMaximum ((LambertDigits.Foundations.Entropy.dilations D).product (range ell))
      (fun dk => ∑ n ∈ LambertDigits.Arithmetic.Model.sample N, LambertDigits.Arithmetic.Model.pointMass N Q n *
        (∑ i : Fin q, |((E ^ dk.2)
          (bilateralTruncationError β u v (fun j => (E ^ j) w)
            (LambertDigits.Arithmetic.Model.coverIndex dk.1 n) (ell+H) H)) i|)^η) ≤
      commonTruncationConstant v β ρ η B * A *
        (β^(-η*(H:ℝ)) + ρ^(η*(H:ℝ))) +
      commonTruncationFarError v β η (C+1) e N := by
  let S := arithmeticSourceSample N Q hQ hQN
  have hfloor : (⌊N⌋₊ : ℝ) ≤ N := Nat.floor_le (by linarith)
  have hp (d : ℕ) (hd : d ∈ LambertDigits.Foundations.Entropy.dilations D) (j : ℕ) (hj : j < ⌊N⌋₊) :
      (∑ n ∈ S.s, S.w n * |(u (LambertDigits.Arithmetic.Model.coverIndex d n+j+1):ℝ)|^η) ≤ A := by
    have hjr : ((j+1:ℕ):ℝ) ≤ N :=
      (by exact_mod_cast hj : ((j+1:ℕ):ℝ) ≤ ⌊N⌋₊).trans hfloor
    have hh := hmoment d hd ((j+1:ℕ):ℤ) (by
      rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (j+1))]
      exact hjr)
    change (∑ n ∈ LambertDigits.Arithmetic.Model.sample N, LambertDigits.Arithmetic.Model.pointMass N Q n *
      |(u (LambertDigits.Arithmetic.Model.coverIndex d n+j+1):ℝ)|^η) ≤ A
    convert hh using 1
    apply sum_congr rfl
    intro n hn
    congr 2
    have he : (LambertDigits.Arithmetic.Model.coverIndex d n:ℤ)+((j+1:ℕ):ℤ) =
      ((LambertDigits.Arithmetic.Model.coverIndex d n+j+1:ℕ):ℤ) := by omega
    rw [he, zeroExtendedCoefficient_nat _ (by omega)]
  have hm (d : ℕ) (hd : d ∈ LambertDigits.Foundations.Entropy.dilations D) (j : ℕ) (hj : j < ⌊N⌋₊) :
      (∑ n ∈ S.s, S.w n * |zeroExtendedCoefficient (fun k => (u k:ℝ))
        ((LambertDigits.Arithmetic.Model.coverIndex d n:ℤ)-j)|^η) ≤ A := by
    have hjr : (j:ℝ) ≤ N := (by exact_mod_cast hj.le : (j:ℝ) ≤ ⌊N⌋₊).trans hfloor
    simpa only [S, arithmeticSourceSample, sub_eq_add_neg] using
      hmoment d hd (-(j:ℤ)) (by simpa using hjr)
  have hb := commonTruncationMaximumL1Bound S E hβ hη hη1
    (show 0 ≤ C+1 by linarith) hA hB hρ0 hρ1 hv w u
    (LambertDigits.Normality.Divergence.hasSum_betaSeries_of_polynomial_bound hβ hpoly)
    (polynomialFractionalBound u e hC hη hη1 hpoly)
    (LambertDigits.Foundations.Entropy.dilations D) (fun n d => LambertDigits.Arithmetic.Model.coverIndex d n)
    (fun d hd n hn => arithmeticCeilingLeFloor hN hD hd hn) hp hm hdecay
    (Nat.le_floor (by exact_mod_cast hell)) H
  exact hb.trans (commonTruncationMajorantLe v e H hβ hη hA hB hρ0 hρ1)

/-- Paper: lem:truncation (Lemma A.12), the literal free matrix endpoint.
The fixed geometric constant is chosen BEFORE the coefficient sequence;
the vanishing error is then chosen before every sample, moment and cut.
The maximum uses actual coordinate ℓ¹ moments of Φ^k Δ_d. -/
theorem matrixCommonTruncationUniform {q : ℕ}
    {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ} (hA : IsPisotMatrix A β)
    (σ : PisotSpectralData A β) (v : Fin q → ℤ)
    {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ u : ℕ → ℤ,
      (∃ C : ℝ, 0 < C ∧ ∃ e : ℕ,
        ∀ n : ℕ, 0 < n → |(u n:ℝ)| ≤ C*(n:ℝ)^e) →
      ∃ error : ℝ → ℝ, Tendsto error atTop (𝓝 0) ∧
      ∀ (N moment : ℝ) (D Q ell H : ℕ),
        6 ≤ N → 4 ≤ D → 0 < Q → 2*(Q:ℝ) ≤ N →
        2*(ell:ℝ) ≤ N → 0 ≤ moment →
        (∀ d ∈ LambertDigits.Foundations.Entropy.dilations D, ∀ j : ℤ, |(j:ℝ)| ≤ N →
          (∑ n ∈ LambertDigits.Arithmetic.Model.sample N, LambertDigits.Arithmetic.Model.pointMass N Q n *
            |zeroExtendedCoefficient (fun k => (u k:ℝ))
              ((LambertDigits.Arithmetic.Model.coverIndex d n:ℤ)+j)|^η) ≤ moment) →
        finiteRealMaximum ((LambertDigits.Foundations.Entropy.dilations D).product (range ell))
          (fun dk => ∑ n ∈ LambertDigits.Arithmetic.Model.sample N, LambertDigits.Arithmetic.Model.pointMass N Q n *
            (∑ i : Fin q, |((LambertDigits.Averages.MatrixCore.integerMatrixEquiv
              A hA.det_ne_zero ^ dk.2)
              (bilateralTruncationError β u (expandingPart A β v)
                (fun j => (LambertDigits.Averages.MatrixCore.integerMatrixEquiv
                  A hA.det_ne_zero ^ j)
                  (σ.stableProjection (LambertDigits.Averages.MatrixCore.intVectorCast v)))
                (LambertDigits.Arithmetic.Model.coverIndex dk.1 n) (ell+H) H)) i|)^η) ≤
          K*moment*(β^(-η*(H:ℝ))+σ.rho^(η*(H:ℝ)))+error N := by
  let E := LambertDigits.Averages.MatrixCore.integerMatrixEquiv A hA.det_ne_zero
  let ve := expandingPart A β v
  let w := σ.stableProjection (LambertDigits.Averages.MatrixCore.intVectorCast v)
  let B := σ.bound * ‖LambertDigits.Averages.MatrixCore.intVectorCast v‖
  have hB : 0 ≤ B := mul_nonneg σ.bound_nonneg (norm_nonneg _)
  have hv : E ve = β • ve := expandingPart_integerEquiv_eigen hA v
  have hdecay (j : ℕ) : ‖(E^j) w‖ ≤ B*σ.rho^j := by
    rw [← realMatrixOrbit_eq_integerEquiv]
    simpa only [B,mul_assoc,mul_left_comm,mul_comm] using
      σ.stableProjection_decay (LambertDigits.Averages.MatrixCore.intVectorCast v) j
  refine ⟨commonTruncationConstant ve β σ.rho η B,
    commonTruncationConstantPos ve hA.1 hη hB σ.rho_pos σ.rho_lt_one,?_⟩
  intro u hpoly
  obtain ⟨C,hC,e,hbound⟩ := hpoly
  refine ⟨commonTruncationFarError ve β η (C+1) e,
    commonTruncationFarErrorTendsto ve hA.1 hη (C+1) e,?_⟩
  intro N moment D Q ell H hN hD hQ hQN hell hmoment0 hmoment
  exact commonTruncationRealSampleBound E hA.1 hη hη1 hC.le hmoment0 hB
    σ.rho_pos σ.rho_lt_one hv w u hbound hN hD hQ hQN hell hmoment hdecay H

end LambertDigits.Foundations.Analytic

#check @LambertDigits.Foundations.Analytic.polynomialFractionalBound
#print axioms LambertDigits.Foundations.Analytic.polynomialFractionalBound
#check @LambertDigits.Foundations.Analytic.arithmeticCeilingLeFloor
#print axioms LambertDigits.Foundations.Analytic.arithmeticCeilingLeFloor
#check @LambertDigits.Foundations.Analytic.commonBackwardCutZeroExtension
#print axioms LambertDigits.Foundations.Analytic.commonBackwardCutZeroExtension
#check @LambertDigits.Foundations.Analytic.commonTruncationConstantPos
#print axioms LambertDigits.Foundations.Analytic.commonTruncationConstantPos
#check @LambertDigits.Foundations.Analytic.commonTruncationFarErrorTendsto
#print axioms LambertDigits.Foundations.Analytic.commonTruncationFarErrorTendsto
#check @LambertDigits.Foundations.Analytic.commonTruncationMajorantLe
#print axioms LambertDigits.Foundations.Analytic.commonTruncationMajorantLe
#check @LambertDigits.Foundations.Analytic.commonTruncationRealSampleBound
#print axioms LambertDigits.Foundations.Analytic.commonTruncationRealSampleBound
#check @LambertDigits.Foundations.Analytic.matrixCommonTruncationUniform
#print axioms LambertDigits.Foundations.Analytic.matrixCommonTruncationUniform
