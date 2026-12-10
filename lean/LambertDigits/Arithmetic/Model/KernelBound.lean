import LambertDigits.Arithmetic.Model.Assumptions
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.FieldSimp

/-!
# The pure limiting step after S-V

This does not establish the core contract. The contract is used as
a theorem parameter. The auxiliary parameter B is chosen first;
a fixed explicitly quantified smallness parameter for the array
then suffices.
-/

noncomputable section
open scoped BigOperators

namespace LambertDigits.Arithmetic.Model

theorem binary_entropy_one : binaryEntropy 1 = 0 := by
  simp [binaryEntropy]

theorem continuous_binary_entropy : Continuous binaryEntropy := by
  have h := Real.continuous_mul_log.neg.sub
    (Real.continuous_mul_log.comp
      ((continuous_const : Continuous (fun _ : ℝ => (1 : ℝ))).sub continuous_id))
  apply h.congr
  intro x
  simp [binaryEntropy, Function.comp_def, neg_mul]

/-- A quantitative last step: small entropy and denominator losses yield
the desired exponential lower bound. -/
theorem void_exp_lower_bound {kap alpha theta : ℝ}
    (ht0 : 0 ≤ theta) (ht4 : theta ≤ 1 / 4)
    (hk : kap ≤ 1 + theta) (ha : 1 - theta ≤ alpha)
    (hh : binaryEntropy alpha ≤ theta) :
    Real.exp (-1) - 4 * theta ≤
      Real.exp (-(kap + binaryEntropy alpha) / alpha) := by
  have hap : 0 < alpha := by linarith
  have hmul : (1 + 4 * theta) * (1 - theta) ≤ (1 + 4 * theta) * alpha :=
    mul_le_mul_of_nonneg_left ha (by linarith)
  have htquad : 4 * theta ^ 2 ≤ theta := by nlinarith
  have hratio : (kap + binaryEntropy alpha) / alpha ≤ 1 + 4 * theta := by
    apply (div_le_iff₀ hap).mpr
    nlinarith
  have hmon : Real.exp (-(1 + 4 * theta)) ≤
      Real.exp (-(kap + binaryEntropy alpha) / alpha) := by
    apply Real.exp_le_exp.mpr
    simpa only [neg_div] using neg_le_neg hratio
  have htangent := Real.add_one_le_exp (-4 * theta)
  have hepos : 0 ≤ Real.exp (-1) := (Real.exp_pos _).le
  have heone : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have hscaled := mul_le_mul_of_nonneg_left htangent hepos
  have hlast : Real.exp (-1) - 4 * theta ≤
      Real.exp (-1) * (1 - 4 * theta) := by nlinarith
  calc
    Real.exp (-1) - 4 * theta ≤ Real.exp (-1) * (1 - 4 * theta) := hlast
    _ ≤ Real.exp (-1) * Real.exp (-4 * theta) := by linarith
    _ = Real.exp (-(1 + 4 * theta)) := by rw [← Real.exp_add]; congr 1 <;> ring
    _ ≤ _ := hmon

theorem ReadField.b_nonneg {S : Type} [Fintype S] {J k : ℕ}
    (F : ReadField S J k) : 0 ≤ F.b := by
  unfold ReadField.b ReadField.expectation
  apply div_nonneg _ (Nat.cast_nonneg _)
  exact Finset.sum_nonneg fun s _ => mul_nonneg (F.π_nonneg s)
    (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun x _ =>
      mul_nonneg (F.P_nonneg s x) (Nat.cast_nonneg _))

theorem ReadField.s2_star_nonneg {S : Type} [Fintype S] {J k : ℕ}
    (F : ReadField S J k) (I mStar : ℕ) {eta : ℝ}
    (heta : 0 < eta) (heta1 : eta < 1) (hK : 0 ≤ F.Kbar) :
    0 ≤ F.s2Star I mStar eta := by
  have hlog : 0 < Real.log (1 / eta) := Real.log_pos ((one_lt_div heta).mpr heta1)
  unfold ReadField.s2Star
  positivity

theorem ReadField.deltaVoid_nonneg {S : Type} [Fintype S] {J k : ℕ}
    (F : ReadField S J k) (I c : ℕ) {B : ℝ} (hB : 0 ≤ B) (hK : 0 ≤ F.Kbar) :
    0 ≤ F.deltaVoid I c B := by
  unfold ReadField.deltaVoid
  positivity

/-- Finite ε-δ consequence of the exact supplied S-V contract. The order
`ε → B → δ → array` prevents a growing B from being used without a rate. -/
theorem empty_lower_bound_at_small_errors (hKern : kernelContractEmpty)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℝ, 4 < B ∧ ∃ delta : ℝ, 0 < delta ∧
      ∀ {S : Type} [Fintype S] {J k : ℕ} (F : ReadField S J k)
        (I c mStar : ℕ) (m : S → Fin k → ℕ),
        Geometry F I c mStar m → 0 < J →
        ∀ eta : ℝ, 0 < eta → eta ≤ Real.exp (-6) →
        (∀ s i a, F.referenceHitMass s i a ≤ eta) →
        0 ≤ F.Kbar → F.b ≤ 1 + delta → F.deltaVoid I c B ≤ delta →
        4 * B * F.s2Star I mStar eta / J ≤ delta →
          Real.exp (-1) - ε ≤ F.empty := by
  let theta : ℝ := min (ε / 8) (1 / 4)
  have ht : 0 < theta := lt_min (by positivity) (by norm_num)
  have ht4 : theta ≤ 1 / 4 := min_le_right _ _
  have hte : 4 * theta ≤ ε := by
    have h := min_le_left (ε / 8) (1 / 4)
    dsimp [theta]
    linarith
  obtain ⟨rho0, hrho0, hcont⟩ :=
    Metric.continuousAt_iff.mp
      (continuous_binary_entropy.continuousAt : ContinuousAt binaryEntropy (1 : ℝ)) theta ht
  let rho : ℝ := min rho0 (min theta (1 / 4))
  have hrho : 0 < rho := lt_min hrho0 (lt_min ht (by norm_num))
  have hrho0' : rho ≤ rho0 := min_le_left _ _
  have hrhot : rho ≤ theta := (min_le_right _ _).trans (min_le_left _ _)
  have hrho4 : rho ≤ 1 / 4 := (min_le_right _ _).trans (min_le_right _ _)
  let B : ℝ := Real.exp (4 / rho + 5)
  have hB : 4 < B := by
    have hp : 0 < 4 / rho := by positivity
    have he := Real.add_one_le_exp (4 / rho + 5)
    dsimp [B]
    linarith
  have hlog : Real.log B = 4 / rho + 5 := Real.log_exp _
  have hlogpos : 0 < Real.log B := Real.log_pos (by linarith)
  let delta : ℝ := min (theta / 3) (rho / 8)
  have hd : 0 < delta := lt_min (by positivity) (by positivity)
  have hdt : 3 * delta ≤ theta := by
    have h := min_le_left (theta / 3) (rho / 8)
    dsimp [delta]
    linarith
  have hdr : 8 * delta ≤ rho := by
    have h := min_le_right (theta / 3) (rho / 8)
    dsimp [delta]
    linarith
  refine ⟨B, hB, delta, hd, ?_⟩
  intro S inst J k F I c mStar m hgeo hJ eta heta hsmall hmass hK hb hdv hs
  have heta1 : eta < 1 := hsmall.trans_lt (Real.exp_lt_one_iff.mpr (by norm_num))
  have hS0 := F.s2_star_nonneg I mStar heta heta1 hK
  have hD0 := F.deltaVoid_nonneg I c (by linarith : 0 ≤ B) hK
  have hz0 : 0 ≤ 4 * B * F.s2Star I mStar eta / J := by positivity
  have hk0 : 0 ≤ F.kappaVoid I c mStar eta B := by
    unfold ReadField.kappaVoid
    linarith [F.b_nonneg]
  have hk : F.kappaVoid I c mStar eta B ≤ 1 + theta := by
    unfold ReadField.kappaVoid
    linarith
  have hkl : F.kappaVoid I c mStar eta B / Real.log B ≤ rho / 2 := by
    apply (div_le_iff₀ hlogpos).mpr
    rw [hlog]
    have hid : rho / 2 * (4 / rho + 5) = 2 + 5 * rho / 2 := by
      field_simp
      <;> ring
    rw [hid]
    linarith
  have hdouble : 8 * B * F.s2Star I mStar eta / J =
      2 * (4 * B * F.s2Star I mStar eta / J) := by ring
  have hg0 : 0 ≤ 1 - F.alphaVoid I c mStar eta B := by
    unfold ReadField.alphaVoid
    rw [hdouble]
    have h := div_nonneg hk0 hlogpos.le
    nlinarith
  have hgap : 1 - F.alphaVoid I c mStar eta B < rho := by
    unfold ReadField.alphaVoid
    rw [hdouble]
    nlinarith
  have ha : 1 - theta ≤ F.alphaVoid I c mStar eta B := by linarith
  have hahalf : 1 / 2 ≤ F.alphaVoid I c mStar eta B := by linarith
  have hdist : dist (F.alphaVoid I c mStar eta B) 1 < rho0 := by
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg hg0]
    exact hgap.trans_le hrho0'
  have hh : binaryEntropy (F.alphaVoid I c mStar eta B) ≤ theta := by
    have h := hcont hdist
    rw [binary_entropy_one, Real.dist_eq, sub_zero] at h
    exact (le_abs_self _).trans h.le
  have hf := hKern F I c mStar m hgeo hJ eta heta hsmall hmass B hB hahalf
  have he := void_exp_lower_bound ht.le ht4 hk ha hh
  linarith

#print axioms empty_lower_bound_at_small_errors

end LambertDigits.Arithmetic.Model
