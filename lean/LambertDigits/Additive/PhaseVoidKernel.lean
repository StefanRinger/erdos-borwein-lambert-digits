import LambertDigits.Additive.PhaseVoidArithmetic
import LambertDigits.Probability.Coupling.FiniteContracts

/-! # The proved void kernel at an arbitrary nonnegative phase intensity

The auxiliary B is fixed before the array scale tends to infinity.  The
intensity is the expectation under the genuine joint field P; the product
reference q is used only for the atom and relative entropy hypotheses.
-/
noncomputable section
open LambertDigits.Arithmetic.Model
open scoped BigOperators
namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i,iii)), the closed
finite void conclusion at intensity β, including zero.  The general kernel
is the already proved one, and no correlation or kernel assumption remains. -/
theorem phaseVoidLowerBound (β : ℝ) (hβ : 0 ≤ β) (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℝ, 4 < B ∧ ∃ delta : ℝ, 0 < delta ∧
      ∀ {S : Type} [Fintype S] {J k : ℕ} (F : ReadField S J k)
        (I c mStar : ℕ) (m : S → Fin k → ℕ),
        Geometry F I c mStar m → 0 < J →
        ∀ eta : ℝ, 0 < eta → eta ≤ Real.exp (-6) →
        (∀ s i a, F.referenceHitMass s i a ≤ eta) →
        0 ≤ F.Kbar → F.b ≤ β + delta → F.deltaVoid I c B ≤ delta →
        4 * B * F.s2Star I mStar eta / J ≤ delta →
          Real.exp (-β) - ε ≤ F.empty := by
  have hKern : kernelContractEmpty := LambertDigits.Probability.Coupling.core_empty_contract
  let theta : ℝ := min (ε / (4 * β + 8)) (1 / 4)
  have hden : 0 < 4 * β + 8 := by linarith
  have ht : 0 < theta := lt_min (div_pos hε hden) (by norm_num)
  have ht4 : theta ≤ 1 / 4 := min_le_right _ _
  have hte : (2 * β + 4) * theta ≤ ε := by
    have h : theta ≤ ε / (4 * β + 8) := min_le_left _ _
    have hh := (le_div_iff₀ hden).mp h
    nlinarith
  obtain ⟨rho0, hrho0, hcont⟩ :=
    Metric.continuousAt_iff.mp
      (continuous_binary_entropy.continuousAt : ContinuousAt binaryEntropy (1 : ℝ)) theta ht
  let rho : ℝ := min rho0 (min theta (1 / 4))
  have hrho : 0 < rho := lt_min hrho0 (lt_min ht (by norm_num))
  have hrho0' : rho ≤ rho0 := min_le_left _ _
  have hrhot : rho ≤ theta := (min_le_right _ _).trans (min_le_left _ _)
  have hrho4 : rho ≤ 1 / 4 := (min_le_right _ _).trans (min_le_right _ _)
  let B : ℝ := Real.exp (4 * (β + 1) / rho + 5)
  have hB : 4 < B := by
    have hp : 0 < 4 * (β + 1) / rho := by positivity
    have he := Real.add_one_le_exp (4 * (β + 1) / rho + 5)
    dsimp [B]
    linarith
  have hlog : Real.log B = 4 * (β + 1) / rho + 5 := Real.log_exp _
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
  have hk : F.kappaVoid I c mStar eta B ≤ β + theta := by
    unfold ReadField.kappaVoid
    linarith
  have hkl : F.kappaVoid I c mStar eta B / Real.log B ≤ rho / 2 := by
    apply (div_le_iff₀ hlogpos).mpr
    rw [hlog]
    have hid : rho / 2 * (4 * (β + 1) / rho + 5) = 2 * (β + 1) + 5 * rho / 2 := by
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
  have he := phaseVoidExponentialLowerBound hβ ht.le ht4 hk ha hh
  linarith

end LambertDigits.Additive
#print axioms LambertDigits.Additive.phaseVoidLowerBound
