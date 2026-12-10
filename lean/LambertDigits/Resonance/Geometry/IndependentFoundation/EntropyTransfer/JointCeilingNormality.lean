import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.MovingCeilingNormality

/-!
# Joint actual ceiling-word entropy to ordinary normality

The joint observable is sampled on the literal dyad (N,2N]. Its coordinate
set is the actual octave D/2<d≤D and may grow with the scale. Finite joint
subadditivity bounds the unweighted mean of actual marginal deficits by
the normalized joint deficit. The moving normality theorem then reduces
to fixed short words before using entropy continuity.
-/

open Finset Real Filter
open scoped Topology Classical

namespace LambertDigits.Digits.Foundation.EntropyTransfer

noncomputable section

namespace Sample

/-- Reindex the already proved finite-coordinate subadditivity onto an
arbitrary finite coordinate set; no independence is needed. -/
theorem H_fintype_pi_le_sum {ι κ α : Type*} [Fintype κ] [DecidableEq α]
    (S : Sample ι) (X : ι → κ → α) :
    S.H X ≤ ∑ k : κ, S.H (fun i => X i k) := by
  let e := Fintype.equivFin κ
  let Y : ι → Fin (Fintype.card κ) → α := fun i j => X i (e.symm j)
  have hXY : S.H X = S.H Y := by
    apply le_antisymm
    · apply S.H_le_of_determined
      intro i hi j hj h
      funext k
      have hh := congrFun h (e k)
      simpa only [Y, Equiv.symm_apply_apply] using hh
    · apply S.H_le_of_determined
      intro i hi j hj h
      funext k
      exact congrFun h (e.symm k)
  rw [hXY]
  have hs : (∑ j : Fin (Fintype.card κ), S.H (fun i => X i (e.symm j))) =
      ∑ k : κ, S.H (fun i => X i k) := e.symm.sum_comp (fun k => S.H (fun i => X i k))
  exact (S.H_pi_le_sum Y).trans_eq hs

end Sample

/-- Maximum entropy for an arbitrary actual finite-alphabet dyadic law. -/
theorem dyadicEntropy_le_log_card {α : Type*} [Fintype α] [DecidableEq α]
    (X : ℕ → α) (N : ℕ) : dyadicEntropy X N ≤ log (Fintype.card α) := by
  letI : Nonempty α := ⟨X 0⟩
  by_cases hN : N = 0
  · subst N
    simp only [dyadicEntropy, finiteEntropy, dyadicLaw, Nat.cast_zero, div_zero,
      Real.negMulLog_zero, sum_const_zero]
    exact Real.log_nonneg (by exact_mod_cast
      (show 1 ≤ Fintype.card α from Fintype.card_pos))
  · rw [← dyadicSample_H X (Nat.pos_of_ne_zero hN)]
    simpa only [card_univ] using
      (dyadicSample N (Nat.pos_of_ne_zero hN)).H_le_log_card X univ (fun _ _ => mem_univ _)

theorem ceilingWordDeficit_nonneg {B : ℕ} (hB : 2 ≤ B) (x : ℝ)
    {L : ℕ} (hL : 0 < L) (d N : ℕ) :
    0 ≤ ceilingWordDeficit (by omega : 0 < B) x L d N := by
  have hB0 : 0 < B := by omega
  have hcap : 0 < (L : ℝ)*log B := mul_pos (by exact_mod_cast hL)
    (Real.log_pos (by exact_mod_cast (show 1 < B by omega)))
  have hbound : ceilingDyadicEntropy (orbitWord hB0 L x) d N ≤ (L : ℝ)*log B := by
    simpa only [ceilingDyadicEntropy,ceilingDyadicLaw,dyadicEntropy,Fintype.card_fin,
      Nat.cast_pow,Real.log_pow] using
        dyadicEntropy_le_log_card (fun n => orbitWord hB0 L x (ceilIndex d n)) N
  unfold ceilingWordDeficit
  have h := (div_le_one hcap).mpr hbound
  linarith

/-- The actual joint word observable, including every dilation in the octave. -/
def jointCeilingWord {B : ℕ} (hB : 0 < B) (x : ℝ) (L D n : ℕ) :
    ↥(Ioc (D/2) D) → Fin (B^L) :=
  fun d => orbitWord hB L x (ceilIndex d n)

def jointCeilingWordDeficit {B : ℕ} (hB : 0 < B) (x : ℝ) (L D N : ℕ) : ℝ :=
  1 - dyadicEntropy (jointCeilingWord hB x L D) N /
    (((Ioc (D/2) D).card : ℝ)*(L : ℝ)*log B)

/-- Literal joint subadditivity at a finite empirical scale. The number of
coordinate dilations is arbitrary and is charged in the normalization. -/
theorem average_ceiling_deficit_le_joint {B L D N : ℕ}
    (hB : 2 ≤ B) (hL : 0 < L) (hD : 1 ≤ D) (hN : 0 < N) (x : ℝ) :
    (∑ d ∈ Ioc (D/2) D, ceilingWordDeficit (by omega : 0 < B) x L d N) /
      ((Ioc (D/2) D).card : ℝ) ≤
        jointCeilingWordDeficit (by omega : 0 < B) x L D N := by
  have hB0 : 0 < B := by omega
  have hcard : 0 < (Ioc (D/2) D).card := by
    rw [Nat.card_Ioc]
    exact Nat.sub_pos_of_lt (Nat.div_lt_self hD (by norm_num : 1 < 2))
  have hcR : (0 : ℝ) < (Ioc (D/2) D).card := by exact_mod_cast hcard
  have hlog : 0 < log (B : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < B by omega))
  have hcap : 0 < (L : ℝ)*log B := mul_pos (by exact_mod_cast hL) hlog
  have hsub : dyadicEntropy (jointCeilingWord hB0 x L D) N ≤
      ∑ d ∈ Ioc (D/2) D, ceilingDyadicEntropy (orbitWord hB0 L x) d N := by
    have h := (dyadicSample N hN).H_fintype_pi_le_sum (jointCeilingWord hB0 x L D)
    simp only [dyadicSample_H,jointCeilingWord] at h
    change dyadicEntropy (jointCeilingWord hB0 x L D) N ≤
      ∑ d : ↥(Ioc (D/2) D), ceilingDyadicEntropy (orbitWord hB0 L x) d N at h
    exact h.trans_eq (Finset.sum_coe_sort (Ioc (D/2) D)
      (fun d : ℕ => ceilingDyadicEntropy (orbitWord hB0 L x) d N))
  have hnorm := div_le_div_of_nonneg_right hsub
    (mul_nonneg hcR.le hcap.le)
  have heq : (∑ d ∈ Ioc (D/2) D, ceilingWordDeficit hB0 x L d N) /
      ((Ioc (D/2) D).card : ℝ) =
      1 - (∑ d ∈ Ioc (D/2) D, ceilingDyadicEntropy (orbitWord hB0 L x) d N) /
        (((Ioc (D/2) D).card : ℝ)*((L : ℝ)*log B)) := by
    simp only [ceilingWordDeficit,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,← sum_div]
    field_simp
  rw [heq]
  unfold jointCeilingWordDeficit
  rw [mul_assoc]
  linarith

/-- Joint entropy on the genuine empirical N=D(M)*M sample implies ordinary
normality, also when both the word alphabet and the dilation index set grow. -/
theorem isNormal_of_joint_movingCeilingLongWordEntropy {B : ℕ}
    (hB : 2 ≤ B) (x : ℝ) (D L : ℕ → ℕ)
    (hD : ∀ᶠ M in atTop, 1 ≤ D M)
    (hL : Tendsto L atTop atTop)
    (hscale : Tendsto (fun M => (L M : ℝ)/(M : ℝ)) atTop (𝓝 0))
    (hjoint : Tendsto (fun M => jointCeilingWordDeficit (by omega : 0 < B)
      x (L M) (D M) (D M*M)) atTop (𝓝 0)) : BinaryObstruction.IsNormal B x := by
  apply isNormal_of_uniform_movingCeilingLongWordEntropy hB x D L hD hL hscale
  apply squeeze_zero' _ _ hjoint
  · filter_upwards [hL.eventually_gt_atTop 0] with M hLM
    exact div_nonneg (sum_nonneg fun d hd => ceilingWordDeficit_nonneg hB x hLM d _) (Nat.cast_nonneg _)
  · filter_upwards [hD,eventually_gt_atTop (0 : ℕ),hL.eventually_gt_atTop 0] with M hDM hM hLM
    exact average_ceiling_deficit_le_joint hB hLM hDM (Nat.mul_pos hDM hM) x

end
end LambertDigits.Digits.Foundation.EntropyTransfer
