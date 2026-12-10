import LambertDigits.Resonance.ZeroBlocks.MStarTailFoundations
import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.ProfileFarTail
import LambertDigits.Foundations.Canonical.Pisot_Geometry.SequencesAssembly

/-!
# A proved fractional coefficient moment for the full signed class

We choose a possibly smaller positive exponent than the displayed log(2)/log(K)
in the paper. This changes only the fixed buffer constant in H. The existing
fractional-profile theorem then gives the stronger prefix O(X log X), including
all exceptional signed local factors through the already proved majorant.
-/

noncomputable section
open Finset Filter LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.Resonant
open scoped Classical BigOperators Topology

namespace LambertDigits.Pisot.Transfer

theorem exists_mstar_small_exponent {a : ℕ} (d : MStarData a) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ (d.majorantBase : ℝ) ^ η ≤ 3 / 2 ∧
      (d.majorantBase : ℝ) ^ η ≤ 2 := by
  have hb : (1 : ℝ) ≤ d.majorantBase := by exact_mod_cast (d.two_le_majorantBase.trans' (by omega : 1 ≤ 2))
  exact exists_small_fractional_exponent hb hb

def multiplicativeTailExponent {a : ℕ} (d : MStarData a) : ℝ :=
  Classical.choose (exists_mstar_small_exponent d)

theorem multiplicativeTailExponent_spec {a : ℕ} (d : MStarData a) :
    0 < multiplicativeTailExponent d ∧ multiplicativeTailExponent d ≤ 1 ∧
      (d.majorantBase : ℝ) ^ multiplicativeTailExponent d ≤ 3 / 2 ∧
      (d.majorantBase : ℝ) ^ multiplicativeTailExponent d ≤ 2 :=
  Classical.choose_spec (exists_mstar_small_exponent d)

theorem profileProduct_majorantProfile {a : ℕ} (d : MStarData a) (n : ℕ) :
    profileProduct d.majorantProfile n = d.majorantProduct n := by
  simp only [profileProduct, MStarData.majorantProduct, Nat.support_factorization]

def multiplicativeMomentConstant {a : ℕ} (d : MStarData a) : ℝ :=
  d.C₀ ^ multiplicativeTailExponent d * Real.exp 9

theorem multiplicativeMomentConstant_pos {a : ℕ} (d : MStarData a) :
    0 < multiplicativeMomentConstant d :=
  mul_pos (Real.rpow_pos_of_pos d.C₀_pos _) (Real.exp_pos _)

/-- A genuine prefix estimate for the original signed coefficients, with
the previously verified fractional-profile mean as its arithmetic input. -/
theorem mstar_fractional_prefix_le {a : ℕ} (d : MStarData a) {u : ℕ → ℤ}
    (hu : ∀ n : ℕ, 0 < n → u n = d.coeff n) {X : ℕ} (hX : 0 < X) :
    (∑ n ∈ Ioc 0 X, |(u n : ℝ)| ^ multiplicativeTailExponent d) ≤
      multiplicativeMomentConstant d * X * (1 + Real.log X) := by
  obtain ⟨hη, hη1, hsmall, hfirst⟩ := multiplicativeTailExponent_spec d
  have hpref := profileProduct_fractional_prefix_le d.majorantProfile d.majorantProfile_zero
    hη.le (show (0 : ℝ) ≤ 1 by norm_num) (Nat.cast_nonneg d.majorantBase)
    (by simpa only [MStarData.majorantProfile, pow_one] using hfirst) hsmall
    (fun v _ => by simp only [MStarData.majorantProfile, Nat.cast_pow, one_mul]; exact le_rfl) hX
  simp only [profileProduct_majorantProfile, Real.one_rpow, mul_one] at hpref
  calc
    _ ≤ ∑ n ∈ Ioc 0 X,
        d.C₀ ^ multiplicativeTailExponent d * (d.majorantProduct n : ℝ) ^ multiplicativeTailExponent d := by
      apply sum_le_sum
      intro n hn
      rw [hu n (mem_Ioc.mp hn).1]
      have h := Real.rpow_le_rpow (abs_nonneg (d.coeff n : ℝ)) (d.majorantProduct_bound n) hη.le
      rw [Real.mul_rpow d.C₀_pos.le (Nat.cast_nonneg _)] at h
      exact h
    _ = d.C₀ ^ multiplicativeTailExponent d *
        ∑ n ∈ Ioc 0 X, (d.majorantProduct n : ℝ) ^ multiplicativeTailExponent d := by rw [mul_sum]
    _ ≤ d.C₀ ^ multiplicativeTailExponent d * (Real.exp 9 * X * (1 + Real.log X)) :=
      mul_le_mul_of_nonneg_left hpref (Real.rpow_nonneg d.C₀_pos.le _)
    _ = _ := by unfold multiplicativeMomentConstant; ring

theorem exists_mstar_fractional_prefix {a : ℕ} {u : ℕ → ℤ} (hu : IsMStar a u) :
    ∃ η C : ℝ, 0 < η ∧ η ≤ 1 ∧ 0 < C ∧ ∀ X : ℕ, 0 < X →
      (∑ n ∈ Ioc 0 X, |(u n : ℝ)| ^ η) ≤ C * X * (1 + Real.log X) := by
  obtain ⟨d, hd⟩ := hu
  exact ⟨multiplicativeTailExponent d, multiplicativeMomentConstant d,
    (multiplicativeTailExponent_spec d).1, (multiplicativeTailExponent_spec d).2.1,
    multiplicativeMomentConstant_pos d, fun _ hX => mstar_fractional_prefix_le d hd hX⟩

theorem summable_betaSeries_of_polynomial_bound {β C : ℝ} {e : ℕ}
    (hβ : 1 < β) {u : ℕ → ℤ}
    (hbound : ∀ n : ℕ, 0 < n → |(u n : ℝ)| ≤ C * (n : ℝ) ^ e) :
    Summable (fun n : ℕ => (u (n + 1) : ℝ) / β ^ (n + 1)) := by
  have hβ0 : 0 < β := by linarith
  have hr : ‖β⁻¹‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hβ0)]
    exact inv_lt_one_of_one_lt₀ hβ
  have hs := (summable_nat_add_iff 1).mpr
    ((summable_pow_mul_geometric_of_norm_lt_one e hr).mul_left C)
  refine hs.of_norm_bounded (fun n => ?_)
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hβ0 _)]
  calc
    _ ≤ (C * ((n + 1 : ℕ) : ℝ) ^ e) / β ^ (n + 1) :=
      div_le_div_of_nonneg_right (hbound _ (by omega)) (pow_nonneg hβ0.le _)
    _ = _ := by rw [div_eq_mul_inv, inv_pow]; ring

theorem hasSum_betaSeries_of_polynomial_bound {β C : ℝ} {e : ℕ}
    (hβ : 1 < β) {u : ℕ → ℤ}
    (hbound : ∀ n : ℕ, 0 < n → |(u n : ℝ)| ≤ C * (n : ℝ) ^ e) :
    HasSum (fun n : ℕ => (u (n + 1) : ℝ) / β ^ (n + 1)) (LambertDigits.Pisot.Geometry.betaSeries β u) := by
  rw [LambertDigits.Pisot.Geometry.betaSeries_eq_tsum_succ]
  exact (summable_betaSeries_of_polynomial_bound hβ hbound).hasSum

theorem hasSum_betaSeries_mstar {β : ℝ} (hβ : 1 < β)
    {a : ℕ} {u : ℕ → ℤ} (hu : IsMStar a u) :
    HasSum (fun n : ℕ => (u (n + 1) : ℝ) / β ^ (n + 1)) (LambertDigits.Pisot.Geometry.betaSeries β u) := by
  obtain ⟨C, hC, e, hbound⟩ := polynomialGrowth hu
  exact hasSum_betaSeries_of_polynomial_bound hβ hbound

end LambertDigits.Pisot.Transfer

#print axioms LambertDigits.Pisot.Transfer.exists_mstar_fractional_prefix
#print axioms LambertDigits.Pisot.Transfer.hasSum_betaSeries_mstar
