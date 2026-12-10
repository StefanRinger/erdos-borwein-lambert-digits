import LambertDigits.Resonance.ZeroBlocks.Growth
import LambertDigits.Resonance.ZeroBlocks.Deterministic

/-!
# Literal absolute-tail and coefficient-majorant bridges

This file depends only on the new, verified coefficient and deterministic
libraries. The full Omega majorant is an explicit arithmetic function,
not another coefficient class and not a hypothesis. It is used only for
the far tail, never for the repeated-prime height in Step 5.
-/

noncomputable section
open Filter Finset
open scoped BigOperators Topology Classical

namespace LambertDigits.Resonance.ZeroBlocks

namespace MStarData

def majorantBase {a : ℕ} (d : MStarData a) : ℕ := ⌈d.K⌉₊

def majorantProfile {a : ℕ} (d : MStarData a) (v : ℕ) : ℕ :=
  d.majorantBase ^ v

/-- The finite product of the literal full-Omega majorant. -/
def majorantProduct {a : ℕ} (d : MStarData a) (n : ℕ) : ℕ :=
  ∏ p ∈ n.factorization.support, d.majorantProfile (n.factorization p)

theorem two_le_majorantBase {a : ℕ} (d : MStarData a) : 2 ≤ d.majorantBase := by
  have h : (2 : ℝ) ≤ (d.majorantBase : ℝ) :=
    d.two_le_K.trans (Nat.le_ceil d.K)
  exact_mod_cast h

@[simp] theorem majorantProfile_zero {a : ℕ} (d : MStarData a) :
    d.majorantProfile 0 = 1 := by simp [majorantProfile]

@[simp] theorem majorantProfile_one {a : ℕ} (d : MStarData a) :
    d.majorantProfile 1 = d.majorantBase := by simp [majorantProfile]

theorem majorantProduct_eq_pow {a : ℕ} (d : MStarData a) (n : ℕ) :
    (d.majorantProduct n : ℝ) =
      (d.majorantBase : ℝ) ^ (∑ p ∈ n.factorization.support, n.factorization p) := by
  unfold majorantProduct
  rw [Nat.cast_prod]
  simp only [majorantProfile, Nat.cast_pow]
  exact prod_pow_eq_pow_sum _ _ _

/-- The original signed coefficients lie below an explicit positive majorant. -/
theorem majorantProduct_bound {a : ℕ} (d : MStarData a) (n : ℕ) :
    |(d.coeff n : ℝ)| ≤ d.C₀ * (d.majorantProduct n : ℝ) := by
  rw [majorantProduct_eq_pow]
  apply (d.exponential_bound n).trans
  apply mul_le_mul_of_nonneg_left _ d.C₀_pos.le
  exact pow_le_pow_left₀ (by linarith [d.two_le_K]) (Nat.le_ceil d.K) _

theorem majorantProduct_le_polynomial {a n : ℕ} (d : MStarData a) (hn : 0 < n) :
    d.majorantProduct n ≤ n ^ d.majorantBase := by
  unfold majorantProduct majorantProfile
  have hbase (p : ℕ) (hp : p ∈ n.factorization.support) :
      d.majorantBase ≤ p ^ d.majorantBase := by
    have hp' : Nat.Prime p := by
      rw [Nat.support_factorization] at hp
      exact (Nat.mem_primeFactors.mp hp).1
    exact (Nat.le_of_lt (Nat.lt_two_pow_self (n := d.majorantBase))).trans
      (Nat.pow_le_pow_left hp'.two_le _)
  have hfactor : (∏ p ∈ n.factorization.support, p ^ n.factorization p) = n := by
    simpa only [Finsupp.prod] using Nat.prod_factorization_pow_eq_self (Nat.ne_of_gt hn)
  calc
    _ ≤ ∏ p ∈ n.factorization.support, (p ^ d.majorantBase) ^ n.factorization p := by
      apply prod_le_prod₀ (fun _ _ => Nat.zero_le _)
      intro p hp
      exact Nat.pow_le_pow_left (hbase p hp) _
    _ = ∏ p ∈ n.factorization.support, (p ^ n.factorization p) ^ d.majorantBase := by
      apply prod_congr rfl
      intro p hp
      rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    _ = _ := by rw [prod_pow, hfactor]

theorem summable_majorantProduct {a B : ℕ} (d : MStarData a) (hB : 2 ≤ B) :
    Summable (fun n : ℕ => (d.majorantProduct n : ℝ) / (B : ℝ) ^ n) := by
  have hb : (1 : ℝ) < B := by exact_mod_cast (show 1 < B by omega)
  have hb0 : (0 : ℝ) < B := by linarith
  have hinv : ‖(B : ℝ)⁻¹‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hb0)]
    exact (inv_lt_one₀ hb0).mpr hb
  have hs := summable_pow_mul_geometric_of_norm_lt_one d.majorantBase hinv
  apply hs.of_norm_bounded_eventually_nat
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity :
    (0 : ℝ) ≤ (d.majorantProduct n : ℝ) / (B : ℝ) ^ n)]
  calc
    _ ≤ (n : ℝ) ^ d.majorantBase / (B : ℝ) ^ n :=
      div_le_div_of_nonneg_right (by exact_mod_cast d.majorantProduct_le_polynomial hn)
        (pow_nonneg hb0.le _)
    _ = _ := by rw [div_eq_mul_inv, inv_pow]

end MStarData

/-- The actual signed infinite remainder beyond the finite site cutoff. -/
def signedFarTail (B : ℕ) (g : ℕ → ℤ) (n J : ℕ) : ℝ :=
  ∑' q : ℕ, (g (n + J + q + 1) : ℝ) / (B : ℝ) ^ (J + q + 1)

/-- The actual absolute infinite remainder; every coefficient index is positive. -/
def absoluteFarTail (B : ℕ) (g : ℕ → ℤ) (n J : ℕ) : ℝ :=
  ∑' q : ℕ, |(g (n + J + q + 1) : ℝ)| / (B : ℝ) ^ (J + q + 1)

def MStarData.majorantFarTail {a : ℕ} (d : MStarData a) (B n J : ℕ) : ℝ :=
  ∑' q : ℕ, (d.majorantProduct (n + J + q + 1) : ℝ) / (B : ℝ) ^ (J + q + 1)

theorem absoluteFarTail_nonneg (B : ℕ) (g : ℕ → ℤ) (n J : ℕ) :
    0 ≤ absoluteFarTail B g n J :=
  tsum_nonneg (fun q => div_nonneg (abs_nonneg _) (pow_nonneg (Nat.cast_nonneg B) _))

private theorem abs_div_nat_pow (x : ℝ) (B j : ℕ) :
    |x / (B : ℝ) ^ j| = |x| / (B : ℝ) ^ j := by
  rw [abs_div, abs_of_nonneg (show (0 : ℝ) ≤ (B : ℝ) ^ j from
    pow_nonneg (Nat.cast_nonneg B) j)]

/-- Elementary geometric reindexing for the far-tail bound. -/
private theorem summable_shifted_tail {f : ℕ → ℝ} {b : ℝ} (hb : b ≠ 0)
    (hs : Summable (fun m : ℕ => f m / b ^ m)) (n J : ℕ) :
    Summable (fun q : ℕ => f (n + J + q + 1) / b ^ (J + q + 1)) := by
  have hh := ((summable_nat_add_iff (n + J + 1)).mpr hs).mul_left (b ^ n)
  apply hh.congr
  intro q
  rw [show q + (n + J + 1) = n + (J + q + 1) by omega, pow_add]
  simp only [Nat.add_assoc]
  field_simp

theorem summable_absoluteSeries {a B : ℕ} {g : ℕ → ℤ}
    (hB : 2 ≤ B) (hg : IsMStar a g) :
    Summable (fun m : ℕ => |(g m : ℝ)| / (B : ℝ) ^ m) := by
  obtain ⟨d, hd⟩ := hg
  have hs := (d.summable_majorantProduct hB).mul_left d.C₀
  apply hs.of_norm_bounded_eventually_nat
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
  rw [Real.norm_eq_abs, abs_of_nonneg (show
    (0 : ℝ) ≤ |(g m : ℝ)| / (B : ℝ) ^ m by positivity), hd m hm]
  calc
    _ ≤ (d.C₀ * (d.majorantProduct m : ℝ)) / (B : ℝ) ^ m :=
      div_le_div_of_nonneg_right (d.majorantProduct_bound m)
        (pow_nonneg (Nat.cast_nonneg B) m)
    _ = _ := by ring

theorem summable_absoluteFarTail_terms {a B : ℕ} {g : ℕ → ℤ}
    (hB : 2 ≤ B) (hg : IsMStar a g) (n J : ℕ) :
    Summable (fun q : ℕ => |(g (n + J + q + 1) : ℝ)| / (B : ℝ) ^ (J + q + 1)) :=
  summable_shifted_tail (by exact_mod_cast (show B ≠ 0 by omega))
    (summable_absoluteSeries hB hg) n J

theorem signedFarTail_eq_actual (B : ℕ) (g : ℕ → ℤ) (n J : ℕ) :
    signedFarTail B g n J = ∑' q : ℕ, siteTerm B g n (q + J + 1) := by
  unfold signedFarTail siteTerm
  apply tsum_congr
  intro q
  simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem seriesTail_eq_finite_add_signedFarTail {a B : ℕ} {g : ℕ → ℤ}
    (hB : 2 ≤ B) (hg : IsMStar a g) (n J : ℕ) :
    seriesTail B g n = (∑ j ∈ range J, siteTerm B g n (j + 1)) +
      signedFarTail B g n J := by
  rw [signedFarTail_eq_actual]
  exact seriesTail_split hB (summable_seriesTerms hB hg) n J

/-- Absolute convergence supplies the actual signed remainder estimate. -/
theorem abs_signedFarTail_le {a B : ℕ} {g : ℕ → ℤ}
    (hB : 2 ≤ B) (hg : IsMStar a g) (n J : ℕ) :
    |signedFarTail B g n J| ≤ absoluteFarTail B g n J := by
  have hs : Summable (fun q : ℕ =>
      ‖(g (n + J + q + 1) : ℝ) / (B : ℝ) ^ (J + q + 1)‖) := by
    simpa only [Real.norm_eq_abs, abs_div_nat_pow] using
      summable_absoluteFarTail_terms hB hg n J
  simpa only [signedFarTail, absoluteFarTail, Real.norm_eq_abs, abs_div_nat_pow]
    using norm_tsum_le_tsum_norm hs

/-- A proved comparison between literal summable tails, not a totalized-tsum assumption. -/
theorem absoluteFarTail_le_majorant {a B : ℕ} (d : MStarData a)
    {g : ℕ → ℤ} (hd : ∀ m : ℕ, 0 < m → g m = d.coeff m)
    (hB : 2 ≤ B) (n J : ℕ) :
    absoluteFarTail B g n J ≤ d.C₀ * d.majorantFarTail B n J := by
  have hb : (B : ℝ) ≠ 0 := by exact_mod_cast (show B ≠ 0 by omega)
  have hsm := summable_shifted_tail hb (d.summable_majorantProduct hB) n J
  have hsg := summable_absoluteFarTail_terms hB (show IsMStar a g from ⟨d, hd⟩) n J
  unfold absoluteFarTail MStarData.majorantFarTail
  rw [← tsum_mul_left]
  apply hsg.tsum_le_tsum _ (hsm.mul_left d.C₀)
  intro q
  have hcoeff : |(g (n + J + q + 1) : ℝ)| ≤
      d.C₀ * (d.majorantProduct (n + J + q + 1) : ℝ) := by
    rw [hd _ (by omega)]
    exact d.majorantProduct_bound _
  calc
    _ ≤ (d.C₀ * (d.majorantProduct (n + J + q + 1) : ℝ)) /
        (B : ℝ) ^ (J + q + 1) :=
      div_le_div_of_nonneg_right hcoeff (pow_nonneg (Nat.cast_nonneg B) _)
    _ = _ := by ring

#print axioms MStarData.majorantProduct_bound
#print axioms MStarData.summable_majorantProduct
#print axioms abs_signedFarTail_le
#print axioms absoluteFarTail_le_majorant

end LambertDigits.Resonance.ZeroBlocks
