import LambertDigits.Profiles.Adaptive.ProfileCentering
import LambertDigits.Foundations.Canonical.Foundations_Entropy.ExampleArithmeticAssembly

/-! # Actual weighted profile means and tails
Selective profile-independent proofs; the square-root-window class is unchanged.
-/
noncomputable section
open Filter Finset Real
open scoped Classical Topology BigOperators
namespace LambertDigits.Profiles.Adaptive.PositiveTail
open LambertDigits.Averages
set_option backward.isDefEq.respectTransparency false
/-- Paper: prop:positive (Proposition F.32), the actual weighted factor-count mean.
-/
theorem factorCountMeanFromPointMasses {ι : Type*}
    (S : Sample ι) (m : ι → ℕ) {f : ℕ → ℕ} (hf : IsFactorCount f)
    {Y : ℝ} (hY : 1 ≤ Y)
    (hm : ∀ i ∈ S.s, 1 ≤ m i ∧ (m i : ℝ) ≤ 5 * Y)
    (hmass : ∀ n : ℕ, S.law m n ≤ 2 / Y) :
    S.mean (fun i => (2 : ℝ) ^ f (m i)) ≤
      10 * factorCountMeanConstant * (log (10 * Y)) ^ 2 := by
  let X : ℕ := ⌊5 * Y⌋₊
  have hY0 : 0 < Y := by linarith
  have hX1 : 1 ≤ X := Nat.le_floor (by
    norm_num only [Nat.cast_one]
    linarith)
  have hX0 : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have hXup : (X : ℝ) ≤ 5 * Y := Nat.floor_le (by positivity)
  have hsub : S.s.image m ⊆ Ioc 0 X := by
    intro n hn
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hn
    exact mem_Ioc.mpr ⟨by have := (hm i hi).1; omega, Nat.le_floor (hm i hi).2⟩
  have hlog0 : 0 ≤ log (2 * (X : ℝ)) := log_nonneg (by
    have : (1 : ℝ) ≤ X := by exact_mod_cast hX1
    linarith)
  have hlog : log (2 * (X : ℝ)) ≤ log (10 * Y) :=
    log_le_log (by positivity) (by linarith)
  have hlogsq : (log (2 * (X : ℝ))) ^ 2 ≤ (log (10 * Y)) ^ 2 :=
    pow_le_pow_left₀ hlog0 hlog 2
  have hratio : 2 * (X : ℝ) / Y ≤ 10 :=
    (div_le_iff₀ hY0).mpr (by linarith)
  have hcoef : (2 / Y) * (factorCountMeanConstant * (X : ℝ)) ≤
      10 * factorCountMeanConstant := by
    calc
      _ = factorCountMeanConstant * (2 * (X : ℝ) / Y) := by ring
      _ ≤ factorCountMeanConstant * 10 :=
        mul_le_mul_of_nonneg_left hratio factorCountMeanConstantPos.le
      _ = _ := by ring
  calc
    _ = ∑ n ∈ S.s.image m, S.law m n * (2 : ℝ) ^ f n :=
      (S.sum_law_mul m (fun n => (2 : ℝ) ^ f n)).symm
    _ ≤ ∑ n ∈ Ioc 0 X, S.law m n * (2 : ℝ) ^ f n :=
      sum_le_sum_of_subset_of_nonneg hsub
        (fun n _ _ => mul_nonneg (S.law_nonneg m n) (by positivity))
    _ ≤ ∑ n ∈ Ioc 0 X, (2 / Y) * (2 : ℝ) ^ f n :=
      sum_le_sum (fun n _ => mul_le_mul_of_nonneg_right (hmass n) (by positivity))
    _ = (2 / Y) * ∑ n ∈ Ioc 0 X, (2 : ℝ) ^ f n := (mul_sum _ _ _).symm
    _ ≤ (2 / Y) *
        (factorCountMeanConstant * (X : ℝ) * (log (2 * (X : ℝ))) ^ 2) :=
      mul_le_mul_of_nonneg_left (hf.prefixExponentialMomentBound X hX1) (by positivity)
    _ = ((2 / Y) * (factorCountMeanConstant * (X : ℝ))) *
        (log (2 * (X : ℝ))) ^ 2 := by ring
    _ ≤ 10 * factorCountMeanConstant * (log (10 * Y)) ^ 2 :=
      mul_le_mul hcoef hlogsq (sq_nonneg _)
        (mul_nonneg (by norm_num) factorCountMeanConstantPos.le)

/-- Paper: prop:positive (Proposition F.32).
Lemma(d) as a finite absolute-expectation bound with explicit
constant 10*Cpsi*Caktiv and the actual given point mass.
-/
theorem profileMeanFromPointMasses {ι : Type*}
    (S : Sample ι) (m : ι → ℕ) {f : ℕ → ℕ} (hf : IsFactorCount f)
    {ψ : ℕ → ℤ} {Cψ : ℝ} (hCψ : 0 ≤ Cψ)
    (hψ : ∀ h : ℕ, |(ψ h : ℝ)| ≤ Cψ * (2 : ℝ) ^ h)
    {Y : ℝ} (hY : 1 ≤ Y)
    (hm : ∀ i ∈ S.s, 1 ≤ m i ∧ (m i : ℝ) ≤ 5 * Y)
    (hmass : ∀ n : ℕ, S.law m n ≤ 2 / Y) :
    S.mean (fun i => |(ψ (f (m i)) : ℝ)|) ≤
      (10 * Cψ * factorCountMeanConstant) * (log (10 * Y)) ^ 2 := by
  calc
    _ ≤ S.mean (fun i => Cψ * (2 : ℝ) ^ f (m i)) :=
      S.mean_mono (fun i _ => hψ (f (m i)))
    _ = Cψ * S.mean (fun i => (2 : ℝ) ^ f (m i)) := S.mean_const_mul _ _
    _ ≤ Cψ * (10 * factorCountMeanConstant * (log (10 * Y)) ^ 2) :=
      mul_le_mul_of_nonneg_left (factorCountMeanFromPointMasses S m hf hY hm hmass) hCψ
    _ = _ := by ring

/-- Paper: prop:positive (Proposition F.32).
The shift m+j read in the paper is treated as a single observable;
no uniform distribution of m or m+j is assumed.
-/
theorem shiftedProfileMean {ι : Type*}
    (S : Sample ι) (m : ι → ℕ) (j : ℕ) {f : ℕ → ℕ} (hf : IsFactorCount f)
    {ψ : ℕ → ℤ} {Cψ : ℝ} (hCψ : 0 ≤ Cψ)
    (hψ : ∀ h : ℕ, |(ψ h : ℝ)| ≤ Cψ * (2 : ℝ) ^ h)
    {Y : ℝ} (hY : 1 ≤ Y)
    (hm : ∀ i ∈ S.s, 1 ≤ m i + j ∧ ((m i + j : ℕ) : ℝ) ≤ 5 * Y)
    (hmass : ∀ n : ℕ, S.law (fun i => m i + j) n ≤ 2 / Y) :
    S.mean (fun i => |(ψ (f (m i + j)) : ℝ)|) ≤
      (10 * Cψ * factorCountMeanConstant) * (log (10 * Y)) ^ 2 :=
  profileMeanFromPointMasses S (fun i => m i + j) hf hCψ hψ hY hm hmass

/-- Paper: prop:positive (Proposition F.32).
Connection to the integer-ceiling reading of the actual AP mixture.
NatAbs is injective on the positive support, so point masses are
transferred exactly without an extra factor of two.
-/
theorem integerReadProfileMean {ι : Type*}
    (S : Sample ι) (m : ι → ℤ) {f : ℕ → ℕ} (hf : IsFactorCount f)
    {ψ : ℕ → ℤ} {Cψ : ℝ} (hCψ : 0 ≤ Cψ)
    (hψ : ∀ h : ℕ, |(ψ h : ℝ)| ≤ Cψ * (2 : ℝ) ^ h)
    {Y : ℝ} (hY : 1 ≤ Y)
    (hm : ∀ i ∈ S.s, 1 ≤ m i ∧ (m i : ℝ) ≤ 5 * Y)
    (hmass : ∀ n : ℤ, S.law m n ≤ 2 / Y) :
    S.mean (fun i => |(ψ (f (m i).natAbs) : ℝ)|) ≤
      (10 * Cψ * factorCountMeanConstant) * (log (10 * Y)) ^ 2 := by
  apply profileMeanFromPointMasses S (fun i => (m i).natAbs) hf hCψ hψ hY
  · intro i hi
    have hmpos : 0 < m i := by have := (hm i hi).1; omega
    have hcast : ((m i).natAbs : ℤ) = m i := Int.natAbs_of_nonneg hmpos.le
    have hreal : ((m i).natAbs : ℝ) = (m i : ℝ) := by
      simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z : ℝ)) hcast
    refine ⟨by have := Int.natAbs_pos.mpr hmpos.ne'; omega, ?_⟩
    rw [hreal]
    exact (hm i hi).2
  · intro n
    have hlaw : S.law (fun i => (m i).natAbs) n = S.law m (n : ℤ) := by
      unfold Sample.law
      congr 1
      apply filter_congr
      intro i hi
      have hm0 : 0 ≤ m i := by have := (hm i hi).1; omega
      have hcast : ((m i).natAbs : ℤ) = m i := Int.natAbs_of_nonneg hm0
      constructor
      · intro heq
        exact hcast.symm.trans (congrArg (fun k : ℕ => (k : ℤ)) heq)
      · intro heq
        change (m i).natAbs = n
        rw [heq, Int.natAbs_natCast]
    rw [hlaw]
    exact hmass (n : ℤ)

end LambertDigits.Profiles.Adaptive.PositiveTail
#print axioms LambertDigits.Profiles.Adaptive.PositiveTail.factorCountMeanFromPointMasses
#print axioms LambertDigits.Profiles.Adaptive.PositiveTail.profileMeanFromPointMasses
#print axioms LambertDigits.Profiles.Adaptive.PositiveTail.shiftedProfileMean
#print axioms LambertDigits.Profiles.Adaptive.PositiveTail.integerReadProfileMean
