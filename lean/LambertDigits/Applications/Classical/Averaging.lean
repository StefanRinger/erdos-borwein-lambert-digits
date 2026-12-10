import LambertDigits.Applications.Classical.PeriodicMean

/-!
# The joint averaging (9.2)

The sharp periodic limiting mean is at most `1/a`. For dominated
convergence with fixed Q, the existing uniform bound `4Q/a` suffices.
This coarser domination constant does not replace the sharp limiting
bound independent of Q.
-/

noncomputable section
open Filter Finset
open scoped BigOperators Topology Classical

namespace LambertDigits.Applications.Classical

/-- Truncating the coefficients: this small adapter uses the already
built Lambert remainder `lambertDelta` without the large additive main theorem. -/
def coefficientTail (c : ℕ → ℤ) (k a : ℕ) : ℤ :=
  if k < a then c a else 0

/-- The actual reciprocal remainder mass eta_k, adapted to the existing budget. -/
def thinTailMass (c : ℕ → ℤ) (k : ℕ) : ℝ :=
  LambertDigits.Averages.lambertDelta c k / 4

theorem IsThin.coefficientTail {c : ℕ → ℤ} (hc : IsThin c) (k : ℕ) :
    IsThin (coefficientTail c k) := by
  change Summable (fun a : ℕ => |(LambertDigits.Applications.Classical.coefficientTail c k a : ℝ)| / a)
  apply hc.of_nonneg_of_le (fun _ => by positivity)
  intro a
  by_cases ha : k < a
  · simp [LambertDigits.Applications.Classical.coefficientTail, ha]
  · simp only [LambertDigits.Applications.Classical.coefficientTail, if_neg ha, Int.cast_zero, abs_zero, zero_div]
    positivity

theorem coefficientTail_mass (c : ℕ → ℤ) (k : ℕ) :
    (∑' a : ℕ, |(coefficientTail c k a : ℝ)| / a) = thinTailMass c k := by
  have heq (a : ℕ) : |(coefficientTail c k a : ℝ)| / a =
      if k < a then |(c a : ℝ)| / a else 0 := by
    by_cases ha : k < a <;> simp [coefficientTail, ha]
  simp only [heq, thinTailMass, LambertDigits.Averages.lambertDelta]
  ring

theorem thinTailMass_tendsto {c : ℕ → ℤ} (hc : IsThin c) :
    Tendsto (thinTailMass c) atTop (𝓝 0) := by
  change Tendsto (fun k => LambertDigits.Averages.lambertDelta c k / 4) atTop (𝓝 0)
  simpa only [zero_div] using
    (LambertDigits.Averages.tendsto_lambertDelta hc).div_const 4

/-- The existing orbit remainder dominates the new shift remainders
even after restriction to a positive arithmetic subsequence. -/
theorem sum_displacementKernel_multiples_le {B Q a T : ℕ}
    (hB : 2 ≤ B) (hQ : 1 ≤ Q) (ha : 1 ≤ a) (hT : 1 ≤ T) :
    (∑ t ∈ range T, displacementKernel B (Q * (t + 1)) a) ≤
      4 * (Q * T : ℕ) / (a : ℝ) := by
  let s := (range T).image (fun t => Q * (t + 1))
  have hi : ∀ t ∈ range T, ∀ u ∈ range T,
      Q * (t + 1) = Q * (u + 1) → t = u := by
    intro t _ u _ h
    have := Nat.eq_of_mul_eq_mul_left (show 0 < Q by omega) h
    omega
  have hs : s ⊆ Icc 1 (Q * T) := by
    intro n hn
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hn
    have htT : t + 1 ≤ T := by have := mem_range.mp ht; omega
    refine mem_Icc.mpr ⟨?_, Nat.mul_le_mul_left Q htT⟩
    exact Nat.mul_pos (by omega) (by omega)
  calc
    _ ≤ ∑ t ∈ range T, LambertDigits.Averages.orbRem B a (Q * (t + 1)) :=
      sum_le_sum (fun t _ => displacementKernel_le_orbRem hB _ _)
    _ = ∑ n ∈ s, LambertDigits.Averages.orbRem B a n := by
      exact (sum_image hi).symm
    _ ≤ ∑ n ∈ Icc 1 (Q * T), LambertDigits.Averages.orbRem B a n :=
      sum_le_sum_of_subset_of_nonneg hs
        (fun n _ _ => LambertDigits.Averages.orbRem_nonneg hB ha n)
    _ ≤ _ := LambertDigits.Averages.sum_orbRem_le hB ha (Nat.mul_pos hQ hT)

theorem displacementKernel_cesaro_bound {B Q a T : ℕ}
    (hB : 2 ≤ B) (hQ : 1 ≤ Q) (hT : 1 ≤ T) :
    (∑ t ∈ range T, displacementKernel B (Q * (t + 1)) a) / (T : ℝ) ≤
      4 * (Q : ℝ) / (a : ℝ) := by
  by_cases ha : a = 0
  · simp [ha]
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  apply (div_le_iff₀ hTr).mpr
  have h := sum_displacementKernel_multiples_le hB hQ (by omega : 1 ≤ a) hT
  calc
    _ ≤ 4 * (Q * T : ℕ) / (a : ℝ) := h
    _ = _ := by push_cast; ring

/-- The genuine weighted mean has a limit bounded by the reciprocal mass. -/
theorem thin_majorant_cesaro {B Q : ℕ} (hB : 2 ≤ B) (hQ : 1 ≤ Q)
    {c : ℕ → ℤ} (hc : IsThin c) :
    ∃ L : ℝ, 0 ≤ L ∧ L ≤ (∑' a : ℕ, |(c a : ℝ)| / a) ∧
      Tendsto (fun T : ℕ =>
        (∑ t ∈ range T, thinMajorant B c (Q * (t + 1))) / (T : ℝ))
        atTop (𝓝 L) := by
  let F : ℕ → ℕ → ℝ := fun T a =>
    |(c a : ℝ)| *
      ((∑ t ∈ range T, displacementKernel B (Q * (t + 1)) a) / (T : ℝ))
  let g : ℕ → ℝ := fun a => |(c a : ℝ)| * displacementMean B Q a
  have hg0 (a : ℕ) : 0 ≤ g a :=
    mul_nonneg (abs_nonneg _) (displacementMean_nonneg hB Q a)
  have hgb (a : ℕ) : g a ≤ |(c a : ℝ)| / a := by
    calc
      _ ≤ |(c a : ℝ)| * (1 / (a : ℝ)) :=
        mul_le_mul_of_nonneg_left (displacementMean_le_reciprocal_all hB hQ a)
          (abs_nonneg _)
      _ = _ := by ring
  have hg : Summable g := hc.of_nonneg_of_le hg0 hgb
  have hlim (a : ℕ) : Tendsto (fun T => F T a) atTop (𝓝 (g a)) :=
    (displacementKernel_cesaro_succ_all hB hQ a).const_mul |(c a : ℝ)|
  have hbound : ∀ᶠ T : ℕ in atTop, ∀ a : ℕ,
      ‖F T a‖ ≤ (4 * (Q : ℝ)) * (|(c a : ℝ)| / a) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with T hT a
    have hF : 0 ≤ F T a := by
      apply mul_nonneg (abs_nonneg _)
      exact div_nonneg (sum_nonneg (fun t _ => displacementKernel_nonneg hB _ _))
        (Nat.cast_nonneg T)
    rw [Real.norm_eq_abs, abs_of_nonneg hF]
    calc
      F T a ≤ |(c a : ℝ)| * (4 * (Q : ℝ) / (a : ℝ)) :=
        mul_le_mul_of_nonneg_left (displacementKernel_cesaro_bound hB hQ hT)
          (abs_nonneg _)
      _ = _ := by ring
  have hconv := tendsto_tsum_of_dominated_convergence
    (hc.mul_left (4 * (Q : ℝ))) hlim hbound
  have heq (T : ℕ) : (∑' a : ℕ, F T a) =
      (∑ t ∈ range T, thinMajorant B c (Q * (t + 1))) / (T : ℝ) := by
    simp only [F, ← mul_div_assoc, Finset.mul_sum]
    rw [tsum_div_const,
      Summable.tsum_finsetSum (fun t _ => summable_thinMajorant hB hc (Q * (t + 1)))]
    rfl
  refine ⟨∑' a : ℕ, g a, tsum_nonneg hg0,
    hg.tsum_le_tsum hgb hc, ?_⟩
  exact hconv.congr (fun T => heq T)

/-- A common multiple kills the complete finite coefficient prefix. -/
theorem thinMajorant_eq_tail {B Q k : ℕ} (c : ℕ → ℤ)
    (hdiv : ∀ a : ℕ, 1 ≤ a → a ≤ k → a ∣ Q) (t : ℕ) :
    thinMajorant B c (Q * t) =
      thinMajorant B (coefficientTail c k) (Q * t) := by
  apply tsum_congr
  intro a
  by_cases hk : k < a
  · simp [coefficientTail, hk]
  · by_cases ha : a = 0
    · simp [ha]
    · have hd : a ∣ Q * t := (hdiv a (by omega) (by omega)).mul_right t
      simp [displacementKernel_eq_zero_of_dvd B hd]

/-- Equation (9.2), with any common multiple Q of 1,...,k.
This includes the paper's least common multiple and the convenient factorial. -/
theorem thin_majorant_tail_cesaro {B Q k : ℕ} (hB : 2 ≤ B) (hQ : 1 ≤ Q)
    {c : ℕ → ℤ} (hc : IsThin c)
    (hdiv : ∀ a : ℕ, 1 ≤ a → a ≤ k → a ∣ Q) :
    ∃ L : ℝ, 0 ≤ L ∧
      L ≤ thinTailMass c k ∧
      Tendsto (fun T : ℕ =>
        (∑ t ∈ range T, thinMajorant B c (Q * (t + 1))) / (T : ℝ))
        atTop (𝓝 L) := by
  obtain ⟨L, hL0, hL, hlim⟩ := thin_majorant_cesaro hB hQ
    (hc.coefficientTail k)
  refine ⟨L, hL0, by simpa only [coefficientTail_mass] using hL, ?_⟩
  simpa only [thinMajorant_eq_tail c hdiv] using hlim

end LambertDigits.Applications.Classical
