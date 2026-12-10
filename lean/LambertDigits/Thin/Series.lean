import LambertDigits.Thin.Foundations
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Lambert.DivisorTransform

/-!
# The full window identity (9.1)

The existing Lambert rearrangement starting at index two is supplemented
by the already proved geometric contribution at one. The actual shift
is then identified with the full arithmetic window. In particular,
N = 0 and the coefficient c₁ are retained.
-/

noncomputable section
open Filter Finset
open scoped BigOperators Topology Classical

namespace LambertDigits.Thin
open LambertDigits.Applications.Classical LambertDigits.Averages

/-- The window F_N=x+D_N, in the existing positive-index convention. -/
def windowSeries (B : ℕ) (c : ℕ → ℤ) (N : ℕ) : ℝ :=
  arithmeticTail B (LambertDigits.Pisot.Geometry.fullDivisorSum c) N

theorem summable_fullDivisorSeries {B : ℕ} (hB : 2 ≤ B)
    {c : ℕ → ℤ} (hc : IsThin c) :
    Summable (fun n : ℕ => (LambertDigits.Pisot.Geometry.fullDivisorSum c (n + 1) : ℝ) /
      (B : ℝ) ^ (n + 1)) := by
  have hs := summable_lambertDivisorTerm hB (summable_lambertTerm hB hc).norm
  have hdiv : Summable (fun n : ℕ => (lambertDivisorSum c (n + 1) : ℝ) /
      (B : ℝ) ^ (n + 1)) :=
    hs.prod_symm.prod.congr (tsum_lambertDivisorTerm_column B c)
  have hconst : Summable (fun n : ℕ => (c 1 : ℝ) / (B : ℝ) ^ (n + 1)) := by
    simpa only [mul_one_div] using (summable_one_div_base_pow hB).mul_left (c 1 : ℝ)
  apply (hconst.add hdiv).congr
  intro n
  rw [LambertDigits.Pisot.Geometry.fullDivisorSum_eq_c1_add_lambertDivisorSum c (by omega), Int.cast_add,
    add_div]

/-- The full Lambert identity as an adapter of the existing results. -/
theorem fullDivisorSeries_eq_lambertSeries {B : ℕ} (hB : 2 ≤ B)
    {c : ℕ → ℤ} (hc : IsThin c) :
    additiveSeries B (LambertDigits.Pisot.Geometry.fullDivisorSum c) = lambertSeries B c := by
  have hs := summable_lambertDivisorTerm hB (summable_lambertTerm hB hc).norm
  have hdiv : Summable (fun n : ℕ => (lambertDivisorSum c (n + 1) : ℝ) /
      (B : ℝ) ^ (n + 1)) :=
    hs.prod_symm.prod.congr (tsum_lambertDivisorTerm_column B c)
  have hconst : Summable (fun n : ℕ => (c 1 : ℝ) / (B : ℝ) ^ (n + 1)) := by
    simpa only [mul_one_div] using (summable_one_div_base_pow hB).mul_left (c 1 : ℝ)
  calc
    _ = ∑' n : ℕ, ((c 1 : ℝ) / (B : ℝ) ^ (n + 1) +
        (lambertDivisorSum c (n + 1) : ℝ) / (B : ℝ) ^ (n + 1)) := by
      apply tsum_congr
      intro n
      rw [LambertDigits.Pisot.Geometry.fullDivisorSum_eq_c1_add_lambertDivisorSum c (by omega), Int.cast_add,
        add_div]
    _ = (c 1 : ℝ) / ((B : ℝ) - 1) + lambert B c := by
      have hcv : (∑' n : ℕ, (c 1 : ℝ) / (B : ℝ) ^ (n + 1)) =
          (c 1 : ℝ) / ((B : ℝ) - 1) := by
        have hg := (summable_one_div_base_pow hB).hasSum
        rw [tsum_one_div_base_pow hB] at hg
        simpa only [mul_one_div] using (hg.mul_left (c 1 : ℝ)).tsum_eq
      rw [hconst.tsum_add hdiv, hcv]
      congr 1
      exact (lambert_eq_additiveSeries_divisorSum hB (summable_lambertTerm hB hc).norm).symm
    _ = _ := (lambertSeries_eq_one_add_lambert hB hc).symm

theorem summable_windowSeries {B : ℕ} (hB : 2 ≤ B)
    {c : ℕ → ℤ} (hc : IsThin c) (N : ℕ) :
    Summable (fun i : ℕ => (LambertDigits.Pisot.Geometry.fullDivisorSum c (N + i + 1) : ℝ) /
      (B : ℝ) ^ (i + 1)) :=
  summable_arithmeticTail_of_summable (by omega) (summable_fullDivisorSeries hB hc) N

/-- The existing finite integer prefix is retained under every shift. -/
theorem pow_mul_lambertSeries_eq_prefix_add_window {B : ℕ} (hB : 2 ≤ B)
    {c : ℕ → ℤ} (hc : IsThin c) (N : ℕ) :
    (B : ℝ) ^ N * lambertSeries B c =
      (arithmeticPrefix B (LambertDigits.Pisot.Geometry.fullDivisorSum c) N : ℝ) + windowSeries B c N := by
  rw [← fullDivisorSeries_eq_lambertSeries hB hc]
  exact pow_mul_additiveSeries_eq_prefix_add_tail (by omega)
    (summable_fullDivisorSeries hB hc) N

/-- Integrality of q times the window in (9.6), for every rational representation r/q. -/
theorem rational_windowSeries_integer {B q : ℕ} (hB : 2 ≤ B) (hq : 1 ≤ q)
    {c : ℕ → ℤ} (hc : IsThin c) (r : ℤ)
    (hx : lambertSeries B c = (r : ℝ) / (q : ℝ)) (N : ℕ) :
    ∃ z : ℤ, (q : ℝ) * windowSeries B c N = (z : ℝ) := by
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have h := pow_mul_lambertSeries_eq_prefix_add_window hB hc N
  refine ⟨(B : ℤ) ^ N * r - (q : ℤ) * arithmeticPrefix B (LambertDigits.Pisot.Geometry.fullDivisorSum c) N, ?_⟩
  rw [hx] at h
  push_cast
  have h' := congrArg (fun y : ℝ => (q : ℝ) * y) h
  field_simp at h'
  nlinarith [h']

/-- The elementary recursion of the individual periodic orbit remainder. -/
theorem orbRem_succ {B : ℕ} (hB : 2 ≤ B) (a N : ℕ) :
    orbRem B a (N + 1) = (B : ℝ) * orbRem B a N -
      (if a ∣ N + 1 then (1 : ℝ) else 0) := by
  by_cases ha0 : a = 0
  · simp [ha0, orbRem]
  have ha : 0 < a := Nat.pos_of_ne_zero ha0
  have hr : N % a < a := Nat.mod_lt N ha
  have hmod : (N + 1) % a = (N % a + 1) % a := by
    simp only [Nat.add_mod, Nat.mod_mod]
  have heq : a ∣ N + 1 ↔ N % a + 1 = a := by
    rw [Nat.dvd_iff_mod_eq_zero, hmod]
    constructor
    · intro h
      by_contra hne
      have hlt : N % a + 1 < a := by omega
      rw [Nat.mod_eq_of_lt hlt] at h
      omega
    · intro h
      rw [h, Nat.mod_self]
  have hD : (B : ℝ) ^ a - 1 ≠ 0 := (lambert_denominator_pos hB ha).ne'
  unfold orbRem
  rw [hmod]
  by_cases h : N % a + 1 = a
  · rw [if_pos (heq.mpr h), h, Nat.mod_self, pow_zero]
    apply (div_eq_iff hD).mpr
    have hp : (B : ℝ) ^ a = (B : ℝ) ^ (N % a) * B := by
      calc
        _ = (B : ℝ) ^ (N % a + 1) := congrArg (fun k : ℕ => (B : ℝ) ^ k) h.symm
        _ = _ := pow_succ _ _
    field_simp
    nlinarith [hp]
  · rw [if_neg (fun hd => h (heq.mp hd)), Nat.mod_eq_of_lt (by omega), pow_succ]
    ring

theorem summable_coefficient_orbRem {B : ℕ} (hB : 2 ≤ B)
    {c : ℕ → ℤ} (hc : IsThin c) (N : ℕ) :
    Summable (fun a : ℕ => (c a : ℝ) * orbRem B a N) := by
  apply ((summable_thinDisplacement hB hc N).add (summable_lambertSeries hB hc)).congr
  intro a
  rw [displacementKernel_eq_orbRem_sub]
  ring

theorem tsum_coefficient_orbRem {B : ℕ} (hB : 2 ≤ B)
    {c : ℕ → ℤ} (hc : IsThin c) (N : ℕ) :
    (∑' a : ℕ, (c a : ℝ) * orbRem B a N) =
      lambertSeries B c + thinDisplacement B c N := by
  have h := (summable_thinDisplacement hB hc N).tsum_add (summable_lambertSeries hB hc)
  rw [add_comm (lambertSeries B c)]
  change _ = (∑' a : ℕ, (c a : ℝ) * displacementKernel B N a) +
    ∑' a : ℕ, (c a : ℝ) / ((B : ℝ) ^ a - 1)
  rw [← h]
  apply tsum_congr
  intro a
  rw [displacementKernel_eq_orbRem_sub]
  ring

theorem displacement_recurrence {B : ℕ} (hB : 2 ≤ B)
    {c : ℕ → ℤ} (hc : IsThin c) (N : ℕ) :
    lambertSeries B c + thinDisplacement B c (N + 1) =
      (B : ℝ) * (lambertSeries B c + thinDisplacement B c N) -
        (LambertDigits.Pisot.Geometry.fullDivisorSum c (N + 1) : ℝ) := by
  let f : ℕ → ℝ := fun a => if a ∣ N + 1 then (c a : ℝ) else 0
  have hzero : ∀ a ∉ (N + 1).divisors, f a = 0 := by
    intro a ha
    have hd : ¬ a ∣ N + 1 := by
      intro hd
      exact ha (Nat.mem_divisors.mpr ⟨hd, by omega⟩)
    simp [f, hd]
  have hsf : Summable f := summable_of_ne_finset_zero hzero
  have hsum : (∑' a : ℕ, f a) = (LambertDigits.Pisot.Geometry.fullDivisorSum c (N + 1) : ℝ) := by
    rw [tsum_eq_sum hzero]
    simp only [LambertDigits.Pisot.Geometry.fullDivisorSum, Int.cast_sum]
    exact sum_congr rfl (fun a ha => by simp [f, Nat.dvd_of_mem_divisors ha])
  rw [← tsum_coefficient_orbRem hB hc (N + 1), ← tsum_coefficient_orbRem hB hc N,
    ← hsum, ← tsum_mul_left, ← ((summable_coefficient_orbRem hB hc N).mul_left (B : ℝ)).tsum_sub hsf]
  apply tsum_congr
  intro a
  rw [orbRem_succ hB]
  by_cases ha : a ∣ N + 1 <;> simp [f, ha] <;> ring

theorem windowSeries_recurrence {B : ℕ} (hB : 2 ≤ B)
    {c : ℕ → ℤ} (hc : IsThin c) (N : ℕ) :
    windowSeries B c (N + 1) = (B : ℝ) * windowSeries B c N -
      (LambertDigits.Pisot.Geometry.fullDivisorSum c (N + 1) : ℝ) := by
  have hb0 : (B : ℝ) ≠ 0 := by exact_mod_cast (by omega : B ≠ 0)
  have h := (summable_windowSeries hB hc N).tsum_eq_zero_add
  have htail : (∑' b : ℕ, (LambertDigits.Pisot.Geometry.fullDivisorSum c (N + (b + 1) + 1) : ℝ) /
      (B : ℝ) ^ (b + 1 + 1)) = windowSeries B c (N + 1) / B := by
    rw [windowSeries, arithmeticTail, ← tsum_div_const]
    apply tsum_congr
    intro b
    rw [show N + (b + 1) + 1 = N + 1 + b + 1 by omega, pow_succ, div_mul_eq_div_div]
  simp only [Nat.add_zero, zero_add, pow_one] at h
  rw [htail] at h
  change windowSeries B c N = _ at h
  field_simp at h
  nlinarith [h]

/-- The exact new representation of D_N in (9.1), for all N ≥ 0. -/
theorem thinDisplacement_eq_window_sub {B : ℕ} (hB : 2 ≤ B)
    {c : ℕ → ℤ} (hc : IsThin c) (N : ℕ) :
    thinDisplacement B c N = windowSeries B c N - lambertSeries B c := by
  have h : ∀ N : ℕ, windowSeries B c N = lambertSeries B c + thinDisplacement B c N := by
    intro N
    induction N with
    | zero =>
      simpa only [windowSeries, arithmeticTail, additiveSeries, Nat.zero_add,
        thinDisplacement_time_zero, add_zero] using fullDivisorSeries_eq_lambertSeries hB hc
    | succ N ih =>
      rw [windowSeries_recurrence hB hc, ih, ← displacement_recurrence hB hc]
  linarith [h N]

/-- Equation (9.1) with the full window series.
-/
theorem thin_displacement_window_integer {B : ℕ} (hB : 2 ≤ B)
    {c : ℕ → ℤ} (hc : IsThin c) (N : ℕ) :
    ∃ z : ℤ, ((B : ℝ) ^ N - 1) * lambertSeries B c -
      (windowSeries B c N - lambertSeries B c) = (z : ℝ) := by
  rw [← thinDisplacement_eq_window_sub hB hc]
  exact thin_displacement_integer hB hc N

end LambertDigits.Thin
