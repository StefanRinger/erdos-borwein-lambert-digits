import LambertDigits.Applications.Classical.Definitions

/-! # The common algebraic core of Proposition

The full Lambert series, its absolute convergence, and congruence (9.1).
The integer error uses the existing finite quotients `orbInt`. In
particular, the coefficient at `a = 1` is retained.
-/

noncomputable section
open Filter Finset
open scoped BigOperators Topology

namespace LambertDigits.Applications.Classical

theorem lambert_denominator_nonneg {B : ℕ} (hB : 2 ≤ B) (a : ℕ) :
    0 ≤ (B : ℝ) ^ a - 1 :=
  (Nat.cast_nonneg a).trans (LambertDigits.Averages.natCast_le_pow_sub_one hB a)

theorem lambert_denominator_pos {B a : ℕ} (hB : 2 ≤ B) (ha : 0 < a) :
    0 < (B : ℝ) ^ a - 1 :=
  LambertDigits.Averages.pow_sub_one_pos hB ha

/-- Absolute convergence retains the divisor-one term. -/
theorem abs_lambertSeries_term_le {B : ℕ} (hB : 2 ≤ B) (c : ℕ → ℤ) (a : ℕ) :
    |(c a : ℝ) / ((B : ℝ) ^ a - 1)| ≤ |(c a : ℝ)| / a := by
  by_cases ha : a = 0
  · simp [ha]
  · rw [abs_div, abs_of_nonneg (lambert_denominator_nonneg hB a)]
    exact div_le_div_of_nonneg_left (abs_nonneg _)
      (Nat.cast_pos.mpr (Nat.pos_of_ne_zero ha))
      (LambertDigits.Averages.natCast_le_pow_sub_one hB a)

theorem summable_lambertSeries {B : ℕ} (hB : 2 ≤ B) {c : ℕ → ℤ} (hc : IsThin c) :
    Summable (fun a : ℕ => (c a : ℝ) / ((B : ℝ) ^ a - 1)) := by
  apply hc.of_norm_bounded
  intro a
  simpa only [Real.norm_eq_abs] using abs_lambertSeries_term_le hB c a

theorem summable_abs_lambertSeries {B : ℕ} (hB : 2 ≤ B) {c : ℕ → ℤ}
    (hc : IsThin c) :
    Summable (fun a : ℕ => |(c a : ℝ)| / ((B : ℝ) ^ a - 1)) := by
  simpa only [Real.norm_eq_abs, abs_div,
    abs_of_nonneg (lambert_denominator_nonneg hB _)]
    using (summable_lambertSeries hB hc).norm

@[simp] theorem displacementKernel_index_zero (B N : ℕ) :
    displacementKernel B N 0 = 0 := by
  simp [displacementKernel]

@[simp] theorem displacementKernel_time_zero (B a : ℕ) :
    displacementKernel B 0 a = 0 := by
  simp [displacementKernel]

theorem displacementKernel_nonneg {B : ℕ} (hB : 2 ≤ B) (N a : ℕ) :
    0 ≤ displacementKernel B N a := by
  exact div_nonneg (lambert_denominator_nonneg hB _)
    (lambert_denominator_nonneg hB _)

theorem displacementKernel_eq_zero_of_dvd (B : ℕ) {N a : ℕ} (ha : a ∣ N) :
    displacementKernel B N a = 0 := by
  simp [displacementKernel, Nat.mod_eq_zero_of_dvd ha]

theorem displacementKernel_eq_of_lt (B : ℕ) {N a : ℕ} (ha : N < a) :
    displacementKernel B N a = ((B : ℝ) ^ N - 1) / ((B : ℝ) ^ a - 1) := by
  rw [displacementKernel, Nat.mod_eq_of_lt ha]

theorem displacementKernel_pos_of_lt {B N a : ℕ} (hB : 2 ≤ B)
    (hN : 0 < N) (ha : N < a) :
    0 < displacementKernel B N a := by
  rw [displacementKernel_eq_of_lt B ha]
  exact div_pos (lambert_denominator_pos hB hN)
    (lambert_denominator_pos hB (hN.trans ha))

theorem displacementKernel_periodic (B a : ℕ) :
    Function.Periodic (fun N => displacementKernel B N a) a := by
  intro N
  simp [displacementKernel]

theorem displacementKernel_multiples_periodic (B Q a : ℕ) :
    Function.Periodic (fun t => displacementKernel B (Q * t) a) a := by
  intro t
  simp [displacementKernel, Nat.mul_add, Nat.add_mod, Nat.mul_mod]

theorem displacementKernel_le_one {B : ℕ} (hB : 2 ≤ B) (N a : ℕ) :
    displacementKernel B N a ≤ 1 := by
  by_cases ha : a = 0
  · simp [ha]
  · have hapos : 0 < a := Nat.pos_of_ne_zero ha
    unfold displacementKernel
    apply (div_le_one (lambert_denominator_pos hB hapos)).mpr
    apply sub_le_sub_right
    apply pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ B by omega))
    exact (Nat.mod_lt N hapos).le

/-- A summable majorant for each fixed time; the average estimate is separate. -/
theorem displacementKernel_le_reciprocal {B : ℕ} (hB : 2 ≤ B) (N a : ℕ) :
    displacementKernel B N a ≤ ((B : ℝ) ^ N - 1) / a := by
  by_cases ha : a = 0
  · simp [ha]
  · have hapos : 0 < a := Nat.pos_of_ne_zero ha
    calc displacementKernel B N a
        ≤ ((B : ℝ) ^ N - 1) / ((B : ℝ) ^ a - 1) := by
          apply div_le_div_of_nonneg_right _ (lambert_denominator_nonneg hB a)
          apply sub_le_sub_right
          exact pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ B by omega))
            (Nat.mod_le N a)
      _ ≤ _ := div_le_div_of_nonneg_left (lambert_denominator_nonneg hB N)
        (Nat.cast_pos.mpr hapos) (LambertDigits.Averages.natCast_le_pow_sub_one hB a)

theorem summable_thinMajorant {B : ℕ} (hB : 2 ≤ B) {c : ℕ → ℤ}
    (hc : IsThin c) (N : ℕ) :
    Summable (fun a : ℕ => |(c a : ℝ)| * displacementKernel B N a) := by
  apply (hc.mul_left ((B : ℝ) ^ N - 1)).of_nonneg_of_le
  · intro a
    exact mul_nonneg (abs_nonneg _) (displacementKernel_nonneg hB N a)
  · intro a
    calc |(c a : ℝ)| * displacementKernel B N a
        ≤ |(c a : ℝ)| * (((B : ℝ) ^ N - 1) / a) :=
          mul_le_mul_of_nonneg_left (displacementKernel_le_reciprocal hB N a)
            (abs_nonneg _)
      _ = _ := by ring

theorem summable_thinDisplacement {B : ℕ} (hB : 2 ≤ B) {c : ℕ → ℤ}
    (hc : IsThin c) (N : ℕ) :
    Summable (fun a : ℕ => (c a : ℝ) * displacementKernel B N a) := by
  apply (summable_thinMajorant hB hc N).of_norm_bounded
  intro a
  simp only [Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (displacementKernel_nonneg hB N a)]
  exact le_rfl

theorem thinMajorant_nonneg {B : ℕ} (hB : 2 ≤ B) (c : ℕ → ℤ) (N : ℕ) :
    0 ≤ thinMajorant B c N :=
  tsum_nonneg (fun a => mul_nonneg (abs_nonneg _) (displacementKernel_nonneg hB N a))

theorem abs_thinDisplacement_le {B : ℕ} (hB : 2 ≤ B) {c : ℕ → ℤ}
    (hc : IsThin c) (N : ℕ) :
    |thinDisplacement B c N| ≤ thinMajorant B c N := by
  simpa only [thinDisplacement, thinMajorant, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (displacementKernel_nonneg hB N _)]
    using norm_tsum_le_tsum_norm (summable_thinDisplacement hB hc N).norm

/-- The paper kernel is the original periodic remainder minus its constant term. -/
theorem displacementKernel_eq_orbRem_sub (B N a : ℕ) :
    displacementKernel B N a = LambertDigits.Averages.orbRem B a N -
      1 / ((B : ℝ) ^ a - 1) := by
  unfold displacementKernel LambertDigits.Averages.orbRem
  ring

theorem displacementKernel_le_orbRem {B : ℕ} (hB : 2 ≤ B) (N a : ℕ) :
    displacementKernel B N a ≤ LambertDigits.Averages.orbRem B a N := by
  rw [displacementKernel_eq_orbRem_sub]
  exact sub_le_self _ (div_nonneg zero_le_one (lambert_denominator_nonneg hB a))

/-- A direct adapter from the already proved integer quotient of Lemma.
-/
theorem displacement_term_identity {B : ℕ} (hB : 2 ≤ B)
    (c : ℕ → ℤ) (N a : ℕ) :
    ((B : ℝ) ^ N - 1) * ((c a : ℝ) / ((B : ℝ) ^ a - 1)) -
      (c a : ℝ) * displacementKernel B N a =
        (c a * LambertDigits.Averages.orbInt B a N : ℤ) := by
  by_cases ha : a = 0
  · simp [ha, LambertDigits.Averages.orbInt]
  · rw [Int.cast_mul, LambertDigits.Averages.orbInt_cast hB (Nat.pos_of_ne_zero ha)]
    unfold displacementKernel
    ring

/-- Equation (9.1), shared unchanged by both parts of Proposition.
-/
theorem thin_displacement_integer {B : ℕ} (hB : 2 ≤ B) {c : ℕ → ℤ}
    (hc : IsThin c) (N : ℕ) :
    ∃ z : ℤ, ((B : ℝ) ^ N - 1) * lambertSeries B c - thinDisplacement B c N = z := by
  refine ⟨∑ a ∈ range (N + 1), c a * LambertDigits.Averages.orbInt B a N, ?_⟩
  have hs₁ := (summable_lambertSeries hB hc).mul_left ((B : ℝ) ^ N - 1)
  have hs₂ := summable_thinDisplacement hB hc N
  have hid : ((B : ℝ) ^ N - 1) * lambertSeries B c - thinDisplacement B c N =
      ∑' a : ℕ, ((c a * LambertDigits.Averages.orbInt B a N : ℤ) : ℝ) := by
    rw [lambertSeries, thinDisplacement, ← tsum_mul_left, ← hs₁.tsum_sub hs₂]
    exact tsum_congr (displacement_term_identity hB c N)
  rw [hid, Int.cast_sum]
  apply tsum_eq_sum
  intro a ha
  have hNa : N < a := by
    simp only [mem_range] at ha
    omega
  rw [LambertDigits.Averages.orbInt_eq_zero (B := B) hNa, mul_zero, Int.cast_zero]

theorem IsThin.neg {c : ℕ → ℤ} (hc : IsThin c) : IsThin (fun a => -c a) := by
  simpa only [IsThin, Int.cast_neg, abs_neg] using hc

theorem IsThin.int_mul {c : ℕ → ℤ} (hc : IsThin c) (m : ℤ) :
    IsThin (fun a => m * c a) := by
  apply (hc.mul_left |(m : ℝ)|).congr
  intro a
  simp only [Int.cast_mul, abs_mul]
  ring

@[simp] theorem lambertSeries_neg (B : ℕ) (c : ℕ → ℤ) :
    lambertSeries B (fun a => -c a) = -lambertSeries B c := by
  simp only [lambertSeries, Int.cast_neg, neg_div, tsum_neg]

theorem lambertSeries_int_mul (B : ℕ) (c : ℕ → ℤ) (m : ℤ) :
    lambertSeries B (fun a => m * c a) = (m : ℝ) * lambertSeries B c := by
  simp only [lambertSeries, Int.cast_mul, mul_div_assoc, tsum_mul_left]

@[simp] theorem thinDisplacement_time_zero (B : ℕ) (c : ℕ → ℤ) :
    thinDisplacement B c 0 = 0 := by
  simp [thinDisplacement]

@[simp] theorem thinMajorant_time_zero (B : ℕ) (c : ℕ → ℤ) :
    thinMajorant B c 0 = 0 := by
  simp [thinMajorant]

@[simp] theorem thinDisplacement_neg (B : ℕ) (c : ℕ → ℤ) (N : ℕ) :
    thinDisplacement B (fun a => -c a) N = -thinDisplacement B c N := by
  simp only [thinDisplacement, Int.cast_neg, neg_mul, tsum_neg]

@[simp] theorem thinMajorant_neg (B : ℕ) (c : ℕ → ℤ) (N : ℕ) :
    thinMajorant B (fun a => -c a) N = thinMajorant B c N := by
  simp only [thinMajorant, Int.cast_neg, abs_neg]

/-- At a common multiple of the initial indices, all signed initial terms vanish. -/
theorem displacement_term_nonneg_of_nonneg_tail {B : ℕ} (hB : 2 ≤ B)
    {c : ℕ → ℤ} {k N : ℕ}
    (hpos : ∀ a : ℕ, k < a → 0 ≤ c a)
    (hdiv : ∀ a : ℕ, 1 ≤ a → a ≤ k → a ∣ N) (a : ℕ) :
    0 ≤ (c a : ℝ) * displacementKernel B N a := by
  by_cases ha0 : a = 0
  · simp [ha0]
  · by_cases ha : a ≤ k
    · rw [displacementKernel_eq_zero_of_dvd B (hdiv a (Nat.pos_of_ne_zero ha0) ha),
        mul_zero]
    · exact mul_nonneg (by exact_mod_cast hpos a (lt_of_not_ge ha))
        (displacementKernel_nonneg hB N a)

theorem thinDisplacement_nonneg_of_nonneg_tail {B : ℕ} (hB : 2 ≤ B)
    {c : ℕ → ℤ} {k N : ℕ}
    (hpos : ∀ a : ℕ, k < a → 0 ≤ c a)
    (hdiv : ∀ a : ℕ, 1 ≤ a → a ≤ k → a ∣ N) :
    0 ≤ thinDisplacement B c N :=
  tsum_nonneg (displacement_term_nonneg_of_nonneg_tail hB hpos hdiv)

theorem thinDisplacement_eq_thinMajorant_of_nonneg_tail
    {c : ℕ → ℤ} {B k N : ℕ}
    (hpos : ∀ a : ℕ, k < a → 0 ≤ c a)
    (hdiv : ∀ a : ℕ, 1 ≤ a → a ≤ k → a ∣ N) :
    thinDisplacement B c N = thinMajorant B c N := by
  apply tsum_congr
  intro a
  by_cases ha0 : a = 0
  · simp [ha0]
  · by_cases ha : a ≤ k
    · rw [displacementKernel_eq_zero_of_dvd B (hdiv a (Nat.pos_of_ne_zero ha0) ha)]
      simp
    · rw [abs_of_nonneg (by exact_mod_cast hpos a (lt_of_not_ge ha))]

/-- Infinite support gives a strictly positive term beyond the current time.
This is the positivity step of Proposition, before its rational contradiction.
-/
theorem thinDisplacement_pos_of_nonneg_tail {B : ℕ} (hB : 2 ≤ B)
    {c : ℕ → ℤ} (hc : IsThin c) (hinf : Set.Infinite {a : ℕ | c a ≠ 0})
    {k N : ℕ} (hN : 0 < N)
    (hpos : ∀ a : ℕ, k < a → 0 ≤ c a)
    (hdiv : ∀ a : ℕ, 1 ≤ a → a ≤ k → a ∣ N) :
    0 < thinDisplacement B c N := by
  obtain ⟨a, ha, hlarge⟩ := hinf.exists_gt (max k N)
  have hka : k < a := (le_max_left k N).trans_lt hlarge
  have hNa : N < a := (le_max_right k N).trans_lt hlarge
  have hca : 0 < (c a : ℝ) := by
    exact_mod_cast lt_of_le_of_ne (hpos a hka) (Ne.symm ha)
  exact (summable_thinDisplacement hB hc N).tsum_pos
    (displacement_term_nonneg_of_nonneg_tail hB hpos hdiv) a
    (mul_pos hca (displacementKernel_pos_of_lt hB hN hNa))

theorem thinDisplacement_pos_multiples {B : ℕ} (hB : 2 ≤ B)
    {c : ℕ → ℤ} (hc : IsThin c) (hinf : Set.Infinite {a : ℕ | c a ≠ 0})
    {k Q t : ℕ} (hQ : 0 < Q) (ht : 0 < t)
    (hpos : ∀ a : ℕ, k < a → 0 ≤ c a)
    (hdiv : ∀ a : ℕ, 1 ≤ a → a ≤ k → a ∣ Q) :
    0 < thinDisplacement B c (Q * t) := by
  apply thinDisplacement_pos_of_nonneg_tail hB hc hinf (Nat.mul_pos hQ ht) hpos
  intro a ha hak
  exact dvd_trans (hdiv a ha hak) (dvd_mul_right Q t)

end LambertDigits.Applications.Classical

#print axioms LambertDigits.Applications.Classical.summable_lambertSeries
#print axioms LambertDigits.Applications.Classical.thin_displacement_integer
#print axioms LambertDigits.Applications.Classical.abs_thinDisplacement_le
#print axioms LambertDigits.Applications.Classical.thinDisplacement_pos_of_nonneg_tail
#print axioms LambertDigits.Applications.Classical.thinDisplacement_pos_multiples
#print axioms LambertDigits.Applications.Classical.lambertSeries_int_mul
