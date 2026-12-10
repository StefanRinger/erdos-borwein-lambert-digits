import LambertDigits.Thin.Window

/-! # Lemma: comparing two full windows

The first theorem isolates the purely discrete argument. Application
to the actual Lambert series uses the already proved integrality of
all rational windows.
-/

noncomputable section
open Filter Finset
open scoped BigOperators Topology Classical

namespace LambertDigits.Thin
open LambertDigits.Applications.Classical LambertDigits.Averages

theorem compare_integer_series {B q j : ℕ} (hB : 2 ≤ B) (hq : 1 ≤ q) (hj : 1 ≤ j)
    (δ : ℕ → ℤ)
    (hs : Summable (fun i : ℕ => (δ (i + 1) : ℝ) / (B : ℝ) ^ (i + 1)))
    (hgrid : ∃ z : ℤ, (q : ℝ) * (∑' i : ℕ, (δ (i + 1) : ℝ) / (B : ℝ) ^ (i + 1)) = z)
    (hcenter : |(δ j : ℝ)| < (B : ℝ) ^ j / (2 * (q : ℝ)))
    (hother : (∑' i : ℕ, if i + 1 = j then 0 else
        |(δ (i + 1) : ℝ)| / (B : ℝ) ^ (i + 1)) < 1 / (B : ℝ) ^ j / q) :
    δ j = 0 := by
  let f : ℕ → ℝ := fun i => (δ (i + 1) : ℝ) / (B : ℝ) ^ (i + 1)
  let R : ℝ := ∑' i : ℕ, if i + 1 = j then 0 else f i
  let U : ℝ := ∑' i : ℕ, if i + 1 = j then 0 else |(δ (i + 1) : ℝ)| / (B : ℝ) ^ (i + 1)
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  have hbpos : (0 : ℝ) < (B : ℝ) ^ j := by positivity
  have hb2 : (2 : ℝ) ≤ (B : ℝ) ^ j := by
    exact_mod_cast hB.trans (le_self_pow (by omega : 1 ≤ B) (by omega : j ≠ 0))
  have hsr : Summable (fun i : ℕ => if i + 1 = j then 0 else f i) := by
    apply (hs.indicator {i : ℕ | i + 1 ≠ j}).congr
    intro i
    by_cases hi : i + 1 = j <;> simp [hi, f]
  have hr : |R| ≤ U := by
    have hn := norm_tsum_le_tsum_norm hsr.norm
    simpa only [R, U, f, Real.norm_eq_abs, apply_ite abs, abs_zero, abs_div, abs_pow,
      abs_of_nonneg (Nat.cast_nonneg B : (0 : ℝ) ≤ B)] using hn
  have hdecomp : (∑' i : ℕ, f i) = (δ j : ℝ) / (B : ℝ) ^ j + R := by
    rw [hs.tsum_eq_add_tsum_ite (j - 1)]
    have hj' : j - 1 + 1 = j := Nat.sub_add_cancel hj
    simp only [hj']
    congr 1
    apply tsum_congr
    intro i
    have hi : i = j - 1 ↔ i + 1 = j := by omega
    simp only [hi, f]
  have hc : |(δ j : ℝ) / (B : ℝ) ^ j| < 1 / (2 * (q : ℝ)) := by
    rw [abs_div, abs_of_pos hbpos]
    apply (div_lt_iff₀ hbpos).mpr
    simpa only [one_div_mul_eq_div] using hcenter
  have hu : U < 1 / (B : ℝ) ^ j / q := hother
  have habs : |∑' i : ℕ, f i| < 1 / (q : ℝ) := by
    calc
      _ ≤ |(δ j : ℝ) / (B : ℝ) ^ j| + |R| := by rw [hdecomp]; exact abs_add_le _ _
      _ < 1 / (2 * (q : ℝ)) + 1 / (B : ℝ) ^ j / q := add_lt_add hc (hr.trans_lt hu)
      _ ≤ 1 / (2 * (q : ℝ)) + (1 / 2 : ℝ) / q := by
        gcongr
      _ = 1 / (q : ℝ) := by ring
  obtain ⟨z, hz⟩ := hgrid
  have hzabs : |(z : ℝ)| < 1 := by
    rw [← hz, abs_mul, abs_of_pos hqpos]
    simpa only [f, mul_comm] using (lt_div_iff₀ hqpos).mp habs
  have hzint : |z| < (1 : ℤ) := by exact_mod_cast hzabs
  have hz0 : z = 0 := by have hzbound := abs_lt.mp hzint; omega
  have hsum0 : (∑' i : ℕ, f i) = 0 := by
    rw [hz0, Int.cast_zero] at hz
    exact (mul_eq_zero.mp hz).resolve_left hqpos.ne'
  have he : (δ j : ℝ) / (B : ℝ) ^ j = -R := by linarith [hdecomp]
  have hsmall : |(δ j : ℝ)| / (B : ℝ) ^ j < 1 / (B : ℝ) ^ j / q := by
    calc
      _ = |(δ j : ℝ) / (B : ℝ) ^ j| := by rw [abs_div, abs_of_pos hbpos]
      _ = |R| := by rw [he, abs_neg]
      _ ≤ U := hr
      _ < _ := hu
  have hd : |(δ j : ℝ)| < 1 / (q : ℝ) := by
    have h := (div_lt_iff₀ hbpos).mp hsmall
    have heq : (1 / (B : ℝ) ^ j / q) * (B : ℝ) ^ j = 1 / (q : ℝ) := by
      field_simp
    simpa only [heq] using h
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hd1 : |(δ j : ℝ)| < 1 :=
    hd.trans_le (by simpa using one_div_le_one_div_of_le zero_lt_one hq1)
  have hdi : |δ j| < (1 : ℤ) := by exact_mod_cast hd1
  have hdbound := abs_lt.mp hdi
  omega

/-- Lemma, with both literal strict bounds and all N,N′ ≥ 0.
-/
theorem lemma_9_10 {B q : ℕ} (hB : 2 ≤ B) (hq : 1 ≤ q)
    {c : ℕ → ℤ} (hc : IsThin c) (r : ℤ)
    (hx : lambertSeries B c = (r : ℝ) / (q : ℝ)) (N N' : ℕ) {j : ℕ} (hj : 1 ≤ j)
    (hcenter : |((LambertDigits.Pisot.Geometry.fullDivisorSum c (N + j) -
        LambertDigits.Pisot.Geometry.fullDivisorSum c (N' + j) : ℤ) : ℝ)| < (B : ℝ) ^ j / (2 * (q : ℝ)))
    (hother : (∑' i : ℕ, if i + 1 = j then 0 else
      |((LambertDigits.Pisot.Geometry.fullDivisorSum c (N + (i + 1)) -
        LambertDigits.Pisot.Geometry.fullDivisorSum c (N' + (i + 1)) : ℤ) : ℝ)| / (B : ℝ) ^ (i + 1)) <
          1 / (B : ℝ) ^ j / q) :
    LambertDigits.Pisot.Geometry.fullDivisorSum c (N + j) = LambertDigits.Pisot.Geometry.fullDivisorSum c (N' + j) := by
  let δ : ℕ → ℤ := fun i => LambertDigits.Pisot.Geometry.fullDivisorSum c (N + i) - LambertDigits.Pisot.Geometry.fullDivisorSum c (N' + i)
  have hs : Summable (fun i : ℕ => (δ (i + 1) : ℝ) / (B : ℝ) ^ (i + 1)) := by
    simpa only [δ, Int.cast_sub, sub_div, Nat.add_assoc] using
      (summable_windowSeries hB hc N).sub (summable_windowSeries hB hc N')
  have hsum : (∑' i : ℕ, (δ (i + 1) : ℝ) / (B : ℝ) ^ (i + 1)) =
      windowSeries B c N - windowSeries B c N' := by
    simp only [δ, Int.cast_sub, sub_div, ← Nat.add_assoc]
    exact (summable_windowSeries hB hc N).tsum_sub (summable_windowSeries hB hc N')
  obtain ⟨z, hz⟩ := rational_windowSeries_integer hB hq hc r hx N
  obtain ⟨z', hz'⟩ := rational_windowSeries_integer hB hq hc r hx N'
  have hgrid : ∃ w : ℤ, (q : ℝ) * (∑' i : ℕ, (δ (i + 1) : ℝ) / (B : ℝ) ^ (i + 1)) = w := by
    refine ⟨z - z', ?_⟩
    rw [hsum, mul_sub, hz, hz', Int.cast_sub]
  have h := compare_integer_series hB hq hj δ hs hgrid hcenter hother
  exact sub_eq_zero.mp h

end LambertDigits.Thin
