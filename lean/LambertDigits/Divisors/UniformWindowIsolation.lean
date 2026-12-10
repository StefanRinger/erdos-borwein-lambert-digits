import LambertDigits.Divisors.IntegerComparison
import LambertDigits.Divisors.LogarithmicWindow
import LambertDigits.Thin.ProgressionMean

/-! # Uniform isolation in polynomially bounded bilateral windows

The threshold is a fixed multiple of log(2m), with one denominator for
all patterns, as required in the first comparison of 
`thm:pisot-large-divisors`.
-/

noncomputable section
open scoped BigOperators Classical

namespace LambertDigits.Divisors

/-- A global integral grid forces the center of every sufficiently long
polynomially bounded comparison window to vanish. -/
theorem uniform_window_isolation
    {β : ℝ} (hβ : LambertDigits.Pisot.Geometry.IsPisot β) {q : ℕ} (hq : 0 < q)
    {B : ℝ} (hB : 0 < B) (e : ℕ) :
    ∃ L : ℝ, 0 < L ∧ ∀ (m : ℕ), 0 < m → ∀ W : ℝ,
      L * Real.log (2 * (m : ℝ)) < W → ∀ δ : ℤ → ℤ,
      (∀ h : ℤ, |(δ h : ℝ)| ≤ B * ((m : ℝ) + 2) ^ e *
        (1 + (h.natAbs : ℝ)) ^ e) →
      (∀ h : ℤ, h ≠ 0 → 3 * (h.natAbs : ℝ) < W → δ h = 0) →
      (∀ j : ℕ, 1 ≤ j → ∃ z : ℤ,
        (q : ℝ) * (∑' h : ℤ, traceKernel hβ (h + (j : ℤ)) * (δ h : ℝ)) = z) →
      δ 0 = 0 := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hβ0 : 0 < β := zero_lt_one.trans hβ.1
  obtain ⟨C, hC, c, hc, hkernel⟩ := traceKernel_exponential_bound hβ
  let S : ℝ := ∑' h : ℤ, (1 + (h.natAbs : ℝ)) ^ e *
    Real.exp (-(c / 2) * (h.natAbs : ℝ))
  have hS : 0 ≤ S := tsum_nonneg (fun h => by positivity)
  let D : ℝ := C * (q : ℝ) * B * (S + 1)
  have hD : 0 < D := by dsimp [D]; positivity
  let ε : ℝ := 1 / (4 * β)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hε1 : ε ≤ 1 / 4 := by
    dsimp [ε]
    apply one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4)
    linarith [hβ.1]
  obtain ⟨J, hJ, hshift⟩ := geometricShift_logarithmic_bound hβ.1 (mul_pos hqR hB) e
  obtain ⟨L, hL, htail⟩ := exponential_polynomial_log_window hc hD hε hJ e
  refine ⟨L, hL, ?_⟩
  intro m hm W hW δ hδ hwindow hgrid
  by_contra hδ0
  let A : ℝ := (q : ℝ) * |(δ 0 : ℝ)|
  have hA : 1 ≤ A := by
    exact (by norm_num : (1 : ℝ) ≤ 1 * 1).trans
      (mul_le_mul hq1 (LambertDigits.Thin.one_le_abs_int_coefficient hδ0) (by norm_num) hqR.le)
  have hAB : A ≤ ((q : ℝ) * B) * ((m : ℝ) + 2) ^ e := by
    have hh := hδ 0
    simp only [Int.natAbs_zero, Nat.cast_zero, add_zero, one_pow, mul_one] at hh
    exact (mul_le_mul_of_nonneg_left hh hqR.le).trans_eq (by ring)
  let j : ℕ := geometricShift β A
  obtain ⟨hj, hjlo, hjhi, hjlog⟩ := geometricShift_spec hβ.1 hA
  have hjJ : (j : ℝ) ≤ J * Real.log (2 * (m : ℝ)) := hshift m hm A hA hAB
  let g : ℤ → ℝ := fun h => (q : ℝ) * (δ h : ℝ)
  let f : ℤ → ℝ := fun h => if h = 0 then 0 else g h
  let F : ℤ → ℝ := fun h => traceKernel hβ (h + (j : ℤ)) * g h
  have hg (h : ℤ) : |g h| ≤ ((q : ℝ) * B * ((m : ℝ) + 2) ^ e) *
      (1 + (h.natAbs : ℝ)) ^ e := by
    dsimp [g]
    rw [abs_mul, abs_of_pos hqR]
    exact (mul_le_mul_of_nonneg_left (hδ h) hqR.le).trans_eq (by ring)
  have hf (h : ℤ) : |f h| ≤ ((q : ℝ) * B * ((m : ℝ) + 2) ^ e) *
      (1 + (h.natAbs : ℝ)) ^ e := by
    by_cases hh : h = 0
    · simp only [f, if_pos hh, abs_zero]
      positivity
    · simpa only [f, if_neg hh] using hg h
  have hfwindow (h : ℤ) (hh : (h.natAbs : ℝ) < W / 3) : f h = 0 := by
    by_cases hh0 : h = 0
    · simp [f, hh0]
    · simp only [f, if_neg hh0, g, hwindow h hh0 (by linarith), Int.cast_zero, mul_zero]
  have hrest := polynomial_window_tail_bound (traceKernel hβ) f hC.le
    (by positivity : 0 ≤ (q : ℝ) * B * ((m : ℝ) + 2) ^ e)
    hc hkernel e hf hfwindow j
  have hs : Summable F := by
    apply (polynomial_window_tail_bound (traceKernel hβ) g hC.le
      (by positivity : 0 ≤ (q : ℝ) * B * ((m : ℝ) + 2) ^ e)
      hc hkernel e hg (W := 0) ?_ j).1
    intro h hh
    exact False.elim ((Nat.cast_nonneg h.natAbs : (0 : ℝ) ≤ h.natAbs).not_gt hh)
  have hFgrid : ∃ z : ℤ, (∑' h : ℤ, F h) = z := by
    obtain ⟨z, hz⟩ := hgrid j hj
    refine ⟨z, ?_⟩
    calc
      _ = (q : ℝ) * (∑' h : ℤ, traceKernel hβ (h + (j : ℤ)) * (δ h : ℝ)) := by
        rw [← tsum_mul_left]
        apply tsum_congr
        intro h
        dsimp [F, g]
        ring
      _ = z := hz
  have hcenter : |F 0| = A * (β ^ j)⁻¹ := by
    dsimp [F, g, A]
    rw [zero_add, traceKernel_pos hβ (by omega : 0 < j), abs_mul,
      abs_mul, abs_of_pos (by positivity : 0 < (β ^ j)⁻¹), abs_of_pos hqR]
    ring
  have hsmall : |∑' h : ℤ, if h = 0 then 0 else F h| < ε := by
    calc
      _ = |∑' h : ℤ, traceKernel hβ (h + (j : ℤ)) * f h| := by
        congr 1
        apply tsum_congr
        intro h
        by_cases hh : h = 0 <;> simp [F, f, hh]
      _ ≤ (C * ((q : ℝ) * B * ((m : ℝ) + 2) ^ e) *
          Real.exp (c * j - c * (W / 3) / 2)) * S := hrest.2
      _ = (C * (q : ℝ) * B * S) * ((m : ℝ) + 2) ^ e *
          Real.exp (c * j - c * W / 6) := by
        have he : c * (j : ℝ) - c * (W / 3) / 2 = c * j - c * W / 6 := by ring
        rw [he]
        ring
      _ ≤ D * ((m : ℝ) + 2) ^ e * Real.exp (c * j - c * W / 6) := by
        dsimp [D]
        gcongr
        linarith
      _ < ε := htail m j hm hjJ W hW
  apply integer_series_isolated_center_impossible F hs hFgrid hε1
    (hcenter ▸ hjlo) (hcenter ▸ hjhi) hsmall

end LambertDigits.Divisors

#print axioms LambertDigits.Divisors.uniform_window_isolation
