import LambertDigits.Primes.ShortSums.LandauRates

/-! Elementary disk geometry for the two Landau applications. -/
noncomputable section
namespace LambertDigits.Primes.ShortSums

/-- The entire Landau disk and all centers needed up to four
times the height lie in the uniform growth range. -/
theorem landau_disk_geometry
    {X ell R δ γ m : ℝ} {z : ℂ}
    (hX : 10 ≤ X) (hell : 2 ≤ ell) (hR0 : 0 < R) (hR : R ≤ 1 / 8)
    (hδ : 0 ≤ δ) (hδR : δ ≤ R / 1000)
    (hγlo : 6 * ell - 1 ≤ |γ|) (hγhi : |γ| ≤ 2 * X ^ (2 : ℕ))
    (hmlo : 1 ≤ m) (hmhi : m ≤ 4)
    (hz : z ∈ Metric.ball (⟨1 + 7 * δ, m * γ⟩ : ℂ) R) :
    (1 / 2 : ℝ) ≤ z.re ∧ z.re ≤ 2 ∧ 1 - R ≤ z.re ∧
      3 ≤ |z.im| ∧ |z.im| ≤ 10 * X ^ (2 : ℕ) := by
  have hd : ‖z - (⟨1 + 7 * δ, m * γ⟩ : ℂ)‖ < R := by
    simpa only [Metric.mem_ball, dist_eq_norm] using hz
  have hre : |z.re - (1 + 7 * δ)| < R := by
    simpa only [Complex.sub_re] using
      (Complex.abs_re_le_norm (z - (⟨1 + 7 * δ, m * γ⟩ : ℂ))).trans_lt hd
  have him : |z.im - m * γ| < R := by
    simpa only [Complex.sub_im] using
      (Complex.abs_im_le_norm (z - (⟨1 + 7 * δ, m * γ⟩ : ℂ))).trans_lt hd
  obtain ⟨hrel, hreu⟩ := abs_lt.mp hre
  have hmag : |m * γ| = m * |γ| := by
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ m)]
  have htri₁ : m * |γ| ≤ |z.im| + |z.im - m * γ| := by
    rw [← hmag]
    calc
      _ = |z.im - (z.im - m * γ)| := by congr 1; ring
      _ ≤ _ := abs_sub _ _
  have htri₂ : |z.im| ≤ |z.im - m * γ| + m * |γ| := by
    rw [← hmag]
    calc
      _ = |(z.im - m * γ) + m * γ| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
  have hlowprod : |γ| ≤ m * |γ| := by nlinarith [abs_nonneg γ]
  have hhighprod : m * |γ| ≤ 8 * X ^ (2 : ℕ) := by
    have := mul_le_mul_of_nonneg_left hγhi (show 0 ≤ m by linarith)
    nlinarith [sq_nonneg X]
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  · nlinarith [sq_nonneg (X - 10)]

/-- A box height is far from the real axis and at most twice X². -/
theorem box_height_bounds {X ell t γ : ℝ}
    (htlo : 10 * ell ≤ |t|) (hthi : |t| ≤ X ^ (2 : ℕ))
    (hell : 4 * ell + 1 ≤ X ^ (2 : ℕ))
    (hγ : |γ + t| ≤ 4 * ell + 1) :
    6 * ell - 1 ≤ |γ| ∧ |γ| ≤ 2 * X ^ (2 : ℕ) := by
  have h₁ : |t| ≤ |γ + t| + |γ| := by
    calc
      _ = |(γ + t) - γ| := by congr 1; ring
      _ ≤ _ := abs_sub _ _
  have h₂ : |γ| ≤ |γ + t| + |t| := by
    calc
      _ = |(γ + t) - t| := by congr 1; ring
      _ ≤ _ := abs_sub _ _
  constructor <;> linarith

/-- The hypothetical zero lies in the inner quarter-radius disk. -/
theorem near_zero_in_landau_disk {R δ β γ : ℝ}
    (hR : 0 < R) (hδ : 0 < δ) (hδR : δ ≤ R / 1000)
    (hβlo : 1 - δ ≤ β) (hβhi : β ≤ 1) :
    (⟨β, γ⟩ : ℂ) ∈ Metric.ball (⟨1 + 7 * δ, γ⟩ : ℂ) (R / 4) := by
  rw [Metric.mem_ball, dist_eq_norm]
  have heq : (⟨β, γ⟩ : ℂ) - (⟨1 + 7 * δ, γ⟩ : ℂ) =
      ((β - (1 + 7 * δ) : ℝ) : ℂ) := by apply Complex.ext <;> simp
  rw [heq, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonpos (show β - (1 + 7 * δ) ≤ 0 by linarith)]
  linarith

#print axioms landau_disk_geometry
#print axioms box_height_bounds
#print axioms near_zero_in_landau_disk
end LambertDigits.Primes.ShortSums
