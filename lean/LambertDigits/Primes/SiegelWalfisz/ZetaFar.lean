import LambertDigits.Primes.SiegelWalfisz.ThreeFourOne
import Mathlib.Analysis.Complex.Liouville

/-! # Zeta to the right of Re(s)=1 and outside the pole neighborhood

The existing Mellin remainder gives an upper bound on disks;
Cauchy gives the derivative. Three-four-one gives the lower bound.
-/

set_option autoImplicit false

noncomputable section
open Set Complex Metric
open scoped Topology

namespace LambertDigits.Primes.SiegelWalfisz

private theorem far_point_norm_le (σ τ : ℝ) :
    ‖complexPoint σ τ‖ ≤ |σ| + |τ| := by
  calc
    _ ≤ ‖(σ : ℂ)‖ + ‖(τ : ℂ) * Complex.I‖ := norm_add_le _ _
    _ = |σ| + |τ| := by simp [norm_mul]

/-- The geometry of the disk of radius 1/2, including its boundary. -/
theorem zeta_far_disk_geometry {σ τ : ℝ}
    (hσ : 1 ≤ σ) (hσ₂ : σ ≤ 2) (hτ : 1 ≤ |τ|)
    {z : ℂ} (hz : ‖z - complexPoint σ τ‖ ≤ (1 / 2 : ℝ)) :
    (1 / 2 : ℝ) ≤ z.re ∧ (1 / 2 : ℝ) ≤ |z.im| ∧
      ‖z‖ ≤ 2 * (|τ| + 2) := by
  have hre : |z.re - σ| ≤ (1 / 2 : ℝ) := by
    simpa [complexPoint] using
      (Complex.abs_re_le_norm (z - complexPoint σ τ)).trans hz
  have him : |z.im - τ| ≤ (1 / 2 : ℝ) := by
    simpa [complexPoint] using
      (Complex.abs_im_le_norm (z - complexPoint σ τ)).trans hz
  have hreal : (1 / 2 : ℝ) ≤ z.re := by
    have hh := (abs_le.mp hre).1
    linarith
  have himag : (1 / 2 : ℝ) ≤ |z.im| := by
    have ht : |τ| ≤ |z.im| + |z.im - τ| := by
      calc
        |τ| = |z.im - (z.im - τ)| := by congr 1; ring
        _ ≤ |z.im| + |z.im - τ| := by
          simpa only [Real.norm_eq_abs] using norm_sub_le z.im (z.im - τ)
    linarith
  have hnorm : ‖z‖ ≤ 2 * (|τ| + 2) := by
    have hs : ‖complexPoint σ τ‖ ≤ |τ| + 2 := by
      apply (far_point_norm_le σ τ).trans
      rw [abs_of_nonneg (by linarith : 0 ≤ σ)]
      linarith
    calc
      ‖z‖ = ‖(z - complexPoint σ τ) + complexPoint σ τ‖ := by simp
      _ ≤ ‖z - complexPoint σ τ‖ + ‖complexPoint σ τ‖ := norm_add_le _ _
      _ ≤ (1 / 2 : ℝ) + (|τ| + 2) := add_le_add hz hs
      _ ≤ 2 * (|τ| + 2) := by linarith [abs_nonneg τ]
  exact ⟨hreal, himag, hnorm⟩

/-- The elementary Mellin bound for the character modulo 1.
The zeta identity is `DirichletCharacter.LFunction_modOne_eq`. -/
theorem norm_zeta_far_half_strip {z : ℂ}
    (hre : (1 / 2 : ℝ) ≤ z.re) (him : (1 / 2 : ℝ) ≤ |z.im|) :
    ‖(1 : DirichletCharacter ℂ 1).LFunction z‖ ≤ 8 * ‖z‖ := by
  have hre0 : 0 < z.re := by linarith
  have him0 : z.im ≠ 0 := abs_pos.mp (by linarith : 0 < |z.im|)
  have hraw : ‖(1 : DirichletCharacter ℂ 1).LFunction z‖ ≤
      ‖z‖ * (1 / ‖z - 1‖ + 3 / z.re) := by
    rw [LambertDigits.PrimeInputs.l_function_eq_l_abel_extension (by decide : 1 ≤ (1 : ℕ))
      (1 : DirichletCharacter ℂ 1) hre0 him0]
    convert LambertDigits.PrimeInputs.norm_l_abel_extension_le
      (by decide : 1 ≤ (1 : ℕ)) (1 : DirichletCharacter ℂ 1) hre0 using 1 <;> norm_num
  have hden : (1 / 2 : ℝ) ≤ ‖z - 1‖ := by
    have hh := Complex.abs_im_le_norm (z - 1)
    simp only [Complex.sub_im, Complex.one_im, sub_zero] at hh
    exact him.trans hh
  have hden0 : 0 < ‖z - 1‖ := by linarith
  have hinv : 1 / ‖z - 1‖ ≤ (2 : ℝ) := by
    apply (div_le_iff₀ hden0).mpr
    linarith
  have hrest : (3 : ℝ) / z.re ≤ 6 := by
    apply (div_le_iff₀ hre0).mpr
    linarith
  calc
    _ ≤ ‖z‖ * (1 / ‖z - 1‖ + 3 / z.re) := hraw
    _ ≤ ‖z‖ * 8 := mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
    _ = _ := by ring

/-- Cauchy at radius 1/2 gives the required derivative bound. -/
theorem norm_deriv_zeta_far {σ τ : ℝ}
    (hσ : 1 ≤ σ) (hσ₂ : σ ≤ 2) (hτ : 1 ≤ |τ|) :
    ‖deriv (1 : DirichletCharacter ℂ 1).LFunction (complexPoint σ τ)‖ ≤
      32 * (|τ| + 2) := by
  have hgeom {z : ℂ} (hz : z ∈ closedBall (complexPoint σ τ) (1 / 2 : ℝ)) :
      (1 / 2 : ℝ) ≤ z.re ∧ (1 / 2 : ℝ) ≤ |z.im| ∧
        ‖z‖ ≤ 2 * (|τ| + 2) :=
    zeta_far_disk_geometry hσ hσ₂ hτ
      (by simpa only [mem_closedBall, dist_eq_norm] using hz)
  have hdiff : DifferentiableOn ℂ (1 : DirichletCharacter ℂ 1).LFunction
      (closedBall (complexPoint σ τ) (1 / 2 : ℝ)) := by
    intro z hz
    have hzim := (hgeom hz).2.1
    have hz1 : z ≠ 1 := by
      intro heq
      rw [heq] at hzim
      norm_num at hzim
    exact (DirichletCharacter.differentiableAt_LFunction
      (1 : DirichletCharacter ℂ 1) z (Or.inl hz1)).differentiableWithinAt
  have hdc : DiffContOnCl ℂ (1 : DirichletCharacter ℂ 1).LFunction
      (ball (complexPoint σ τ) (1 / 2 : ℝ)) :=
    hdiff.diffContOnCl_ball Set.Subset.rfl
  have hbound : ∀ z ∈ sphere (complexPoint σ τ) (1 / 2 : ℝ),
      ‖(1 : DirichletCharacter ℂ 1).LFunction z‖ ≤ 16 * (|τ| + 2) := by
    intro z hz
    rcases hgeom (sphere_subset_closedBall hz) with ⟨hre, him, hn⟩
    calc
      _ ≤ 8 * ‖z‖ := norm_zeta_far_half_strip hre him
      _ ≤ 8 * (2 * (|τ| + 2)) := mul_le_mul_of_nonneg_left hn (by norm_num)
      _ = _ := by ring
  calc
    _ ≤ (16 * (|τ| + 2)) / (1 / 2 : ℝ) :=
      Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
        (by norm_num : (0 : ℝ) < 1 / 2) hdc hbound
    _ = _ := by ring

/-- Double height: the simple Mellin upper bound suffices for three-four-one. -/
theorem norm_zeta_double_far {σ τ : ℝ}
    (hσ : 1 ≤ σ) (hσ₂ : σ ≤ 2) (hτ : 1 ≤ |τ|) :
    ‖(1 : DirichletCharacter ℂ 1).LFunction (complexPoint σ (2 * τ))‖ ≤
      8 * (|τ| + 2) := by
  let z : ℂ := complexPoint σ (2 * τ)
  have hre : z.re = σ := by simp [z, complexPoint]
  have him : z.im = 2 * τ := by simp [z, complexPoint]
  have hre0 : 0 < z.re := by rw [hre]; linarith
  have him0 : z.im ≠ 0 := by
    rw [him]
    exact mul_ne_zero (by norm_num) (abs_pos.mp (by linarith : 0 < |τ|))
  have hraw : ‖(1 : DirichletCharacter ℂ 1).LFunction z‖ ≤
      ‖z‖ * (1 / ‖z - 1‖ + 3 / σ) := by
    rw [LambertDigits.PrimeInputs.l_function_eq_l_abel_extension (by decide : 1 ≤ (1 : ℕ))
      (1 : DirichletCharacter ℂ 1) hre0 him0]
    convert LambertDigits.PrimeInputs.norm_l_abel_extension_le
      (by decide : 1 ≤ (1 : ℕ)) (1 : DirichletCharacter ℂ 1) hre0 using 1 <;> norm_num [hre]
  have hden : (2 : ℝ) ≤ ‖z - 1‖ := by
    have hh := Complex.abs_im_le_norm (z - 1)
    have hh' : 2 * |τ| ≤ ‖z - 1‖ := by simpa [z, complexPoint, abs_mul] using hh
    linarith
  have hinv : 1 / ‖z - 1‖ ≤ (1 / 2 : ℝ) := by
    apply (div_le_iff₀ (by linarith : 0 < ‖z - 1‖)).mpr
    linarith
  have hrest : (3 : ℝ) / σ ≤ 3 := div_le_self (by norm_num) hσ
  have hn : ‖z‖ ≤ 2 * (|τ| + 2) := by
    calc
      _ ≤ |σ| + |2 * τ| := far_point_norm_le σ (2 * τ)
      _ = σ + 2 * |τ| := by
        rw [abs_of_nonneg (by linarith : 0 ≤ σ), abs_mul]
        norm_num
      _ ≤ _ := by linarith
  calc
    _ ≤ ‖z‖ * (1 / ‖z - 1‖ + 3 / σ) := hraw
    _ ≤ (2 * (|τ| + 2)) * 4 :=
      mul_le_mul hn (by linarith) (by positivity) (by positivity)
    _ = _ := by ring

/-- The derivative bound holds on the whole horizontal segment. -/
theorem norm_zeta_far_sub_horizontal {σ₁ σ₂ τ : ℝ}
    (hσ₁ : σ₁ ∈ Set.Icc (1 : ℝ) 2) (hσ₂ : σ₂ ∈ Set.Icc (1 : ℝ) 2)
    (hτ : 1 ≤ |τ|) :
    ‖(1 : DirichletCharacter ℂ 1).LFunction (complexPoint σ₁ τ) -
      (1 : DirichletCharacter ℂ 1).LFunction (complexPoint σ₂ τ)‖ ≤
      (32 * (|τ| + 2)) * |σ₁ - σ₂| := by
  let S : Set ℂ := Complex.re ⁻¹' Set.Icc (1 : ℝ) 2 ∩
    Complex.im ⁻¹' Set.Icc τ τ
  have hconvex : Convex ℝ S :=
    ((convex_Icc (1 : ℝ) 2).linear_preimage Complex.reLm).inter
      ((convex_Icc τ τ).linear_preimage Complex.imLm)
  have hmem {σ : ℝ} (hσ : σ ∈ Set.Icc (1 : ℝ) 2) : complexPoint σ τ ∈ S := by
    change (complexPoint σ τ).re ∈ Set.Icc (1 : ℝ) 2 ∧
      (complexPoint σ τ).im ∈ Set.Icc τ τ
    constructor
    · simpa [complexPoint] using hσ
    · simp [complexPoint]
  have hpoint {z : ℂ} (hz : z ∈ S) : complexPoint z.re τ = z := by
    have hz' : z.re ∈ Set.Icc (1 : ℝ) 2 ∧ z.im ∈ Set.Icc τ τ := hz
    have him : z.im = τ := le_antisymm hz'.2.2 hz'.2.1
    apply Complex.ext <;> simp [complexPoint, him]
  have hd : ∀ z ∈ S, DifferentiableAt ℂ (1 : DirichletCharacter ℂ 1).LFunction z := by
    intro z hz
    have hz' : z.re ∈ Set.Icc (1 : ℝ) 2 ∧ z.im ∈ Set.Icc τ τ := hz
    have him : z.im = τ := le_antisymm hz'.2.2 hz'.2.1
    have hz1 : z ≠ 1 := by
      intro heq
      have ht0 : τ = 0 := by simpa [heq] using him.symm
      simp only [ht0, abs_zero] at hτ
      linarith
    exact DirichletCharacter.differentiableAt_LFunction
      (1 : DirichletCharacter ℂ 1) z (Or.inl hz1)
  have hb : ∀ z ∈ S,
      ‖deriv (1 : DirichletCharacter ℂ 1).LFunction z‖ ≤ 32 * (|τ| + 2) := by
    intro z hz
    have hz' : z.re ∈ Set.Icc (1 : ℝ) 2 ∧ z.im ∈ Set.Icc τ τ := hz
    simpa only [hpoint hz] using norm_deriv_zeta_far hz'.1.1 hz'.1.2 hτ
  have hh := Convex.norm_image_sub_le_of_norm_deriv_le hd hb hconvex
    (hmem hσ₂) (hmem hσ₁)
  have he : complexPoint σ₁ τ - complexPoint σ₂ τ = ((σ₁ - σ₂ : ℝ) : ℂ) := by
    simp only [complexPoint, Complex.ofReal_sub]
    ring
  simpa only [he, Complex.norm_real, Real.norm_eq_abs] using hh

/-- The input bound away from the pole, without additional assumptions. -/
theorem zeta_far_quotient_bound : zetaFarQuotientBound := by
  refine ⟨1073741824, by norm_num, ?_⟩
  intro σ τ hσ hσ₂ hτ
  let F : ℝ → ℂ := fun u =>
    (1 : DirichletCharacter ℂ 1).LFunction (complexPoint (1 + u) τ)
  let D : ℝ := 32 * (|τ| + 2)
  let M : ℝ := 8 * (|τ| + 2)
  have hD : 1 ≤ D := by dsimp [D]; linarith
  have hM : 1 ≤ M := by dsimp [M]; linarith
  have hLip : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1,
      ‖F u - F v‖ ≤ D * |u - v| := by
    intro u hu v hv
    have hh := norm_zeta_far_sub_horizontal
      (σ₁ := 1 + u) (σ₂ := 1 + v)
      ⟨by linarith [hu.1], by linarith [hu.2]⟩
      ⟨by linarith [hv.1], by linarith [hv.2]⟩ hτ
    simpa only [show (1 + u) - (1 + v) = u - v by ring] using hh
  have hProd : ∀ u : ℝ, 0 < u → u ≤ 1 →
      u ^ (3 : ℕ) ≤ 8 * M * ‖F u‖ ^ (4 : ℕ) := by
    intro u hu hu1
    apply l_function_three_four_one_scaled (1 : DirichletCharacter ℂ 1) hu hu1 τ
    simpa only [one_pow] using
      norm_zeta_double_far (σ := 1 + u) (by linarith) (by linarith) hτ
  have hu : σ - 1 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hz : ‖deriv (1 : DirichletCharacter ℂ 1).LFunction (complexPoint σ τ)‖ ≤ D :=
    norm_deriv_zeta_far hσ.le hσ₂ hτ
  have hh := three_four_one_quotient_bound F hD hM hLip hProd hu hz
  have hnorm : ‖lQuotient (1 : DirichletCharacter ℂ 1) σ τ‖ ≤
      128 * (32 * (|τ| + 2)) ^ (4 : ℕ) * (8 * (|τ| + 2)) := by
    simpa only [F, D, M, lQuotient, show 1 + (σ - 1) = σ by ring] using hh
  calc
    _ ≤ 128 * (32 * (|τ| + 2)) ^ (4 : ℕ) * (8 * (|τ| + 2)) := hnorm
    _ = _ := by ring

#print axioms zeta_far_disk_geometry
#print axioms norm_zeta_far_half_strip
#print axioms norm_deriv_zeta_far
#print axioms norm_zeta_double_far
#print axioms norm_zeta_far_sub_horizontal
#print axioms zeta_far_quotient_bound

end LambertDigits.Primes.SiegelWalfisz
