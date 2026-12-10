import LambertDigits.Primes.ShortSums.FejerFinite
import LambertDigits.Primes.ShortSums.MomentIntegral

/-! # Finite product majorant and interchangeable bilinear phases -/

noncomputable section
open Finset Complex
open scoped BigOperators

namespace LambertDigits.Primes.ShortSums

def torusProduct {D : Type*} (γ : D → ℝ) (c : D → ℤ) : UnitAddTorus D :=
  fun j => ((γ j * (c j : ℝ) : ℝ) : UnitAddCircle)

def fejerBox {D : Type*} [Fintype D] (L : D → ℕ) : Finset (D → ℤ) := by
  classical
  exact Fintype.piFinset (fun j => fejerFrequencies (L j))

def fejerProductWeight {D : Type*} [Fintype D] (L : D → ℕ) (c : D → ℤ) : ℝ :=
  ∏ j : D, fejerWeight (L j) (c j)

theorem fourier_mul_swap (γ : ℝ) (c d : ℤ) :
    fourier c (((γ * (d : ℝ)) : ℝ) : UnitAddCircle) =
      fourier d (((γ * (c : ℝ)) : ℝ) : UnitAddCircle) := by
  simp only [fourier_coe_apply, Complex.ofReal_mul, Complex.ofReal_intCast,
    Complex.ofReal_one, div_one]
  congr 1
  ring

theorem m_fourier_torus_product_symm {D : Type*} [Fintype D]
    (γ : D → ℝ) (c d : D → ℤ) :
    UnitAddTorus.mFourier c (torusProduct γ d) =
      UnitAddTorus.mFourier d (torusProduct γ c) := by
  unfold UnitAddTorus.mFourier torusProduct
  simp only [ContinuousMap.coe_mk]
  exact prod_congr rfl fun j _ => fourier_mul_swap (γ j) (c j) (d j)

theorem fejer_product_weight_nonneg {D : Type*} [Fintype D]
    (L : D → ℕ) (c : D → ℤ) : 0 ≤ fejerProductWeight L c :=
  prod_nonneg fun _ _ => fejer_weight_nonneg _ _

theorem fejer_product_fourier {D : Type*} [Fintype D]
    (L : D → ℕ) (γ : D → ℝ) (d : D → ℤ) :
    (∑ c ∈ fejerBox L, (fejerProductWeight L c : ℂ) *
      UnitAddTorus.mFourier d (torusProduct γ c)) =
        ∏ j : D, (fejerKernel (L j) (((γ j * (d j : ℝ)) : ℝ) : UnitAddCircle) : ℂ) := by
  classical
  simp_rw [m_fourier_torus_product_symm γ d]
  unfold fejerBox fejerProductWeight UnitAddTorus.mFourier torusProduct
  simp only [Complex.ofReal_prod, ContinuousMap.coe_mk, ← prod_mul_distrib]
  rw [← Finset.prod_univ_sum (fun j => fejerFrequencies (L j))
    (fun j c => (fejerWeight (L j) c : ℂ) *
      fourier c (((γ j * (d j : ℝ)) : ℝ) : UnitAddCircle))]
  exact prod_congr rfl fun j _ => fejer_fourier_expansion (L j) _

theorem norm_fejer_product_fourier {D : Type*} [Fintype D]
    (L : D → ℕ) (γ : D → ℝ) (d : D → ℤ) :
    ‖∑ c ∈ fejerBox L, (fejerProductWeight L c : ℂ) *
      UnitAddTorus.mFourier d (torusProduct γ c)‖ =
        ∏ j : D, fejerKernel (L j) (((γ j * (d j : ℝ)) : ℝ) : UnitAddCircle) := by
  rw [fejer_product_fourier, norm_prod]
  apply prod_congr rfl
  intro j _
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (fejer_kernel_nonneg _ _)]

theorem fejer_product_weight_lower_bound {D : Type*} [Fintype D]
    (R : D → ℕ) (hR : ∀ j, 1 ≤ R j) (c : D → ℤ)
    (hc0 : ∀ j, 0 ≤ c j) (hcR : ∀ j, c j ≤ (R j : ℤ)) :
    1 ≤ (2 : ℝ) ^ Fintype.card D * fejerProductWeight (fun j => 2 * R j) c := by
  classical
  have hj (j : D) : 1 ≤ 2 * fejerWeight (2 * R j) (c j) := by
    have hnat : (c j).toNat ≤ R j := by have := hc0 j; have := hcR j; omega
    have h := fejer_weight_ge_half (hR j) hnat
    rw [Int.toNat_of_nonneg (hc0 j)] at h
    linarith
  have h := Finset.one_le_prod₀ (s := (univ : Finset D)) (fun j _ => hj j)
  simpa only [prod_mul_distrib, prod_const, card_univ, fejerProductWeight] using h

theorem mem_fejer_box {D : Type*} [Fintype D]
    (R : D → ℕ) (hR : ∀ j, 1 ≤ R j) (c : D → ℤ)
    (hc0 : ∀ j, 0 ≤ c j) (hcR : ∀ j, c j ≤ (R j : ℤ)) :
    c ∈ fejerBox (fun j => 2 * R j) := by
  classical
  unfold fejerBox
  apply Fintype.mem_piFinset.mpr
  intro j
  have hnat : (c j).toNat ≤ R j := by have := hc0 j; have := hcR j; omega
  have h := mem_fejer_frequencies (hR j) hnat
  simpa only [Int.toNat_of_nonneg (hc0 j)] using h

#print axioms norm_fejer_product_fourier
#print axioms fejer_product_weight_lower_bound

end LambertDigits.Primes.ShortSums
