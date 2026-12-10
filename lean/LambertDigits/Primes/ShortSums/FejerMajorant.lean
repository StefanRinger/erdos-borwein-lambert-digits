import LambertDigits.Primes.ShortSums.FejerMultidimensional
import LambertDigits.Primes.ShortSums.KorobovFourierDual

/-! # Replacing the frequency box by a positive finite majorant -/

noncomputable section
open Finset Complex
open scoped BigOperators

namespace LambertDigits.Primes.ShortSums

theorem fejer_frequency_sum_le {I D : Type*} [Fintype I] [Fintype D]
    (g : I → D → ℤ) (ε : I → ℂ) (hε : ∀ i, ‖ε i‖ ≤ 1) (s : ℕ)
    (γ : D → ℝ) (R : D → ℕ) (hR : ∀ j, 1 ≤ R j)
    (T : Finset (D → ℤ))
    (hT0 : ∀ c ∈ T, ∀ j, 0 ≤ c j)
    (hTR : ∀ c ∈ T, ∀ j, c j ≤ (R j : ℤ)) :
    (∑ c ∈ T, ‖∑ i : I, ε i * UnitAddTorus.mFourier c (torusProduct γ (g i))‖ ^ (2 * s)) ≤
      (2 : ℝ) ^ Fintype.card D * (frequencyEnergy g s : ℝ) *
        ∑ d ∈ differenceFrequencies g s,
          ∏ j : D, fejerKernel (2 * R j) (((γ j * (d j : ℝ)) : ℝ) : UnitAddCircle) := by
  classical
  let F := fejerBox (fun j => 2 * R j)
  let w := fejerProductWeight (fun j => 2 * R j)
  let X : (D → ℤ) → ℝ := fun c =>
    ‖∑ i : I, ε i * UnitAddTorus.mFourier (g i) (torusProduct γ c)‖ ^ (2 * s)
  have hX (c : D → ℤ) : 0 ≤ X c := pow_nonneg (norm_nonneg _) _
  have hTF : T ⊆ F := fun c hc => mem_fejer_box R hR c (hT0 c hc) (hTR c hc)
  have hpoint (c : D → ℤ) (hc : c ∈ T) : X c ≤ (2 : ℝ) ^ Fintype.card D * (w c * X c) := by
    have h := mul_le_mul_of_nonneg_right
      (fejer_product_weight_lower_bound R hR c (hT0 c hc) (hTR c hc)) (hX c)
    simpa only [one_mul, mul_assoc] using h
  have hdual := weighted_moment_fourier_le g ε hε s F w
    (fun c _ => fejer_product_weight_nonneg _ c) (torusProduct γ)
  dsimp [F, w] at hdual
  simp_rw [norm_fejer_product_fourier] at hdual
  have hV (c : D → ℤ) :
      (∑ i : I, ε i * UnitAddTorus.mFourier c (torusProduct γ (g i))) =
        ∑ i : I, ε i * UnitAddTorus.mFourier (g i) (torusProduct γ c) := by
    apply sum_congr rfl
    intro i _
    rw [m_fourier_torus_product_symm γ c (g i)]
  simp_rw [hV]
  change (∑ c ∈ T, X c) ≤ _
  calc
    _ ≤ ∑ c ∈ T, (2 : ℝ) ^ Fintype.card D * (w c * X c) := sum_le_sum hpoint
    _ = (2 : ℝ) ^ Fintype.card D * ∑ c ∈ T, w c * X c := (mul_sum _ _ _).symm
    _ ≤ (2 : ℝ) ^ Fintype.card D * ∑ c ∈ F, w c * X c := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact sum_le_sum_of_subset_of_nonneg hTF
        (fun c _ _ => mul_nonneg (fejer_product_weight_nonneg _ c) (hX c))
    _ ≤ (2 : ℝ) ^ Fintype.card D * ((frequencyEnergy g s : ℝ) *
        ∑ d ∈ differenceFrequencies g s,
          ∏ j : D, fejerKernel (2 * R j) (((γ j * (d j : ℝ)) : ℝ) : UnitAddCircle)) :=
      mul_le_mul_of_nonneg_left hdual (by positivity)
    _ = _ := by ring

theorem sum_difference_prod_le {I D : Type*} [Fintype I] [Fintype D]
    (g : I → D → ℤ) (s : ℕ) (Q : D → Finset ℤ) (F : D → ℤ → ℝ)
    (hF : ∀ j d, 0 ≤ F j d)
    (hQ : ∀ d ∈ differenceFrequencies g s, ∀ j, d j ∈ Q j) :
    (∑ d ∈ differenceFrequencies g s, ∏ j : D, F j (d j)) ≤
      ∏ j : D, ∑ d ∈ Q j, F j d := by
  classical
  rw [Finset.prod_univ_sum]
  apply sum_le_sum_of_subset_of_nonneg
  · intro d hd
    exact Fintype.mem_piFinset.mpr (hQ d hd)
  · intro d _ _
    exact prod_nonneg fun j _ => hF j (d j)

#print axioms fejer_frequency_sum_le
#print axioms sum_difference_prod_le

end LambertDigits.Primes.ShortSums
