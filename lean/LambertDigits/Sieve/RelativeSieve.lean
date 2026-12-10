import LambertDigits.Arithmetic.Model.ModelBandError

/-!
# Assembling the relative Hooley sieve

Finite quantitative statements. Arithmetic counting errors appear as
explicit hypotheses; application to the actual sample is separate.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Sieve.RelativeSieve

/-- The product of relative band errors. -/
theorem prod_one_add_le_exp_sum {ι : Type*} (s : Finset ι) (e : ι → ℝ)
    (he : ∀ i ∈ s, 0 ≤ e i) :
    (∏ i ∈ s, (1 + e i)) ≤ Real.exp (∑ i ∈ s, e i) := by
  rw [Real.exp_sum]
  apply Finset.prod_le_prod₀
  · intro i hi
    linarith [he i hi]
  · intro i hi
    simpa [add_comm] using Real.add_one_le_exp (e i)

/-- Relative bounds for the upper product and all Hooley corrections. -/
theorem band_products_relative {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (V U B e : ι → ℝ) (ε : ℝ)
    (hV : ∀ i ∈ s, 0 ≤ V i)
    (he : ∀ i ∈ s, 0 ≤ e i)
    (hUlo : ∀ i ∈ s, V i ≤ U i)
    (hUhi : ∀ i ∈ s, U i ≤ V i * (1 + e i))
    (hB : ∀ i ∈ s, B i ≤ V i * e i)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hsum : (∑ i ∈ s, e i) ≤ ε / 3) :
    (∏ i ∈ s, V i) ≤ (∏ i ∈ s, U i) ∧
      (∏ i ∈ s, U i) ≤ (∏ i ∈ s, V i) * (1 + ε / 2) ∧
      (∑ i ∈ s, B i * ∏ j ∈ s.erase i, U j) ≤
        (∏ i ∈ s, V i) * (ε / 2) := by
  have hU : ∀ i ∈ s, 0 ≤ U i := fun i hi => (hV i hi).trans (hUlo i hi)
  have hVprod : 0 ≤ ∏ i ∈ s, V i := Finset.prod_nonneg hV
  have hexp : Real.exp (∑ i ∈ s, e i) ≤ 1 + ε / 2 :=
    (Real.exp_le_exp.mpr hsum).trans
      (LambertDigits.Arithmetic.Model.ModelBandError.exp_third_le_one_add_half hε0 hε1)
  have hUprod : (∏ i ∈ s, U i) ≤ (∏ i ∈ s, V i) * (1 + ε / 2) := by
    calc
      _ ≤ ∏ i ∈ s, V i * (1 + e i) := Finset.prod_le_prod₀ hU hUhi
      _ = (∏ i ∈ s, V i) * ∏ i ∈ s, (1 + e i) := Finset.prod_mul_distrib
      _ ≤ (∏ i ∈ s, V i) * Real.exp (∑ i ∈ s, e i) :=
        mul_le_mul_of_nonneg_left (prod_one_add_le_exp_sum s e he) hVprod
      _ ≤ _ := mul_le_mul_of_nonneg_left hexp hVprod
  refine ⟨Finset.prod_le_prod₀ hV hUlo, hUprod, ?_⟩
  have hterm (i : ι) (hi : i ∈ s) :
      B i * (∏ j ∈ s.erase i, U j) ≤
        (∏ j ∈ s, V j) * e i * Real.exp (∑ j ∈ s, e j) := by
    have herase : ∀ j ∈ s.erase i, j ∈ s := fun j hj => Finset.mem_of_mem_erase hj
    have hrem : (∏ j ∈ s.erase i, (1 + e j)) ≤ Real.exp (∑ j ∈ s, e j) := by
      calc
        _ ≤ Real.exp (∑ j ∈ s.erase i, e j) :=
          prod_one_add_le_exp_sum _ e (fun j hj => he j (herase j hj))
        _ ≤ _ := Real.exp_le_exp.mpr
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i s)
            (fun j hj _ => he j hj))
    calc
      _ ≤ (V i * e i) * (∏ j ∈ s.erase i, U j) :=
        mul_le_mul_of_nonneg_right (hB i hi)
          (Finset.prod_nonneg (fun j hj => hU j (herase j hj)))
      _ ≤ (V i * e i) * ∏ j ∈ s.erase i, V j * (1 + e j) :=
        mul_le_mul_of_nonneg_left
          (Finset.prod_le_prod₀ (fun j hj => hU j (herase j hj))
            (fun j hj => hUhi j (herase j hj))) (mul_nonneg (hV i hi) (he i hi))
      _ = (∏ j ∈ s, V j) * e i * ∏ j ∈ s.erase i, (1 + e j) := by
        rw [Finset.prod_mul_distrib, ← Finset.mul_prod_erase s V hi]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hrem (mul_nonneg hVprod (he i hi))
  calc
    _ ≤ ∑ i ∈ s, (∏ j ∈ s, V j) * e i * Real.exp (∑ j ∈ s, e j) :=
      Finset.sum_le_sum hterm
    _ = (∏ j ∈ s, V j) * ((∑ i ∈ s, e i) * Real.exp (∑ j ∈ s, e j)) := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      ring
    _ ≤ (∏ j ∈ s, V j) * ((ε / 3) * Real.exp (1 / 3 : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ hVprod
      exact mul_le_mul hsum
        (Real.exp_le_exp.mpr (hsum.trans (by linarith)))
        (Real.exp_nonneg _) (by linarith)
    _ ≤ (∏ j ∈ s, V j) * (ε / 2) :=
      mul_le_mul_of_nonneg_left
        (LambertDigits.Arithmetic.Model.ModelBandError.third_mul_exp_one_third_le_half hε0) hVprod

/-- The arithmetic Hooley conclusion with exactly (|s|+1) comparison errors. -/
theorem hooley_relative {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (V U B e : ι → ℝ) (ε X D y f : ℝ) (fi : ι → ℝ)
    (hV : ∀ i ∈ s, 0 ≤ V i)
    (he : ∀ i ∈ s, 0 ≤ e i)
    (hUlo : ∀ i ∈ s, V i ≤ U i)
    (hUhi : ∀ i ∈ s, U i ≤ V i * (1 + e i))
    (hB : ∀ i ∈ s, B i ≤ V i * e i)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hsum : (∑ i ∈ s, e i) ≤ ε / 3)
    (hX : 0 ≤ X) (hD : 0 ≤ D)
    (hyl : f - ∑ i ∈ s, fi i ≤ y) (hyu : y ≤ f)
    (hf : |f - X * ∏ i ∈ s, U i| ≤ D)
    (hfi : ∀ i ∈ s,
      |fi i - X * (B i * ∏ j ∈ s.erase i, U j)| ≤ D) :
    |y - X * ∏ i ∈ s, V i| ≤
      (ε / 2) * X * (∏ i ∈ s, V i) + ((s.card : ℝ) + 1) * D := by
  obtain ⟨hlo, hhi, hcor⟩ := band_products_relative s V U B e ε
    hV he hUlo hUhi hB hε0 hε1 hsum
  have hfl := (abs_le.mp hf).1
  have hfu := (abs_le.mp hf).2
  have hmainlo := mul_le_mul_of_nonneg_left hlo hX
  have hmainhi := mul_le_mul_of_nonneg_left hhi hX
  have hcorsum : (∑ i ∈ s, fi i) ≤
      X * (∑ i ∈ s, B i * ∏ j ∈ s.erase i, U j) + (s.card : ℝ) * D := by
    calc
      _ ≤ ∑ i ∈ s, (X * (B i * ∏ j ∈ s.erase i, U j) + D) := by
        apply Finset.sum_le_sum
        intro i hi
        linarith [(abs_le.mp (hfi i hi)).2]
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp
  have hcorscaled := mul_le_mul_of_nonneg_left hcor hX
  have hcardD : 0 ≤ (s.card : ℝ) * D := mul_nonneg (Nat.cast_nonneg _) hD
  apply abs_le.mpr
  constructor <;> nlinarith

#print axioms band_products_relative
#print axioms hooley_relative

end LambertDigits.Sieve.RelativeSieve
