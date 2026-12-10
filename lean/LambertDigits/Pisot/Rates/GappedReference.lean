import LambertDigits.Pisot.Rates.FiniteMixing
import LambertDigits.Rates.Pisot.EmpiricalWords

/-! # The finite gapped reference law with certified mixing constants

`lem:parry-mixing` and `thm:rate-pisot`: the unchanged actual word
laws use the constants obtained by the certified finite searches.
-/
noncomputable section
open Finset Set Real MeasureTheory LambertDigits.Pisot.Geometry LambertDigits.Pisot.Parry LambertDigits.Rates.Parry LambertDigits.Rates.Pisot
open LambertDigits.Probability LambertDigits.Averages LambertDigits.Foundations.Entropy
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.Pisot.Rates
variable {β x : ℝ}

/-- `thm:rate-pisot`: the finite reference step with the searched constants.
-/
theorem gappedCylinder_product_upper (hβ : IsPisot β) (r g n : ℕ)
    (w : Fin n → Fin r → ℕ) :
    (parryMeasure β).real (gappedCylinder β r g n w) ≤
      (1+searchedMixingConstant hβ*searchedMixingRate hβ^g)^(n-1) *
        ∏ i, (parryMeasure β).real (greedyCylinder β r (w i)) := by
  letI : IsProbabilityMeasure (parryMeasure β) := parryMeasure_isProbabilityMeasure hβ.1
  let F : ℝ := 1+searchedMixingConstant hβ*searchedMixingRate hβ^g
  have hF : 0 ≤ F := by
    have hc := searchedMixingConstant_ge_one hβ
    have ht := (searchedMixingRate_bounds hβ).1
    dsimp only [F]
    positivity
  induction n with
  | zero => simp [gappedCylinder]
  | succ n ih =>
    cases n with
    | zero => simp [gappedCylinder]
    | succ n =>
      have hm := (le_abs_self _).trans
        (searched_greedyCylinder_future_mixing hβ (w 0) g
          (gappedCylinder_measurable β r g (n+1) (fun i => w i.succ)))
      have hu : (parryMeasure β).real (gappedCylinder β r g (n+2) w) ≤
          F * (parryMeasure β).real (greedyCylinder β r (w 0)) *
            (parryMeasure β).real (gappedCylinder β r g (n+1) (fun i => w i.succ)) := by
        change (parryMeasure β).real
          (greedyCylinder β r (w 0) ∩ (betaMap β)^[r+g] ⁻¹'
            gappedCylinder β r g (n+1) (fun i => w i.succ)) ≤ _
        dsimp only [F]
        linarith
      have hh := mul_le_mul_of_nonneg_left (ih (fun i => w i.succ))
        (mul_nonneg hF (measureReal_nonneg : 0 ≤ (parryMeasure β).real (greedyCylinder β r (w 0))))
      apply hu.trans
      convert hh using 1 <;> try rfl
      rw [Fin.prod_univ_succ]
      simp only [Nat.add_sub_cancel, pow_succ]
      dsimp only [F] at *
      ring

/-- `thm:rate-pisot`: the finite reference step with the searched constants.
-/
theorem parryGappedLaw_product_upper (hβ : IsPisot β) (r g n : ℕ)
    (w : Fin n → FiniteGreedyWord β r) :
    (parryGappedLaw hβ r g n).mass w ≤
      (1+searchedMixingConstant hβ*searchedMixingRate hβ^g)^(n-1) *
        (productLaw (fun _ : Fin n => parryWordLaw hβ r)).mass w := by
  rw [parryGappedLaw_mass]
  simpa only [productLaw, parryWordLaw_mass] using
    gappedCylinder_product_upper hβ r g n (fun i j => (w i j).val)

/-- `thm:rate-pisot`: the finite reference step with the searched constants.
-/
theorem parry_projected_blocks_product_upper (hβ : IsPisot β) (ell r g n : ℕ)
    (hfit : ∀ i : Fin n, i.val*(r+g)+r ≤ ell) (w : Fin n → FiniteGreedyWord β r) :
    (imageLaw (parryWordLaw hβ ell) (gappedProjection β ell r g n hfit)).mass w ≤
      (1+searchedMixingConstant hβ*searchedMixingRate hβ^g)^(n-1) *
        (productLaw (fun _ : Fin n => parryWordLaw hβ r)).mass w := by
  rw [image_parryWordLaw_gappedProjection]
  exact parryGappedLaw_product_upper hβ r g n w

/-- `thm:rate-pisot`: the finite reference step with the searched constants.
-/
theorem parry_reference_blocks_mean_kl_bits (hβ : IsPisot β)
    (ell r g n : ℕ) (hn : 0<n)
    (hfit : ∀ i : Fin n, i.val*(r+g)+r≤ell)
    (p : Law (FiniteGreedyWord β ell)) {ε : ℝ}
    (hadm : ∀ w, p.mass w ≠ 0 →
      (greedyCylinder β ell (fun i => (w i).val)).Nonempty)
    (hH : (ell:ℝ)*logb 2 β-(ell:ℝ)*ε ≤ LambertDigits.Averages.finiteEntropy p.mass) :
    ((∑ i, kl (pathMarginal
      (imageLaw p (gappedProjection β ell r g n hfit)).mass i)
      (parryWordLaw hβ r).mass)/log 2)/(n:ℝ) ≤
      ((ell:ℝ)*ε+logb 2 (1/gibbsConstant hβ))/(n:ℝ)+
        logb 2 (1+searchedMixingConstant hβ*searchedMixingRate hβ^g) := by
  have hu : 0≤searchedMixingConstant hβ*searchedMixingRate hβ^g :=
    mul_nonneg (by have := searchedMixingConstant_ge_one hβ; linarith)
      (pow_nonneg (searchedMixingRate_bounds hβ).1.le _)
  exact reference_blocks_mean_kl_bits p (parryWordLaw hβ ell) hn
    (gappedProjection β ell r g n hfit) (fun _=>parryWordLaw hβ r)
    (lt_trans zero_lt_one hβ.1) (gibbsConstant_pos hβ) hu ell
    (fun w hw=>parryWordLaw_gibbs hβ ell w (hadm w hw)) hH
    (parry_projected_blocks_product_upper hβ ell r g n hfit)

/-- `thm:rate-pisot`: the finite reference step with the searched constants.
-/
theorem dyadic_parry_reference_blocks_mean_kl_bits (hβ : IsPisot β)
    (hx : x∈Ico (0:ℝ) 1) (ell r g n : ℕ) (hn : 0<n)
    (hfit : ∀ i : Fin n, i.val*(r+g)+r≤ell) (Y : ℝ) (hY : 1≤Y) {ε : ℝ}
    (hH : (ell:ℝ)*logb 2 β-(ell:ℝ)*ε ≤
      empiricalNamesEntropy (greedyDigit β x) ell Y) :
    ((∑ i, kl (pathMarginal
      (imageLaw (dyadicGreedyLaw β x ell Y hY) (gappedProjection β ell r g n hfit)).mass i)
      (parryWordLaw hβ r).mass)/log 2)/(n:ℝ) ≤
      ((ell:ℝ)*ε+logb 2 (1/gibbsConstant hβ))/(n:ℝ)+
        logb 2 (1+searchedMixingConstant hβ*searchedMixingRate hβ^g) := by
  apply parry_reference_blocks_mean_kl_bits hβ ell r g n hn hfit
    (dyadicGreedyLaw β x ell Y hY)
    (dyadicGreedyLaw_admissible (le_trans zero_le_one hβ.1.le) hx ell Y hY)
  rwa [dyadicGreedyLaw_entropy (le_trans zero_le_one hβ.1.le) hx]

end LambertDigits.Pisot.Rates

#print axioms LambertDigits.Pisot.Rates.gappedCylinder_product_upper
#print axioms LambertDigits.Pisot.Rates.parryGappedLaw_product_upper
#print axioms LambertDigits.Pisot.Rates.parry_projected_blocks_product_upper
#print axioms LambertDigits.Pisot.Rates.parry_reference_blocks_mean_kl_bits
#print axioms LambertDigits.Pisot.Rates.dyadic_parry_reference_blocks_mean_kl_bits
