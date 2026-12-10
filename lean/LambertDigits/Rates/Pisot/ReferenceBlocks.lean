import LambertDigits.Rates.Pisot.GappedLaw

/-! Reference-block estimate for the actual greedy Pisot reference.
The only source assumptions are admissible words and their stated
entropy lower bound. The Gibbs and mixing inputs are proved above. -/
noncomputable section
open Finset Real LambertDigits.Probability LambertDigits.Averages LambertDigits.Rates.Parry LambertDigits.Pisot.Geometry
open scoped Classical
namespace LambertDigits.Rates.Pisot
variable {β : ℝ}

theorem parry_reference_blocks_mean_kl_bits (hβ : IsPisot β)
    (ell r g n : ℕ) (hn : 0<n)
    (hfit : ∀ i : Fin n, i.val*(r+g)+r≤ell)
    (p : Law (FiniteGreedyWord β ell)) {ε : ℝ}
    (hadm : ∀ w, p.mass w ≠ 0 →
      (greedyCylinder β ell (fun i => (w i).val)).Nonempty)
    (hH : (ell:ℝ)*logb 2 β-(ell:ℝ)*ε ≤ finiteEntropy p.mass) :
    ((∑ i, kl (pathMarginal
      (imageLaw p (gappedProjection β ell r g n hfit)).mass i)
      (parryWordLaw hβ r).mass)/log 2)/(n:ℝ) ≤
      ((ell:ℝ)*ε+logb 2 (1/gibbsConstant hβ))/(n:ℝ)+
        logb 2 (1+parryMixingConstant hβ*parryMixingRate hβ^g) := by
  have hu : 0≤parryMixingConstant hβ*parryMixingRate hβ^g :=
    mul_nonneg (by have := parryMixingConstant_ge_one hβ; linarith)
      (pow_nonneg (parryMixingRate_bounds hβ).1.le _)
  exact reference_blocks_mean_kl_bits p (parryWordLaw hβ ell) hn
    (gappedProjection β ell r g n hfit) (fun _=>parryWordLaw hβ r)
    (lt_trans zero_lt_one hβ.1) (gibbsConstant_pos hβ) hu ell
    (fun w hw=>parryWordLaw_gibbs hβ ell w (hadm w hw)) hH
    (parry_projected_blocks_product_upper hβ ell r g n hfit)

/-- Actual admissibility makes the entire empirical source absolutely
continuous with respect to the true Parry word law. -/
theorem parry_absoluteContinuous_of_admissible (hβ : IsPisot β) (ell : ℕ)
    (p : Law (FiniteGreedyWord β ell))
    (hadm : ∀ w, p.mass w ≠ 0 →
      (greedyCylinder β ell (fun i => (w i).val)).Nonempty) :
    absoluteContinuous p.mass (parryWordLaw hβ ell).mass := by
  intro w hw
  exact ne_of_gt ((div_pos (gibbsConstant_pos hβ)
    (pow_pos (lt_trans zero_lt_one hβ.1) ell)).trans_le
      (parryWordLaw_gibbs hβ ell w (hadm w hw)))

#print axioms parry_reference_blocks_mean_kl_bits
end LambertDigits.Rates.Pisot
