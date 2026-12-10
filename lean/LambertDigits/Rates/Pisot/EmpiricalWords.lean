import LambertDigits.Rates.Pisot.ReferenceBlocks
import LambertDigits.Rates.Parry.SampleLaws
import LambertDigits.Rates.BlockMixture

/-! Actual dyadic greedy-word laws, entropy, admissibility and gapped marginals. -/
noncomputable section
open Finset Set Real LambertDigits.Pisot.Geometry LambertDigits.Pisot.Parry LambertDigits.Probability LambertDigits.Averages LambertDigits.Foundations.Entropy LambertDigits.Rates.Parry
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.Rates.Pisot
variable {β x : ℝ}

/-- The literal empirical greedy-word law on the actual dyadic positions. -/
def dyadicGreedyLaw (β x : ℝ) (r : ℕ) (Y : ℝ) (hY : 1≤Y) : Law (FiniteGreedyWord β r) :=
  sampleLaw (dyadicSample Y hY) (fun m=>finiteGreedyWord β r m x)

theorem finiteGreedyWord_eq_finName (hβ : 0≤β) (hx : x∈Ico (0:ℝ) 1) (r : ℕ) :
    (fun m=>finiteGreedyWord β r m x) =
      finName (greedyDigit β x) (fun n=>Nat.lt_succ_of_le
        (greedyDigit_le_floor hβ ⟨hx.1,hx.2.le⟩ n)) r := by
  funext m j
  apply Fin.ext
  exact finiteGreedyWord_val hβ hx r m j

theorem dyadicGreedyLaw_entropy (hβ : 0≤β) (hx : x∈Ico (0:ℝ) 1)
    (r : ℕ) (Y : ℝ) (hY : 1≤Y) :
    LambertDigits.Averages.finiteEntropy (dyadicGreedyLaw β x r Y hY).mass =
      empiricalNamesEntropy (greedyDigit β x) r Y := by
  change LambertDigits.Averages.finiteEntropy ((dyadicSample Y hY).law (fun m=>finiteGreedyWord β r m x)) = _
  rw [←Sample.H_eq_finiteEntropy,finiteGreedyWord_eq_finName hβ hx,
    sample_finName_entropy,←empirical_names_entropy_eq_dyadic_sample]

theorem dyadicGreedyLaw_mass (hβ : 0≤β) (hx : x∈Ico (0:ℝ) 1)
    (r : ℕ) (Y : ℝ) (hY : 1≤Y) (w : FiniteGreedyWord β r) :
    (dyadicGreedyLaw β x r Y hY).mass w =
      wordFrequency (greedyDigit β x) r Y (fun j=>(w j).val) := by
  rw [wordFrequency_eq_sample _ _ hY]
  change (dyadicSample Y hY).law (fun m=>finiteGreedyWord β r m x) w = _
  rw [finiteGreedyWord_eq_finName hβ hx]
  exact sample_finName_law _ _ _ _ w

/-- Every positive empirical atom is an actual admissible cylinder. -/
theorem sample_greedyWord_admissible (hβ : 0≤β) (hx : x∈Ico (0:ℝ) 1)
    (S : Sample ℕ) (r : ℕ) (shift : ℕ→ℕ) (w : FiniteGreedyWord β r)
    (hw : S.law (fun m=>finiteGreedyWord β r (shift m) x) w ≠ 0) :
    (greedyCylinder β r (fun j=>(w j).val)).Nonempty := by
  obtain ⟨m,hm,he,_⟩ := S.exists_of_law_pos _
    (lt_of_le_of_ne (S.law_nonneg _ _) hw.symm)
  refine ⟨(betaMap β)^[shift m] x,betaMap_iterate_mem_Ico β hx _,?_⟩
  rw [greedyWord_iterate,Nat.zero_add]
  exact (finiteGreedyWord_fiber_iff hβ hx r (shift m) w).mp he

theorem dyadicGreedyLaw_admissible (hβ : 0≤β) (hx : x∈Ico (0:ℝ) 1)
    (r : ℕ) (Y : ℝ) (hY : 1≤Y) (w : FiniteGreedyWord β r)
    (hw : (dyadicGreedyLaw β x r Y hY).mass w ≠ 0) :
    (greedyCylinder β r (fun j=>(w j).val)).Nonempty :=
  sample_greedyWord_admissible hβ hx (dyadicSample Y hY) r id w hw

theorem dyadicGreedyLaw_absoluteContinuous (hβ : IsPisot β) (hx : x∈Ico (0:ℝ) 1)
    (r : ℕ) (Y : ℝ) (hY : 1≤Y) :
    absoluteContinuous (dyadicGreedyLaw β x r Y hY).mass (parryWordLaw hβ r).mass :=
  parry_absoluteContinuous_of_admissible hβ r _
    (dyadicGreedyLaw_admissible (le_trans zero_le_one hβ.1.le) hx r Y hY)

theorem gappedProjection_finiteGreedyWord_shift (β x : ℝ) (ell r g n : ℕ)
    (hfit : ∀ i : Fin n, i.val*(r+g)+r≤ell) (m : ℕ) :
    gappedProjection β ell r g n hfit (finiteGreedyWord β ell m x) =
      fun i=>finiteGreedyWord β r (m+i.val*(r+g)) x := by
  funext i j
  simp only [gappedProjection, finiteGreedyWord, Nat.add_assoc]

/-- Each marginal is the literal empirical word at its shifted positions. -/
theorem dyadic_gapped_marginal (ell r g n : ℕ)
    (hfit : ∀ i : Fin n, i.val*(r+g)+r≤ell) (Y : ℝ) (hY : 1≤Y)
    (i : Fin n) (w : FiniteGreedyWord β r) :
    pathMarginal (imageLaw (dyadicGreedyLaw β x ell Y hY)
      (gappedProjection β ell r g n hfit)).mass i w =
      (dyadicSample Y hY).law (fun m=>finiteGreedyWord β r (m+i.val*(r+g)) x) w := by
  rw [dyadicGreedyLaw,marginal_image_sampleLaw]
  simp only [gappedProjection_finiteGreedyWord_shift]

theorem dyadic_gapped_marginal_absoluteContinuous (hβ : IsPisot β)
    (hx : x∈Ico (0:ℝ) 1) (ell r g n : ℕ)
    (hfit : ∀ i : Fin n, i.val*(r+g)+r≤ell) (Y : ℝ) (hY : 1≤Y) (i : Fin n) :
    absoluteContinuous (pathMarginal (imageLaw (dyadicGreedyLaw β x ell Y hY)
      (gappedProjection β ell r g n hfit)).mass i) (parryWordLaw hβ r).mass := by
  intro w hw
  rw [dyadic_gapped_marginal] at hw
  exact ne_of_gt ((div_pos (gibbsConstant_pos hβ)
    (pow_pos (lt_trans zero_lt_one hβ.1) r)).trans_le
      (parryWordLaw_gibbs hβ r w (sample_greedyWord_admissible
        (le_trans zero_le_one hβ.1.le) hx (dyadicSample Y hY) r _ w hw)))

/-- Reference-block estimate specialized to the actual dyadic greedy orbit,
with all reference and support hypotheses discharged. -/
theorem dyadic_parry_reference_blocks_mean_kl_bits (hβ : IsPisot β)
    (hx : x∈Ico (0:ℝ) 1) (ell r g n : ℕ) (hn : 0<n)
    (hfit : ∀ i : Fin n, i.val*(r+g)+r≤ell) (Y : ℝ) (hY : 1≤Y) {ε : ℝ}
    (hH : (ell:ℝ)*logb 2 β-(ell:ℝ)*ε ≤
      empiricalNamesEntropy (greedyDigit β x) ell Y) :
    ((∑ i, kl (pathMarginal
      (imageLaw (dyadicGreedyLaw β x ell Y hY) (gappedProjection β ell r g n hfit)).mass i)
      (parryWordLaw hβ r).mass)/log 2)/(n:ℝ) ≤
      ((ell:ℝ)*ε+logb 2 (1/gibbsConstant hβ))/(n:ℝ)+
        logb 2 (1+parryMixingConstant hβ*parryMixingRate hβ^g) := by
  apply parry_reference_blocks_mean_kl_bits hβ ell r g n hn hfit
    (dyadicGreedyLaw β x ell Y hY)
    (dyadicGreedyLaw_admissible (le_trans zero_le_one hβ.1.le) hx ell Y hY)
  rwa [dyadicGreedyLaw_entropy (le_trans zero_le_one hβ.1.le) hx]

#print axioms dyadic_parry_reference_blocks_mean_kl_bits
#print axioms dyadic_gapped_marginal_absoluteContinuous
end LambertDigits.Rates.Pisot
