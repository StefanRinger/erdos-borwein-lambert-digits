import LambertDigits.Resonance.ZeroBlocks.MStarTailFoundations
import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.FarTailCutoff

/-!
# General signed-class far-tail exception density

The foundation module proves the literal signed/absolute
series and majorant comparisons. Here its explicit arithmetic majorant is
identified with the finite prime profile, then the proved fractional
profile estimate supplies a logarithmic cutoff. No tail assumption is added.
-/

noncomputable section
open Filter Finset
open scoped BigOperators Topology Classical

namespace LambertDigits.Resonance.ZeroBlocks

theorem MStarData.majorantProduct_eq_profileProduct {a : ℕ} (d : MStarData a) (n : ℕ) :
    d.majorantProduct n = LambertDigits.Digits.Foundation.Resonant.profileProduct d.majorantProfile n := by
  simp only [MStarData.majorantProduct, LambertDigits.Digits.Foundation.Resonant.profileProduct,
    Nat.support_factorization]

theorem MStarData.majorantProfile_product {a : ℕ} (d : MStarData a) (n : ℕ) :
    (LambertDigits.Digits.Foundation.Resonant.profileProduct d.majorantProfile n : ℝ) =
      (d.majorantBase : ℝ) ^ (∑ p ∈ n.factorization.support, n.factorization p) := by
  rw [← d.majorantProduct_eq_profileProduct]
  exact d.majorantProduct_eq_pow n

theorem MStarData.profile_majorant {a : ℕ} (d : MStarData a) (n : ℕ) :
    |(d.coeff n : ℝ)| ≤ d.C₀ *
      (LambertDigits.Digits.Foundation.Resonant.profileProduct d.majorantProfile n : ℝ) := by
  rw [← d.majorantProduct_eq_profileProduct]
  exact d.majorantProduct_bound n

theorem MStarData.summable_majorantProfile {a B : ℕ} (d : MStarData a) (hB : 2 ≤ B) :
    Summable (fun n : ℕ =>
      (LambertDigits.Digits.Foundation.Resonant.profileProduct d.majorantProfile n : ℝ) / (B : ℝ) ^ n) := by
  apply (d.summable_majorantProduct hB).congr
  intro n
  rw [d.majorantProduct_eq_profileProduct]

theorem MStarData.majorantFarTail_eq_profileFarTail {a : ℕ} (d : MStarData a)
    (B n J : ℕ) :
    d.majorantFarTail B n J = LambertDigits.Digits.Foundation.Resonant.aSeriesFarTail
      (LambertDigits.Digits.Foundation.Resonant.profileProduct d.majorantProfile) B n J := by
  unfold MStarData.majorantFarTail LambertDigits.Digits.Foundation.Resonant.aSeriesFarTail
  apply tsum_congr
  intro q
  rw [d.majorantProduct_eq_profileProduct]

/-- The actual absolute tail is bounded by the genuine summable profile tail. -/
theorem absoluteFarTail_le_profile {a B : ℕ} (d : MStarData a)
    {g : ℕ → ℤ} (hd : ∀ m : ℕ, 0 < m → g m = d.coeff m)
    (hB : 2 ≤ B) (n J : ℕ) :
    absoluteFarTail B g n J ≤ d.C₀ *
      LambertDigits.Digits.Foundation.Resonant.aSeriesFarTail
        (LambertDigits.Digits.Foundation.Resonant.profileProduct d.majorantProfile) B n J := by
  rw [← d.majorantFarTail_eq_profileFarTail]
  exact absoluteFarTail_le_majorant d hd hB n J

/-- General signed-class far-tail error at any eventually larger logarithmic
cutoff. The same exponent works for every base and every fixed threshold. -/
theorem exists_absoluteTail_exponent {a : ℕ} {g : ℕ → ℤ} (hg : IsMStar a g) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧
      ∀ B : ℕ, 2 ≤ B → ∀ δ : ℝ, 0 < δ → ∀ J : ℕ → ℕ,
        (∀ᶠ N : ℕ in atTop,
          LambertDigits.Digits.Foundation.Resonant.logarithmicTailCutoff ((B : ℝ) ^ η) N ≤ J N) →
        Tendsto (fun N : ℕ =>
          dyadicFrequency (fun n => δ ≤ absoluteFarTail B g n (J N)) N)
          atTop (𝓝 0) := by
  obtain ⟨d, hd⟩ := hg
  have hA : (1 : ℝ) ≤ (d.majorantBase : ℝ) := by
    exact_mod_cast (show 1 ≤ d.majorantBase by have := d.two_le_majorantBase; omega)
  obtain ⟨η, hη, hη1, hsmall, hsmallG⟩ :=
    LambertDigits.Digits.Foundation.Resonant.exists_small_fractional_exponent hA hA
  refine ⟨η, hη, hη1, ?_⟩
  intro B hB δ hδ J hJ
  have hthreshold : 0 < δ / (2 * d.C₀) := div_pos hδ (mul_pos (by norm_num) d.C₀_pos)
  have hlimit := LambertDigits.Digits.Foundation.Resonant.profile_farTail_exception_tendsto_zero_of_larger_cutoff
    d.majorantProfile d.majorantProfile_zero hη hη1
    (C := 1) (A := (d.majorantBase : ℝ)) (by norm_num) (Nat.cast_nonneg _)
    (by simpa only [d.majorantProfile_one] using hsmallG) hsmall
    (by intro v hv; simp only [MStarData.majorantProfile, Nat.cast_pow, one_mul, le_refl])
    hB hthreshold J hJ
  apply squeeze_zero' (Eventually.of_forall (fun N => dyadicFrequency_nonneg _ N)) _ hlimit
  exact Eventually.of_forall (fun N => by
    unfold dyadicFrequency
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro n hn
    obtain ⟨hnI, hnTail⟩ := mem_filter.mp hn
    apply mem_filter.mpr
    refine ⟨hnI, ?_⟩
    have hm := absoluteFarTail_le_profile d hd hB n (J N)
    apply (div_lt_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) d.C₀_pos)).mpr
    nlinarith only [hδ, hnTail, hm])

/-- The particular explicit cutoff has vanishing absolute-tail exception density. -/
theorem exists_logarithmic_absoluteTail_cutoff {a B : ℕ} {g : ℕ → ℤ}
    (hB : 2 ≤ B) (hg : IsMStar a g) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ δ : ℝ, 0 < δ →
      Tendsto (fun N : ℕ => dyadicFrequency
        (fun n => δ ≤ absoluteFarTail B g n
          (LambertDigits.Digits.Foundation.Resonant.logarithmicTailCutoff ((B : ℝ) ^ η) N)) N)
        atTop (𝓝 0) := by
  obtain ⟨η, hη, hη1, htail⟩ := exists_absoluteTail_exponent hg
  refine ⟨η, hη, hη1, fun δ hδ => ?_⟩
  exact htail B hB δ hδ _ (Eventually.of_forall (fun N => le_rfl))

#print axioms MStarData.profile_majorant
#print axioms absoluteFarTail_le_profile
#print axioms exists_absoluteTail_exponent
#print axioms exists_logarithmic_absoluteTail_cutoff

end LambertDigits.Resonance.ZeroBlocks
