import LambertDigits.NumberFields.Binary.TwistedIdeals.EulerLog
import LambertDigits.NumberFields.Binary.QuadraticCharacterSplitting
import LambertDigits.NumberFields.Binary.CommonCompositum
import LambertDigits.Applications.Classical.IdealsMertens

/-! # Qualitative cancellation using the actual quadratic compositum -/
noncomputable section
open LambertDigits.Applications.Classical Finset Filter
open scoped Classical Topology
namespace LambertDigits.NumberFields.Binary.TwistedIdeals
variable (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K]
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsQuadratic)

def twistedSplitExceptions : Finset ℕ := quadraticCharacterExceptions q χ ∪
  commonCompositumExceptions K (quadraticCharacterField q χ)

include hχ

theorem twistedSplitPrimeTerm_eq_difference {p : ℕ} (hp : p.Prime)
    (hgood : p ∉ twistedSplitExceptions K χ) (s : ℝ) :
    twistedSplitPrimeTerm K χ s ⟨p, hp⟩ =
      2 * (if p ∈ idealCompletelySplitPrimes (commonCompositum K (quadraticCharacterField q χ))
        then (p : ℝ) ^ (-s) else 0) -
      (if p ∈ idealCompletelySplitPrimes K then (p : ℝ) ^ (-s) else 0) := by
  have hQ : p ∉ quadraticCharacterExceptions q χ := fun h => hgood (mem_union_left _ h)
  have hC : p ∉ commonCompositumExceptions K (quadraticCharacterField q χ) :=
    fun h => hgood (mem_union_right _ h)
  have hsplit := commonCompositum_split_iff K (quadraticCharacterField q χ) hp hC
  have hchar := quadraticCharacter_split_iff q χ hp hQ
  have hcop : p.Coprime q := hp.coprime_iff_not_dvd.mpr (by
    intro hd
    exact hQ (mem_union_left _ (Nat.mem_primeFactors.mpr ⟨hp, hd, NeZero.ne q⟩)))
  have hnz : χ (p : ZMod q) ≠ 0 := MulChar.apply_ne_zero_iff.mpr ((ZMod.isUnit_iff_coprime p q).mpr hcop)
  rcases (hχ (p : ZMod q)).resolve_left hnz with hc | hc
  · simp [twistedSplitPrimeTerm, hsplit, hchar, hc, realCharacter]
    split_ifs <;> ring
  · have hnot : χ (p : ZMod q) ≠ 1 := by rw [hc]; norm_num
    simp [twistedSplitPrimeTerm, hsplit, hchar, hc, hnot, realCharacter]
    norm_num
    split_ifs <;> ring

theorem twistedSplitSum_difference_bounded :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 1 < s →
      |(∑' p : Nat.Primes, twistedSplitPrimeTerm K χ s p) -
        (2 * selectedPrimeDirichletSum
          (idealCompletelySplitPrimes (commonCompositum K (quadraticCharacterField q χ))) s -
          selectedPrimeDirichletSum (idealCompletelySplitPrimes K) s)| ≤ C := by
  let F := quadraticCharacterField q χ
  let E := commonCompositum K F
  let majorant : Nat.Primes → ℝ := fun p => if (p : ℕ) ∈ twistedSplitExceptions K χ then 4 else 0
  have hm : Summable majorant := by
    apply (show Summable (fun p : ℕ => if p ∈ twistedSplitExceptions K χ then (4 : ℝ) else 0) from
      summable_of_ne_finset_zero (s := twistedSplitExceptions K χ) (fun p hp => by simp [hp])).subtype
  refine ⟨∑' p, majorant p, tsum_nonneg (fun p => by simp only [majorant]; split_ifs <;> norm_num), ?_⟩
  intro s hs
  let e : Nat.Primes → ℝ := fun p => twistedSplitPrimeTerm K χ s p -
    (2 * (if (p : ℕ) ∈ idealCompletelySplitPrimes E then ((p : ℕ) : ℝ) ^ (-s) else 0) -
      (if (p : ℕ) ∈ idealCompletelySplitPrimes K then ((p : ℕ) : ℝ) ^ (-s) else 0))
  have he : ∀ p : Nat.Primes, ‖e p‖ ≤ majorant p := by
    intro p
    by_cases hgood : (p : ℕ) ∉ twistedSplitExceptions K χ
    · have h := twistedSplitPrimeTerm_eq_difference K χ hχ p.2 hgood s
      change twistedSplitPrimeTerm K χ s p = _ at h
      simp only [e, F, E, h, majorant, if_neg hgood, sub_self, norm_zero, le_refl]
    · have hmem : (p : ℕ) ∈ twistedSplitExceptions K χ := not_not.mp hgood
      have hp := prime_rpow_neg_pos_le_half p.2 hs.le
      have hc := realCharacter_abs_le_one χ hχ ((p : ℕ) : ZMod q)
      have ht : |realCharacter χ ((p : ℕ) : ZMod q) * ((p : ℕ) : ℝ) ^ (-s)| ≤ 1 / 2 :=
        (twistedPrimeRatio_abs_le χ hχ s p).trans hp.2
      rw [abs_le] at ht
      simp only [e, majorant, if_pos hmem, Real.norm_eq_abs, twistedSplitPrimeTerm]
      split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  have hh := tsum_of_norm_bounded hm.hasSum he
  have hE := idealSplitPrimeTerm_summable E hs
  have hK := idealSplitPrimeTerm_summable K hs
  rw [show (∑' p, e p) = (∑' p, twistedSplitPrimeTerm K χ s p) -
      (2 * selectedPrimeDirichletSum (idealCompletelySplitPrimes E) s -
        selectedPrimeDirichletSum (idealCompletelySplitPrimes K) s) by
    rw [show e = (fun p => twistedSplitPrimeTerm K χ s p) -
      ((2 : ℝ) • (fun p : Nat.Primes => if (p : ℕ) ∈ idealCompletelySplitPrimes E then ((p : ℕ) : ℝ) ^ (-s) else 0) -
        (fun p : Nat.Primes => if (p : ℕ) ∈ idealCompletelySplitPrimes K then ((p : ℕ) : ℝ) ^ (-s) else 0)) by
          ext p; simp [e, smul_eq_mul]]
    simp only [Pi.sub_apply, Pi.smul_apply]
    rw [(twistedSplitPrimeTerm_summable K χ hχ hs).tsum_sub ((hE.const_smul (2 : ℝ)).sub hK),
      (hE.const_smul (2 : ℝ)).tsum_sub hK]
    simp only [smul_eq_mul, tsum_mul_left, selectedPrimeDirichletSum], Real.norm_eq_abs] at hh
  exact hh

theorem twistedRealSeries_log_bounded_of_no_quadratic_embedding (hnon : χ ≠ 1)
    (hnot : ¬ Nonempty (quadraticCharacterField q χ →ₐ[ℚ] K)) :
    ∃ C : ℝ, ∀ᶠ s : ℝ in 𝓝[>] 1, Real.log (twistedRealSeries K χ s) ≤ C := by
  let F := quadraticCharacterField q χ
  let E := commonCompositum K F
  have hdegree : Module.finrank ℚ E = 2 * Module.finrank ℚ K :=
    commonCompositum_quadratic_degree K F (quadraticCharacterField_degree q χ hχ hnon) hnot
  obtain ⟨CE, hCE, hE⟩ := idealCompletelySplitPrimes_primeAbelBound E
  obtain ⟨CK, hCK, hK⟩ := idealCompletelySplitPrimes_primeAbelBound K
  obtain ⟨CF, hCF, hF⟩ := twistedSplitSum_difference_bounded K χ hχ
  obtain ⟨CL, hCL, hL⟩ := twistedRealSeries_log_split_error K χ hχ
  refine ⟨CL + (Module.finrank ℚ K : ℝ) * (CF + 2 * CE + CK), ?_⟩
  filter_upwards [hE, hK, self_mem_nhdsWithin] with s he hk hs
  have hf := hF s hs
  have hl := hL s hs
  have hd : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  have hcancel : (2 : ℝ) * (1 / (Module.finrank ℚ E : ℝ)) = 1 / (Module.finrank ℚ K : ℝ) := by
    rw [hdegree, Nat.cast_mul, Nat.cast_ofNat]
    field_simp
  rw [abs_le] at he hk hf hl
  have hbound : (∑' p : Nat.Primes, twistedSplitPrimeTerm K χ s p) ≤ CF + 2 * CE + CK := by
    nlinarith [he.1, he.2, hk.1, hk.2, hf.2,
      congrArg (fun t : ℝ => t * Real.log (1 / (s - 1))) hcancel]
  nlinarith [hl.2, mul_le_mul_of_nonneg_left hbound hd.le]

end LambertDigits.NumberFields.Binary.TwistedIdeals
