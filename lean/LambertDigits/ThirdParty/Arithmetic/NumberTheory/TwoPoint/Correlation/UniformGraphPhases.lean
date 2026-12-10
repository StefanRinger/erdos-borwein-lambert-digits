/- Module paths and namespaces were relocated; see PROVENANCE.md. -/

import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.FullPaddingGraph
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.FullPaddingUncut
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.UniformMass
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.FullPaddingScale
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Circuits.BravermanDepth22Theorem

/-! # Uniform numerical phases with a small arithmetic padding supply
-/

namespace LambertDigits.Correlation.Construction

open LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations Finset Filter
open scoped Classical

/-- A, W, τ and C are absolute. The arithmetic supplies omit all primes at
most L; the internal trace theorem retains its full padding supply. Phases
depend only on the numerical bin/tuple/padding index, never on an origin.
The proof uses the already proved OpenAI prime and circuit inputs. -/
theorem uniform_truncated_phased_graph :
    ∃ (A : ℕ) (W τ C : ℝ),
      1000 ≤ A ∧ 10 ≤ W ∧ 0 < τ ∧ τ ≤ 1 / 100 ∧ 0 < C ∧
      ∀ᶠ L : ℝ in atTop,
      ∀ (h : ℕ), 0 < h → (h : ℝ) ≤ L ^ (1 / 100 : ℝ) →
      ∀ _hL : 1 ≤ L,
      let J := primeSupplyCount W L
      let η := Real.exp (-(J : ℝ))
      let bins := paddingBinIndices L η
      let P := centeredPrimeBands (sievePrimesUpTo L)
        (L ^ (199 / 200 : ℝ)) W J
      let Q := paddingPrimeSupply (sievePrimesUpTo L) L
      let R := boundedPaddingDivisors Q ⌊100 * Real.log L⌋₊
      ∀ eligible : ℤ → ℕ → ℕ → Prop,
        (∀ j ∈ bins, ∀ d q, eligible j d q → PaddingPairEligible L η d q) →
        (∀ j ∈ bins, ∀ d q, eligible j d q → 0 < d ∧ 0 < q) →
        (∀ j ∈ bins, ∀ d q, eligible j d q → actualPaddingBin η (Real.log d) j q) →
      ∀ (F G : ℤ → ℂ), (∀ n, ‖F n‖ ≤ 1) → (∀ n, ‖G n‖ ≤ 1) →
      ∀ (N : ℤ → ℕ) (v : ℤ → ℂ) (ξ : ℤ → ℕ → ℕ → ℂ),
        (∀ j ∈ bins, Real.exp (L ^ A / 2) ≤ (N j : ℝ)) →
        (∀ j ∈ bins, ‖v j‖ ≤ 1) →
        (∀ i ∈ graphPhaseIndices bins P R, ‖ξ i.1 i.2.1 i.2.2‖ ≤ 1) →
      ‖∑ i ∈ graphPhaseIndices bins P R,
          ξ i.1 i.2.1 i.2.2 *
            graphPhaseAtom R eligible h (fun _ _ _ => True) F G N v i‖ /
        totalPaddingBinMass (primeTupleDivisors P) Q L η ≤ C * L ^ (-τ) := by
  obtain ⟨A, W, Cg, hA, hW, hCg, hg⟩ :=
    fullPadding_complex_graph_uniform modFiveThetaInput bravermanDepth22Input
  obtain ⟨B, hB, hnormalizer⟩ := fullPadding_small_normalizer_polylog
  have hWone : 1 ≤ W := by linarith
  have hWp : 0 < W := by linarith
  let τ₀ : ℝ := 1 / (1200 * W)
  have hτ₀ : 0 < τ₀ := by dsimp only [τ₀]; positivity
  have hτsmall : τ₀ / 2 ≤ 1 / 100 := by
    have hden : 0 < 1200 * W := by positivity
    have hbound : 1 / (1200 * W) ≤ (1 / 50 : ℝ) :=
      (div_le_iff₀ hden).mpr (by nlinarith)
    dsimp only [τ₀]
    linarith
  let Cpoly : ℝ := 8 * Cg * Real.exp 1 * B
  have hCpoly : 0 < Cpoly := by dsimp only [Cpoly]; positivity
  refine ⟨A, W, τ₀ / 2, 1, hA, hW, by positivity, hτsmall, by norm_num, ?_⟩
  filter_upwards [hg, eventually_centered_supply_above_cutoff,
    eventually_uniform_canonical_retained_mass W hWone,
    modFiveThetaInput.eventually_canonical_retained_mass ∅ W hWone,
    modFiveThetaInput.eventually_totalPaddingBinMass ∅,
    fullPadding_polylog_saving Cpoly τ₀ hCpoly hτ₀,
    eventually_ge_atTop (2 : ℝ)]
      with L hg hcut hmSmall hmFull hmTotal habsorb hLtwo
  intro h hh hshift hL
  dsimp only
  let J := primeSupplyCount W L
  let η := Real.exp (-(J : ℝ))
  let bins := paddingBinIndices L η
  let P := centeredPrimeBands ∅ (L ^ (199 / 200 : ℝ)) W J
  let Qsmall := paddingPrimeSupply (sievePrimesUpTo L) L
  let Qfull := paddingPrimeSupply ∅ L
  let M := ⌊100 * Real.log L⌋₊
  let V := ∏ j, primeHarmonicMass (P j)
  let Ssmall := totalPaddingBinMass (primeTupleDivisors P) Qsmall L η
  let Sfull := totalPaddingBinMass (primeTupleDivisors P) Qfull L η
  have hη : 0 < η := Real.exp_pos _
  have hPeq := centeredPrimeBands_truncate_irrelevant L
    (L ^ (199 / 200 : ℝ)) W J (zero_le_one.trans hL)
    (Real.rpow_nonneg (zero_le_one.trans hL) _) (by linarith) hcut.2
  rw [hPeq]
  intro eligible he hpos hbin F G hF hG N v ξ hN hv hξ
  have hQeq : Qsmall = Qfull \ sievePrimesUpTo L :=
    (truncatedPaddingSupply_eq_deleted L).symm
  have hQ : Qsmall ⊆ Qfull := by rw [hQeq]; exact sdiff_subset
  have hQprime : ∀ p ∈ Qfull, p.Prime := fun _ hp => paddingPrimeSupply_prime hp
  have hremoved : Qfull \ Qsmall ⊆ sievePrimesUpTo L := by
    intro p hp
    by_contra hnot
    apply (mem_sdiff.mp hp).2
    rw [hQeq]
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp hp).1, hnot⟩
  have hsmallMass := hmSmall hL η hη
  dsimp only at hsmallMass
  rw [hPeq] at hsmallMass
  change W ^ J ≤ V ∧ paddingTiltNormalizer Qsmall * V / 2 ≤ Ssmall at hsmallMass
  have hfullMass := hmFull hL η hη
  change W ^ J ≤ V ∧ paddingTiltNormalizer Qfull * V / 2 ≤ Sfull at hfullMass
  have hVone : 1 ≤ V := (one_le_pow₀ hWone).trans hsmallMass.1
  have hV : 0 < V := zero_lt_one.trans_le hVone
  have hSsmall : 0 < Ssmall :=
    (half_pos (mul_pos (paddingTiltNormalizer_pos Qsmall) hV)).trans_le hsmallMass.2
  have hSfull : 0 < Sfull :=
    (half_pos (mul_pos (paddingTiltNormalizer_pos Qfull) hV)).trans_le hfullMass.2
  have hprime : ∀ j, ∀ p ∈ P j, p.Prime := centeredPrimeBands_prime _ _ _ _
  have hdisjoint : ∀ j k, k ≠ j → Disjoint (P j) (P k) :=
    centeredPrimeBands_disjoint _ _ _ _
      (Real.rpow_nonneg (zero_le_one.trans hL) _) (by linarith)
  have hD : ∀ d ∈ primeTupleDivisors P, 0 < d ∧ Real.log d ≤ 2 * L :=
    fun _ hd => centeredPrimeTuple_log_bound
      (Real.rpow_pos_of_pos (zero_lt_one.trans_le hL) _) hWone
      (primeSupplyScale_endpoint W L hWp hL) hd
  have hsum : (∑ d ∈ primeTupleDivisors P, 1 / (d : ℝ)) = V := by
    rw [primeTupleDivisors_mass P hprime hdisjoint]
    simp only [V, primeHarmonicMass_eq_sum]
  have hfull : Sfull ≤ paddingTiltNormalizer Qfull * V := by
    have hu := (hmTotal (primeTupleDivisors P) η hη hD).2
    rw [hsum] at hu
    exact hu
  have hsub (t : Finset GraphPairIndex)
      (_ht : t ⊆ graphPhaseIndices bins P (boundedPaddingDivisors Qsmall M)) :
      ‖∑ j ∈ bins, v j * untwistedUncutPrefix P (boundedPaddingDivisors Qfull M)
          (fun d q => graphSelectedEligible eligible t j d q ∧
            q.primeFactors ⊆ Qsmall) h (fun _ _ _ => True) F G (N j)‖ / Sfull ≤
        Cg * η := by
    have hx := hg h hh hshift hL
      (fun j d q => graphSelectedEligible eligible t j d q ∧ q.primeFactors ⊆ Qsmall)
      (fun j hj d q hdq => he j hj d q hdq.1.1)
      (fun j hj d q hdq => hpos j hj d q hdq.1.1)
      (fun j hj d q hdq => hbin j hj d q hdq.1.1)
      F G hF hG N v hN hv
    simpa only [canonicalComplexUncutPrefix] using hx
  have hphase := fullPadding_phased_graph_transfer bins P Qsmall Qfull M hQ hQprime
    eligible h (fun _ _ _ => True) F G N v ξ V Ssmall Sfull (Cg * η)
    hV hSsmall hSfull (by positivity) hsmallMass.2 hfull hξ hsub
  have hnormal := hnormalizer L hLtwo (Qfull \ Qsmall) hremoved
  have hηsaving : η ≤ Real.exp 1 * L ^ (-τ₀) :=
    primeSupplyCount_saving L W hL hWp
  have hresult :
      ‖∑ i ∈ graphPhaseIndices bins P (boundedPaddingDivisors Qsmall M),
          ξ i.1 i.2.1 i.2.2 *
            graphPhaseAtom (boundedPaddingDivisors Qsmall M) eligible h
              (fun _ _ _ => True) F G N v i‖ / Ssmall ≤ L ^ (-(τ₀ / 2)) := by
    calc
      _ ≤ 8 * (Cg * η) * paddingTiltNormalizer (Qfull \ Qsmall) := hphase
      _ ≤ 8 * (Cg * η) * (B * (Real.log L) ^ (4 : ℕ)) :=
        mul_le_mul_of_nonneg_left hnormal (by positivity)
      _ ≤ 8 * (Cg * (Real.exp 1 * L ^ (-τ₀))) *
          (B * (Real.log L) ^ (4 : ℕ)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hηsaving hCg.le) (by norm_num)
      _ = Cpoly * (Real.log L) ^ (4 : ℕ) * L ^ (-τ₀) := by
        dsimp only [Cpoly]
        ring
      _ ≤ L ^ (-(τ₀ / 2)) := habsorb
  simpa only [one_mul] using hresult

end LambertDigits.Correlation.Construction
