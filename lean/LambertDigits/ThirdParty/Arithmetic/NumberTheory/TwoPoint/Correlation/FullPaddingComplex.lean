/- Module paths and namespaces were relocated; see PROVENANCE.md. -/

import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.FullPaddingTesting
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.ASScales
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.ComplexFinalScale

namespace LambertDigits.Correlation.Construction

open LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations Finset Filter
open scoped Classical

lemma fullPaddingTraceFamily_pair_eligible (h : ℕ) (W L : ℝ)
    (eligible : ℕ → ℕ → Prop) (hL : 1 ≤ L) (hW : 1 ≤ W)
    (hP : ∀ p ∈ centeredPrimePool ∅ (L ^ (199 / 200 : ℝ)) W
      (primeSupplyCount W L), ¬p ∣ h) (d q : ℕ)
    (hmem : (d,q) ∈ (fullPaddingTraceFamily h W L eligible hL hW hP).pairs) :
    eligible d q := by
  exact (mem_primeFamilyPairs.mp hmem).2.2.2

noncomputable def fullPaddingComplexPrefix (h : ℕ) (W L : ℝ)
    (eligible : ℕ → ℕ → Prop) (hL : 1 ≤ L) (hW : 1 ≤ W)
    (hP : ∀ p ∈ centeredPrimePool ∅ (L ^ (199 / 200 : ℝ)) W
      (primeSupplyCount W L), ¬p ∣ h) (F G : ℤ → ℂ) (N : ℕ) : ℂ :=
  let J := primeSupplyCount W L
  let P := centeredPrimeBands ∅ (L ^ (199 / 200 : ℝ)) W J
  let Qp := paddingPrimeSupply ∅ L
  let Q := boundedPaddingDivisors Qp ⌊100 * Real.log L⌋₊
  let data := fullPaddingTraceFamily h W L eligible hL hW hP
  let active := fun d q => (d,q) ∈ data.pairs
  let keep := fun z => ¬ProhibitedSite h ⌊L ^ (1 / 10 : ℝ)⌋₊ active z
  retainedComplexPrefix P Q Qp actualPaddingCoefficient active L (Real.exp (4 * J)) W
    (fun _ => actualPaddingDegreeCut Qp L) h (fun _ _ _ => True) keep F G N

theorem eventually_fullPadding_complex_blocks
    (hprime : ModFiveThetaInput) (hBr : BravermanDepth22Input) :
    ∃ A : ℕ, 1000 ≤ A ∧
      ∀ (W : ℝ) (hW : 1 ≤ W),
      ∀ᶠ L : ℝ in atTop,
      ∀ (h : ℕ) (hh : 0 < h) (hsmall : (h : ℝ) ≤ L ^ (1 / 100 : ℝ)),
      ∀ (hL : 1 ≤ L) (η : ℝ), 0 < η → η ≤ 1 →
      ∀ eligible : ℕ → ℕ → Prop,
      (∀ d q, eligible d q → PaddingPairEligible L η d q) →
      ∀ (D : ℤ), 0 < D →
      (∀ d q, eligible d q → D ≤ (h * q * d : ℕ) ∧ (h * q * d : ℕ) < 2 * D) →
      let J := primeSupplyCount W L
      let P := centeredPrimeBands ∅ (L ^ (199 / 200 : ℝ)) W J
      let Qp := paddingPrimeSupply ∅ L
      let Q := boundedPaddingDivisors Qp ⌊100 * Real.log L⌋₊
      let data := fullPaddingTraceFamily h W L eligible hL hW (fullPadding_canonical_local_exclusion h W L hh hL hW hsmall)
      let active := fun d q => (d, q) ∈ data.pairs
      let keep := fun z => ¬ProhibitedSite h ⌊L ^ (1 / 10 : ℝ)⌋₊ active z
      let M := ⌈Real.exp (103 * L)⌉₊
      let K := Real.exp (4 * J)
      let R := Real.exp 1 * (2 * (K * (2 * Real.exp 150 * Real.sqrt W) ^ J))
      ∀ (F G : ℤ → ℂ), (∀ n, ‖F n‖ ≤ 1) → (∀ n, ‖G n‖ ≤ 1) →
      ∀ N : ℕ, Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      uniformAverage (fun t : Fin N =>
        ‖retainedComplexBlock P M Q Qp actualPaddingCoefficient active L K W
          (fun _ => actualPaddingDegreeCut Qp L) h (fun _ _ _ => True) keep F G t.val‖) ≤
        40 * ((3 * R) * (2 * M * paddingTiltNormalizer Qp) +
          ((M : ℝ) * (2 * K * (8 * W) ^ J) * (5 : ℝ) ^ (400 * Real.log L)) *
            Real.exp (-(2 * ⌊L⌋₊ : ℕ))) := by
  obtain ⟨A, hA, hb⟩ := eventually_fullPadding_bilinear_testing hprime hBr
  refine ⟨A, hA, ?_⟩
  intro W hW
  filter_upwards [hb W hW] with L hb
  intro h hh hsmall hL η hη hηone eligible he D hD hs
  dsimp only
  let J := primeSupplyCount W L
  let P := centeredPrimeBands ∅ (L ^ (199 / 200 : ℝ)) W J
  let Qp := paddingPrimeSupply ∅ L
  let Q := boundedPaddingDivisors Qp ⌊100 * Real.log L⌋₊
  let data := fullPaddingTraceFamily h W L eligible hL hW (fullPadding_canonical_local_exclusion h W L hh hL hW hsmall)
  let active := fun d q => (d, q) ∈ data.pairs
  let keep := fun z => ¬ProhibitedSite h ⌊L ^ (1 / 10 : ℝ)⌋₊ active z
  let M := ⌈Real.exp (103 * L)⌉₊
  let K := Real.exp (4 * J)
  let R := Real.exp 1 * (2 * (K * (2 * Real.exp 150 * Real.sqrt W) ^ J))
  intro F G hF hG N hN
  have hp := centeredPrimeBands_prime ∅ (L ^ (199 / 200 : ℝ)) W J
  have hd := centeredPrimeBands_disjoint ∅ (L ^ (199 / 200 : ℝ)) W J
    (Real.rpow_nonneg (by linarith) _) (by linarith)
  have hshift : ∀ d : (j : Fin J) → P j, ∀ q ∈ Q, active (∏ j, (d j).val) q →
      D ≤ (h * q * ∏ j, (d j).val : ℕ) ∧ (h * q * ∏ j, (d j).val : ℕ) < 2 * D := by
    intro d q _hq hact
    exact hs _ _ (fullPaddingTraceFamily_pair_eligible h W L eligible hL hW (fullPadding_canonical_local_exclusion h W L hh hL hW hsmall) _ _ hact)
  have ht (c : ForwardColorCode) : uniformAverage (fun t : Fin N =>
      ‖ambientComplexBlockTest P M Q Qp actualPaddingCoefficient active L K W
        (fun _ => actualPaddingDegreeCut Qp L) h (fun _ _ _ => True) keep
        (fun n => if sourceColor D c n then F n else 0)
        (fun n => if targetColor D c n then G n else 0) t.val‖) ≤
      4 * ((3 * R) * (2 * M * paddingTiltNormalizer Qp) +
        ((M : ℝ) * (2 * K * (8 * W) ^ J) * (5 : ℝ) ^ (400 * Real.log L)) *
          Real.exp (-(2 * ⌊L⌋₊ : ℕ))) := by
    have hf (n : ℤ) : ‖star (if sourceColor D c n then F n else 0)‖ ≤ 1 := by
      rw [norm_star]
      exact sourceColorFunction_norm_le D id c F hF n
    have hg (n : ℤ) : ‖if targetColor D c n then G n else 0‖ ≤ 1 :=
      targetColorFunction_norm_le D id c G hG n
    have htest := hb h hh hsmall hL η hη hηone eligible he (fun _ _ _ => True)
      (fun _ _ _ => Iff.rfl) (fun n => star (if sourceColor D c n then F n else 0))
      (fun n => if targetColor D c n then G n else 0) hf hg 2 N hN
    simpa only [ambientComplexBlockTest, Nat.cast_one, one_mul, Nat.one_mul, Nat.add_comm] using htest
  have hr := retainedComplexBlock_average_le P hp hd M N Q Qp actualPaddingCoefficient
    active L K W (fun _ => actualPaddingDegreeCut Qp L) h (fun _ _ _ => True)
    (fun _ _ _ => Iff.rfl) keep D hD hshift F G _ ht
  linarith

theorem eventually_fullPadding_complex_prefix
    (hprime : ModFiveThetaInput) (hBr : BravermanDepth22Input) :
    ∃ A : ℕ, 1000 ≤ A ∧
      ∀ (W : ℝ) (hW : 1 ≤ W),
      ∀ᶠ L : ℝ in atTop,
      ∀ (h : ℕ) (hh : 0 < h) (hsmall : (h : ℝ) ≤ L ^ (1 / 100 : ℝ)),
      ∀ (hL : 1 ≤ L) (η : ℝ), 0 < η → η ≤ 1 →
      ∀ eligible : ℕ → ℕ → Prop,
      (∀ d q, eligible d q → PaddingPairEligible L η d q) →
      ∀ (D : ℤ), 0 < D →
      (∀ d q, eligible d q → D ≤ (h * q * d : ℕ) ∧ (h * q * d : ℕ) < 2 * D) →
      let J := primeSupplyCount W L
      let P := centeredPrimeBands ∅ (L ^ (199 / 200 : ℝ)) W J
      let Qp := paddingPrimeSupply ∅ L
      let Q := boundedPaddingDivisors Qp ⌊100 * Real.log L⌋₊
      let data := fullPaddingTraceFamily h W L eligible hL hW (fullPadding_canonical_local_exclusion h W L hh hL hW hsmall)
      let active := fun d q => (d, q) ∈ data.pairs
      let keep := fun z => ¬ProhibitedSite h ⌊L ^ (1 / 10 : ℝ)⌋₊ active z
      let M := ⌈Real.exp (103 * L)⌉₊
      let K := Real.exp (4 * J)
      let R := Real.exp 1 * (2 * (K * (2 * Real.exp 150 * Real.sqrt W) ^ J))
      ∀ (F G : ℤ → ℂ), (∀ n, ‖F n‖ ≤ 1) → (∀ n, ‖G n‖ ≤ 1) →
      ∀ N : ℕ, Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      ‖retainedComplexPrefix P Q Qp actualPaddingCoefficient active L K W
        (fun _ => actualPaddingDegreeCut Qp L) h (fun _ _ _ => True) keep F G N‖ ≤
        (40 * ((3 * R) * (2 * M * paddingTiltNormalizer Qp) +
          ((M : ℝ) * (2 * K * (8 * W) ^ J) * (5 : ℝ) ^ (400 * Real.log L)) *
            Real.exp (-(2 * ⌊L⌋₊ : ℕ)))) / (L * M) +
        ((h * ⌊Real.exp (100 * L + 1)⌋₊ : ℕ) : ℝ) / M *
          (K / L * (5 : ℝ) ^ (400 * Real.log L) * (8 * W) ^ J) +
        2 * (M : ℝ) / N * (K / L * (5 : ℝ) ^ (400 * Real.log L) * (8 * W) ^ J) := by
  obtain ⟨A, hA, hb⟩ := eventually_fullPadding_complex_blocks hprime hBr
  refine ⟨A, hA, ?_⟩
  intro W hW
  filter_upwards [hb W hW, hprime.eventually_actual_pool_masses ∅ W hW]
    with L hb hmass
  intro h hh hsmall hL η hη hηone eligible he D hD hs
  dsimp only
  let J := primeSupplyCount W L
  let P := centeredPrimeBands ∅ (L ^ (199 / 200 : ℝ)) W J
  let Qp := paddingPrimeSupply ∅ L
  let Q := boundedPaddingDivisors Qp ⌊100 * Real.log L⌋₊
  let data := fullPaddingTraceFamily h W L eligible hL hW (fullPadding_canonical_local_exclusion h W L hh hL hW hsmall)
  let active := fun d q => (d, q) ∈ data.pairs
  let keep := fun z => ¬ProhibitedSite h ⌊L ^ (1 / 10 : ℝ)⌋₊ active z
  let M := ⌈Real.exp (103 * L)⌉₊
  let K := Real.exp (4 * J)
  let R := Real.exp 1 * (2 * (K * (2 * Real.exp 150 * Real.sqrt W) ^ J))
  intro F G hF hG N hN
  have hNp : 0 < N := by exact_mod_cast (Real.exp_pos _).trans_le hN
  have hMp : 0 < M := Nat.one_le_ceil_iff.mpr (Real.exp_pos _)
  have hp := centeredPrimeBands_prime ∅ (L ^ (199 / 200 : ℝ)) W J
  have hd := centeredPrimeBands_disjoint ∅ (L ^ (199 / 200 : ℝ)) W J
    (Real.rpow_nonneg (by linarith) _) (by linarith)
  have hstep (e : ((j : Fin J) → P j) × Q) :
      retainedPrimeStep active h e ≤ h * ⌊Real.exp (100 * L + 1)⌋₊ := by
    apply retainedPrimeStep_le h hη hηone
    intro d q hmem
    exact he d q (fullPaddingTraceFamily_pair_eligible h W L eligible hL hW (fullPadding_canonical_local_exclusion h W L hh hL hW hsmall) d q hmem)
  have ht := hb h hh hsmall hL η hη hηone eligible he D hD hs F G hF hG N hN
  exact retainedComplexPrefix_bound P hp hd M (h * ⌊Real.exp (100 * L + 1)⌋₊) N
    Q Qp actualPaddingCoefficient active L K W (fun _ => actualPaddingDegreeCut Qp L)
    h (fun _ _ _ => True) keep F G hF hG hMp hNp (by linarith) (Real.exp_pos _).le
    (by linarith) (fun q _ => actualPaddingCoefficient_nonneg q)
    (fun j => (hmass.2.1 j).2.1) hstep _ ht

theorem eventually_fullPadding_complex_bin
    (hprime : ModFiveThetaInput) (hBr : BravermanDepth22Input) :
    ∃ A : ℕ, 1000 ≤ A ∧
      ∀ (W : ℝ) (hW : 1 ≤ W),
      ∀ᶠ L : ℝ in atTop,
      ∀ (h : ℕ) (hh : 0 < h) (hsmall : (h : ℝ) ≤ L ^ (1 / 100 : ℝ)),
      ∀ (hL : 1 ≤ L) (η : ℝ), 0 < η → η ≤ 1 →
      ∀ eligible : ℕ → ℕ → Prop,
      (∀ d q, eligible d q → PaddingPairEligible L η d q) →
      ∀ (D : ℤ), 0 < D →
      (∀ d q, eligible d q → D ≤ (h * q * d : ℕ) ∧ (h * q * d : ℕ) < 2 * D) →
      let J := primeSupplyCount W L
      let P := centeredPrimeBands ∅ (L ^ (199 / 200 : ℝ)) W J
      let Qp := paddingPrimeSupply ∅ L
      let Q := boundedPaddingDivisors Qp ⌊100 * Real.log L⌋₊
      let data := fullPaddingTraceFamily h W L eligible hL hW (fullPadding_canonical_local_exclusion h W L hh hL hW hsmall)
      let active := fun d q => (d, q) ∈ data.pairs
      let keep := fun z => ¬ProhibitedSite h ⌊L ^ (1 / 10 : ℝ)⌋₊ active z
      let K := Real.exp (4 * J)
      let R := Real.exp 1 * (2 * (K * (2 * Real.exp 150 * Real.sqrt W) ^ J))
      ∀ (F G : ℤ → ℂ), (∀ n, ‖F n‖ ≤ 1) → (∀ n, ‖G n‖ ≤ 1) →
      ∀ N : ℕ, Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      ‖retainedComplexPrefix P Q Qp actualPaddingCoefficient active L K W
        (fun _ => actualPaddingDegreeCut Qp L) h (fun _ _ _ => True) keep F G N‖ ≤
        240 * paddingTiltNormalizer Qp * R / L + 240 * Real.exp (-L) := by
  obtain ⟨A, hA, hb⟩ := eventually_fullPadding_complex_prefix hprime hBr
  refine ⟨A, hA, ?_⟩
  intro W hW
  filter_upwards [hb W hW, eventually_retained_row_scale W hW,
    eventually_ge_atTop (212 : ℝ)]
    with L hb hrow hlarge
  intro h hh hsmall hL η hη hηone eligible he D hD hs
  have hhsize := as_shift_le_exp_quarter hL h hsmall
  dsimp only
  let J := primeSupplyCount W L
  let P := centeredPrimeBands ∅ (L ^ (199 / 200 : ℝ)) W J
  let Qp := paddingPrimeSupply ∅ L
  let Q := boundedPaddingDivisors Qp ⌊100 * Real.log L⌋₊
  let data := fullPaddingTraceFamily h W L eligible hL hW (fullPadding_canonical_local_exclusion h W L hh hL hW hsmall)
  let active := fun d q => (d, q) ∈ data.pairs
  let keep := fun z => ¬ProhibitedSite h ⌊L ^ (1 / 10 : ℝ)⌋₊ active z
  let M := ⌈Real.exp (103 * L)⌉₊
  let K := Real.exp (4 * J)
  let R := Real.exp 1 * (2 * (K * (2 * Real.exp 150 * Real.sqrt W) ^ J))
  let C := K / L * (5 : ℝ) ^ (400 * Real.log L) * (8 * W) ^ J
  intro F G hF hG N hN
  have hLp : 0 < L := by linarith
  have hMp : (0 : ℝ) < M := lt_of_lt_of_le (Real.exp_pos _) (Nat.le_ceil _)
  have hMlo : Real.exp (103 * L) ≤ (M : ℝ) := Nat.le_ceil _
  have hMhi : (M : ℝ) ≤ 2 * Real.exp (103 * L) := by
    have hc := Nat.ceil_lt_add_one (show 0 ≤ Real.exp (103 * L) from (Real.exp_pos _).le)
    have hex : 1 ≤ Real.exp (103 * L) := Real.one_le_exp (by linarith)
    dsimp only [M]
    linarith
  have hNlarge : Real.exp (106 * L) ≤ (N : ℝ) := by
    apply le_trans (Real.exp_le_exp.mpr ?_) hN
    have hp : L ^ 2 ≤ L ^ A := pow_le_pow_right₀ hL (by omega)
    nlinarith
  have hC0 : 0 ≤ C := by dsimp [C, K]; positivity
  have herr := retained_boundary_error_bound L C h 1 M N (by linarith)
    hC0 (Nat.cast_nonneg _) (by norm_num) hrow hhsize
    (Real.one_le_exp (by linarith)) hMlo hMhi hNlarge
  have hf : ((h * ⌊Real.exp (100 * L + 1)⌋₊ : ℕ) : ℝ) ≤
      (h : ℝ) * Real.exp (100 * L + 1) := by
    push_cast
    exact mul_le_mul_of_nonneg_left (Nat.floor_le (Real.exp_pos _).le) (Nat.cast_nonneg _)
  have hboundary : ((h * ⌊Real.exp (100 * L + 1)⌋₊ : ℕ) : ℝ) / M * C ≤
      ((h : ℝ) * Real.exp (100 * L + 1)) / M * C := by gcongr
  have ht := hb h hh hsmall hL η hη hηone eligible he D hD hs F G hF hG N hN
  have hnorm := complex_block_test_normalization L K ((8 * W) ^ J)
    ((5 : ℝ) ^ (400 * Real.log L)) R (paddingTiltNormalizer Qp) M
    (Real.exp (-(2 * ⌊L⌋₊ : ℕ))) hLp.ne' hMp.ne'
  rw [hnorm] at ht
  have hsecond : 0 ≤ ((h : ℝ) * Real.exp (100 * L + 1)) / M * C := by positivity
  have hthird : 0 ≤ 2 * (M : ℝ) / N * C := by positivity
  simp only [one_mul] at herr
  change C * Real.exp (-(2 * ⌊L⌋₊ : ℕ)) +
    ((h : ℝ) * Real.exp (100 * L + 1)) / M * C + 2 * (M : ℝ) / N * C ≤
      3 * Real.exp (-L) at herr
  change ‖retainedComplexPrefix P Q Qp actualPaddingCoefficient active L K W
    (fun _ => actualPaddingDegreeCut Qp L) h (fun _ _ _ => True) keep F G N‖ ≤ _
  change ‖retainedComplexPrefix P Q Qp actualPaddingCoefficient active L K W
    (fun _ => actualPaddingDegreeCut Qp L) h (fun _ _ _ => True) keep F G N‖ ≤
    240 * paddingTiltNormalizer Qp * R / L + 80 * C * Real.exp (-(2 * ⌊L⌋₊ : ℕ)) +
    ((h * ⌊Real.exp (100 * L + 1)⌋₊ : ℕ) : ℝ) / M * C + 2 * (M : ℝ) / N * C at ht
  nlinarith

theorem eventually_fullPadding_complex_bin_sum
    (hprime : ModFiveThetaInput) (hBr : BravermanDepth22Input) :
    ∃ A : ℕ, 1000 ≤ A ∧
      ∀ (W : ℝ) (hW : 1 ≤ W),
      ∀ᶠ L : ℝ in atTop,
      ∀ (h : ℕ) (hh : 0 < h) (hsmall : (h : ℝ) ≤ L ^ (1 / 100 : ℝ)),
      ∀ (hL : 1 ≤ L) (η : ℝ), 0 < η → η ≤ 1 → Real.exp η < 2 →
      ∀ (bins : Finset ℤ) (eligible : ℤ → ℕ → ℕ → Prop),
        (∀ j ∈ bins, ∀ d q, eligible j d q → PaddingPairEligible L η d q) →
        (∀ j ∈ bins, ∀ d q, eligible j d q → 0 < d ∧ 0 < q) →
        (∀ j ∈ bins, ∀ d q, eligible j d q → actualPaddingBin η (Real.log d) j q) →
      ∀ (F G : ℤ → ℂ), (∀ n, ‖F n‖ ≤ 1) → (∀ n, ‖G n‖ ≤ 1) →
      ∀ (N : ℤ → ℕ) (v : ℤ → ℂ),
        (∀ j ∈ bins, Real.exp (L ^ A / 2) ≤ (N j : ℝ)) →
        (∀ j ∈ bins, ‖v j‖ ≤ 1) →
      let J := primeSupplyCount W L
      let P := centeredPrimeBands ∅ (L ^ (199 / 200 : ℝ)) W J
      let R := Real.exp 1 * (2 * (Real.exp (4 * J) * (2 * Real.exp 150 * Real.sqrt W) ^ J))
      ‖∑ j ∈ bins, v j * fullPaddingComplexPrefix h W L (eligible j) hL hW (fullPadding_canonical_local_exclusion h W L hh hL hW hsmall) F G (N j)‖ /
        totalPaddingBinMass (primeTupleDivisors P) (paddingPrimeSupply ∅ L) L η ≤
        (480 * bins.card / L) * (R / W ^ J) + 480 * bins.card * Real.exp (-L) := by
  obtain ⟨A, hA, hb⟩ := eventually_fullPadding_complex_bin hprime hBr
  refine ⟨A, hA, ?_⟩
  intro W hW
  filter_upwards [hb W hW, hprime.eventually_canonical_retained_mass ∅ W hW]
    with L hb hm
  intro h hh hsmall hL η hη hηone hηtwo bins eligible he hpos hbin F G hF hG N v hN hv
  dsimp only
  let J := primeSupplyCount W L
  let P := centeredPrimeBands ∅ (L ^ (199 / 200 : ℝ)) W J
  let S := paddingTiltNormalizer (paddingPrimeSupply ∅ L)
  let V := ∏ j, primeHarmonicMass (P j)
  let R := Real.exp 1 * (2 * (Real.exp (4 * J) * (2 * Real.exp 150 * Real.sqrt W) ^ J))
  have hmass := hm hL η hη
  have hbound (j : ℤ) (hj : j ∈ bins) :
      ‖v j * fullPaddingComplexPrefix h W L (eligible j) hL hW (fullPadding_canonical_local_exclusion h W L hh hL hW hsmall) F G (N j)‖ ≤
        3 * (1 : ℝ) ^ 2 * S * (80 * R) / L + 3 * (80 * Real.exp (-L)) := by
    have hs : ∀ d q, eligible j d q →
        logBinStep h η j ≤ (h * q * d : ℕ) ∧
          (h * q * d : ℕ) < 2 * logBinStep h η j := by
      intro d q hdq
      exact actualPaddingBin_short_shift h d q hh (hpos j hj d q hdq).1
        (hpos j hj d q hdq).2 η hηtwo j (hbin j hj d q hdq)
    have ht := hb h hh hsmall hL η hη hηone (eligible j) (he j hj)
      (logBinStep h η j) (logBinStep_pos h hh η j) hs F G hF hG (N j) (hN j hj)
    have hnorm : ‖v j * fullPaddingComplexPrefix h W L (eligible j) hL hW (fullPadding_canonical_local_exclusion h W L hh hL hW hsmall) F G (N j)‖ ≤
        ‖fullPaddingComplexPrefix h W L (eligible j) hL hW (fullPadding_canonical_local_exclusion h W L hh hL hW hsmall) F G (N j)‖ := by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hv j hj)
    have hval : ‖fullPaddingComplexPrefix h W L (eligible j) hL hW (fullPadding_canonical_local_exclusion h W L hh hL hW hsmall) F G (N j)‖ ≤
        240 * S * R / L + 240 * Real.exp (-L) := ht
    apply (hnorm.trans hval).trans_eq
    ring
  have hr := retained_bin_sum_mass_lower bins
    (fun j => v j * fullPaddingComplexPrefix h W L (eligible j) hL hW (fullPadding_canonical_local_exclusion h W L hh hL hW hsmall) F G (N j))
    S V (totalPaddingBinMass (primeTupleDivisors P) (paddingPrimeSupply ∅ L) L η)
    L 1 (80 * R) (80 * Real.exp (-L)) W J (paddingTiltNormalizer_one_le _) hW
    hmass.1 (by linarith) hmass.2 (by positivity) (by positivity) hbound
  convert hr using 1; ring

theorem eventually_fullPadding_complex_saving
    (hprime : ModFiveThetaInput) (hBr : BravermanDepth22Input) :
    ∃ A : ℕ, 1000 ≤ A ∧ ∀ (W : ℝ) (hW : 10 ≤ W),
      Real.exp 5 * ((2 * Real.exp 150) / Real.sqrt W) ≤ Real.exp (-1) →
      ∀ᶠ L : ℝ in atTop,
      ∀ (h : ℕ) (hh : 0 < h) (hsmall : (h : ℝ) ≤ L ^ (1 / 100 : ℝ)),
      ∀ hL : 1 ≤ L,
      let J := primeSupplyCount W L
      let η := Real.exp (-(J : ℝ))
      let bins := paddingBinIndices L η
      ∀ eligible : ℤ → ℕ → ℕ → Prop,
        (∀ j ∈ bins, ∀ d q, eligible j d q → PaddingPairEligible L η d q) →
        (∀ j ∈ bins, ∀ d q, eligible j d q → 0 < d ∧ 0 < q) →
        (∀ j ∈ bins, ∀ d q, eligible j d q → actualPaddingBin η (Real.log d) j q) →
      ∀ (F G : ℤ → ℂ), (∀ n, ‖F n‖ ≤ 1) → (∀ n, ‖G n‖ ≤ 1) →
      ∀ (N : ℤ → ℕ) (v : ℤ → ℂ),
        (∀ j ∈ bins, Real.exp (L ^ A / 2) ≤ (N j : ℝ)) →
        (∀ j ∈ bins, ‖v j‖ ≤ 1) →
      let P := centeredPrimeBands ∅ (L ^ (199 / 200 : ℝ)) W J
      ‖∑ j ∈ bins, v j * fullPaddingComplexPrefix h W L (eligible j) hL
        (by linarith) (fullPadding_canonical_local_exclusion h W L hh hL
          (by linarith) hsmall) F G (N j)‖ /
          totalPaddingBinMass (primeTupleDivisors P) (paddingPrimeSupply ∅ L) L η ≤
        (80 * (1212 * Real.exp 1 + 606)) * Real.exp (-(J : ℝ)) := by
  obtain ⟨A, hA, hb⟩ := eventually_fullPadding_complex_bin_sum hprime hBr
  refine ⟨A, hA, ?_⟩
  intro W hW hchoice
  have hWone : 1 ≤ W := by linarith
  filter_upwards [hb W hWone, eventually_bin_error_saving W hWone,
    eventually_primeSupplyCount_pos W (by linarith), eventually_ge_atTop (1 : ℝ)]
    with L hb herr hJ hL
  intro h hh hsmall hL'
  dsimp only
  let J := primeSupplyCount W L
  let η := Real.exp (-(J : ℝ))
  have hη : 0 < η := Real.exp_pos _
  have hηone : η ≤ 1 := Real.exp_le_one_iff.mpr (by
    dsimp only [J]
    exact neg_nonpos.mpr (Nat.cast_nonneg _))
  have hηtwo : Real.exp η < 2 := exp_neg_nat_exp_lt_two J hJ
  intro eligible he hpos hbin F G hF hG N v hN hv
  have hbound := hb h hh hsmall hL' η hη hηone hηtwo (paddingBinIndices L η) eligible he hpos hbin
    F G hF hG N v hN hv
  have hs := retained_spectral_scale L W J 1 (paddingBinIndices L η).card (by linarith)
    (by linarith) (Nat.cast_nonneg _) (paddingBinIndices_card_linear L η hL hη hηone)
    hchoice herr
  simp only [Nat.cast_one, one_pow, mul_one] at hs
  apply hbound.trans
  calc
    _ = 80 * ((6 * (paddingBinIndices L η).card / L) *
        ((Real.exp 1 * (2 * (Real.exp (4 * J) *
          (2 * Real.exp 150 * Real.sqrt W) ^ J))) / W ^ J) +
        6 * (paddingBinIndices L η).card * Real.exp (-L)) := by ring
    _ ≤ 80 * ((1212 * Real.exp 1 + 606) * Real.exp (-(J : ℝ))) :=
      mul_le_mul_of_nonneg_left hs (by norm_num)
    _ = _ := by ring

end LambertDigits.Correlation.Construction
