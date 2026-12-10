/- Module paths and namespaces were relocated; see PROVENANCE.md. -/

import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.FullPaddingFamily
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.FullPaddingComplex
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.ActualProhibitedDensity
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Walks.CanonicalShiftedDeletion
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.ComplexCanonicalDeletion

/-! Full internal padding, origin modulus one, and local centered-prime exclusion.
All scale thresholds precede the shift. The padding constant is chosen before
W and the bin-count exponent. Generic density, Braverman, row comparison,
endpoint deletion, and normalization lemmas are imported unchanged.

No theorem here asserts the final graph bound.
-/

namespace LambertDigits.Correlation.Construction

open LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations Finset Filter
open scoped Classical

/-- Uniform density for every shift with the exact local exclusion premise.
No fixed exceptional set or hidden shift-dependent threshold is introduced. -/
theorem eventually_fullPadding_prohibited_density
    (hTheta : ModFiveThetaInput) (W : ℝ) (hW : 1 ≤ W) :
    ∀ᶠ L : ℝ in atTop, ∀ (h : ℕ) (hL : 1 ≤ L)
      (hlocal : ∀ p ∈ centeredPrimePool ∅ (L ^ (199 / 200 : ℝ)) W
        (primeSupplyCount W L), ¬p ∣ h) (eligible : ℕ → ℕ → Prop),
      let data := fullPaddingTraceFamily h W L eligible hL hW hlocal
      let B := ⌊Real.exp L⌋₊
      let hB := fullPaddingTraceFamily_residue_bound h W L eligible hL hW hlocal
      (data.residueLaw B hB).probability (data.deletedEvent ⌊L ^ (1 / 10 : ℝ)⌋₊ B) ≤
        Real.exp (-(1 / 2 : ℝ) * L ^ (199 / 200 : ℝ)) := by
  have hs := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 10 by norm_num)).eventually
    (eventually_ge_atTop 1)
  filter_upwards [eventually_prohibited_density 101 (by norm_num),
    hTheta.eventually_actual_pool_masses ∅ W hW, hs] with L hd hm hs
  intro h hL hlocal eligible
  let J := primeSupplyCount W L
  let M := ⌊100 * Real.log L⌋₊
  let s := ⌊L ^ (1 / 10 : ℝ)⌋₊
  let data := fullPaddingTraceFamily h W L eligible hL hW hlocal
  let B := ⌊Real.exp L⌋₊
  let H := ⌈Real.exp (L ^ (199 / 200 : ℝ))⌉₊
  let hB := fullPaddingTraceFamily_residue_bound h W L eligible hL hW hlocal
  have hspos : 1 ≤ s := by
    apply (Nat.le_floor_iff (Real.rpow_nonneg (zero_le_one.trans hL) _)).mpr
    simpa only [Nat.cast_one] using hs
  have hsupper : (s : ℝ) ≤ L ^ (1 / 10 : ℝ) :=
    Nat.floor_le (Real.rpow_nonneg (zero_le_one.trans hL) _)
  have hslots : ((s * (J + M) : ℕ) : ℝ) ≤ 101 * s * Real.log L := by
    have hb := mul_le_mul_of_nonneg_left (prime_trace_degree_budget W L hW hL).1
      (show (0 : ℝ) ≤ s by positivity)
    push_cast at hb ⊢
    nlinarith
  have hlo (p : ℕ) (hp : p ∈ data.P) : H ≤ p := by
    apply centeredPrimePool_lower_nat ∅ (L ^ (199 / 200 : ℝ)) W L J
      (Real.rpow_nonneg (zero_le_one.trans hL) _) (zero_le_one.trans hW)
      (primeSupplyScale_endpoint W L (zero_lt_one.trans_le hW) hL)
    exact hp
  exact hd h s J M B H data hB hspos hsupper hslots hm.2.2.1 hm.2.2.2.2.1
    hm.2.2.2.2.2 (Nat.le_ceil _) (prime_trace_endpoints L hL).1
    (prime_trace_endpoints L hL).2.1 hlo

theorem eventually_fullPadding_shifted_rare_deletion
    (hTheta : ModFiveThetaInput) (hBr : BravermanDepth22Input) :
    ∃ A : ℕ, 1000 ≤ A ∧
      ∀ (W C : ℝ) (hW : 10 ≤ W) (_hC : 0 ≤ C), ∀ᶠ L : ℝ in atTop,
      ∀ (h : ℕ) (hL : 1 ≤ L)
      (hlocal : ∀ p ∈ centeredPrimePool ∅ (L ^ (199 / 200 : ℝ)) W
        (primeSupplyCount W L), ¬p ∣ h) (η : ℝ), 0 < η → η ≤ 1 →
      ∀ (eligible : ℕ → ℕ → Prop),
      (∀ d q, eligible d q → PaddingPairEligible L η d q) →
      let J := primeSupplyCount W L
      let P := centeredPrimeBands ∅ (L ^ (199 / 200 : ℝ)) W J
      let Q := paddingPrimeSupply ∅ L
      let M := ⌊100 * Real.log L⌋₊
      let data := fullPaddingTraceFamily h W L eligible hL (by linarith) hlocal
      let padding := canonicalPairPadding Q M eligible
      ∀ T : ℝ, 0 ≤ T → T ≤ Real.exp (C * Real.log L) →
      ∀ (site : ℕ → ℕ → ℤ) (a N : ℕ), Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      T * uniformAverage (fun x : Fin N =>
        shiftedProhibitedRow data ⌊L ^ (1 / 10 : ℝ)⌋₊ (primeTupleDivisors P) padding
          site (a + x.val)) ≤
        Real.exp (-L ^ (9 / 10 : ℝ)) + T * Real.exp (101 * L) * Real.exp (-(L ^ 9)) := by
  obtain ⟨A, hA, hb⟩ := hBr.eventually_shifted_actual_prohibited_deletion_uniform hTheta
  refine ⟨A, hA, ?_⟩
  intro W C hW hC
  have hWone : 1 ≤ W := by linarith
  have hb := hb ∅ W C hW hC
  filter_upwards [hb, eventually_fullPadding_prohibited_density hTheta W hWone,
    hTheta.eventually_actual_pool_masses ∅ W hWone, eventually_ge_atTop (4800 : ℝ)]
      with L hb hd hm hlarge
  intro h hL hlocal η hη hηone eligible he
  dsimp only
  let J := primeSupplyCount W L
  let M := ⌊100 * Real.log L⌋₊
  let P := centeredPrimeBands ∅ (L ^ (199 / 200 : ℝ)) W J
  let Q := paddingPrimeSupply ∅ L
  let data := fullPaddingTraceFamily h W L eligible hL hWone hlocal
  let padding := canonicalPairPadding Q M eligible
  let hB := fullPaddingTraceFamily_residue_bound h W L eligible hL hWone hlocal
  have hpool : (data.P ∪ data.Q).Nonempty := by
    by_contra hn
    have hempty : data.P = ∅ := not_nonempty_iff_eq_empty.mp
      (fun hp => hn (hp.mono subset_union_left))
    have hp := hm.2.2.1
    change 1 ≤ primeHarmonicMass data.P at hp
    rw [hempty] at hp
    norm_num [primeHarmonicMass] at hp
  have hJM : ((J + M : ℕ) : ℝ) ≤ L ^ 2 :=
    (prime_trace_degree_budget W L hWone hL).1.trans (by
      have hlog : Real.log L ≤ L :=
        (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
      nlinarith)
  have hJ : (J : ℝ) ≤ L ^ 2 := by
    have hjle : (J : ℝ) ≤ ((J + M : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right J M
    exact hjle.trans hJM
  have hs : (⌊L ^ (1 / 10 : ℝ)⌋₊ : ℝ) ≤ L := by
    apply (Nat.floor_le (Real.rpow_nonneg (zero_le_one.trans hL) _)).trans
    simpa using Real.rpow_le_rpow_of_exponent_le hL (show (1 / 10 : ℝ) ≤ 1 by norm_num)
  have hpair : (data.pairs.card : ℝ) ≤ Real.exp (101 * L) :=
    fullPaddingPrimeFamily_pairs_card h J M (L ^ (199 / 200 : ℝ)) W L η eligible
      (Real.rpow_nonneg (zero_le_one.trans hL) _) (zero_le_one.trans hWone) hlocal hL hη hηone he
  have hpadding (d : ℕ) (_hd : d ∈ primeTupleDivisors P) :
      padding d ⊆ retainedPrimeDivisors data.Q := by
    intro q hq
    exact (mem_filter.mp (mem_filter.mp hq).1).1
  have hqdegree (d : ℕ) (_hd : d ∈ primeTupleDivisors P) (q : ℕ) (hq : q ∈ padding d) :
      (q.primeFactors.card : ℝ) ≤ 100 * Real.log L := by
    have hM : q.primeFactors.card ≤ M := (mem_filter.mp (mem_filter.mp hq).1).2
    have hMr : (q.primeFactors.card : ℝ) ≤ M := by exact_mod_cast hM
    exact hMr.trans (prime_trace_degree_budget W L hWone hL).2
  have hpairs (d : ℕ) (hd : d ∈ primeTupleDivisors P) (q : ℕ) (hq : q ∈ padding d) :
      (d, q) ∈ data.pairs := by
    have hm := mem_filter.mp hq
    have hq' := mem_filter.mp hm.1
    exact (fullPaddingPrimeFamily_pairs h J M (L ^ (199 / 200 : ℝ)) W L eligible
      (Real.rpow_nonneg (zero_le_one.trans hL) _) (zero_le_one.trans hWone) hlocal d q).mpr
      ⟨hd, hq'.1, hq'.2, hm.2⟩
  intro T hT hTcap site a N hN
  have ht := hb h M ⌊Real.exp L⌋₊ ⌊L ^ (1 / 10 : ℝ)⌋₊ (J + M) data rfl rfl hB
    hpool (Nat.floor_le (Real.exp_pos _).le) hs hJM hpair data.whole_factor_card_le
    (hd h hL hlocal eligible) hJ (primeTupleDivisors P) subset_rfl padding hpadding hqdegree hpairs
    T hT hTcap site a N hN
  apply ht.trans
  have hc := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpair hT)
    (Real.exp_pos (-(L ^ 9))).le
  linarith

theorem eventually_fullPadding_shifted_variable_rare_deletion
    (hTheta : ModFiveThetaInput) (hBr : BravermanDepth22Input) :
    ∃ A : ℕ, 1000 ≤ A ∧
      ∀ (W C : ℝ) (hW : 10 ≤ W) (_hC : 0 ≤ C), ∀ᶠ L : ℝ in atTop,
      ∀ (h : ℕ) (hL : 1 ≤ L)
      (hlocal : ∀ p ∈ centeredPrimePool ∅ (L ^ (199 / 200 : ℝ)) W
        (primeSupplyCount W L), ¬p ∣ h) (η : ℝ), 0 < η → η ≤ 1 →
      ∀ (bins : Finset ℤ) (eligible : ℤ → ℕ → ℕ → Prop),
      (∀ j ∈ bins, ∀ d q, eligible j d q → PaddingPairEligible L η d q) →
      (bins.card : ℝ) ≤ Real.exp (C * Real.log L) →
      let J := primeSupplyCount W L
      let P := centeredPrimeBands ∅ (L ^ (199 / 200 : ℝ)) W J
      let Q := paddingPrimeSupply ∅ L
      let M := ⌊100 * Real.log L⌋₊
      ∀ (site : ℤ → ℕ → ℕ → ℤ) (a N : ℤ → ℕ), (∀ j ∈ bins, Real.exp (L ^ A / 2) ≤ (N j : ℝ)) →
      (∑ j ∈ bins, uniformAverage (fun x : Fin (N j) =>
        shiftedProhibitedRow (fullPaddingTraceFamily h W L (eligible j) hL (by linarith) hlocal)
          ⌊L ^ (1 / 10 : ℝ)⌋₊ (primeTupleDivisors P) (canonicalPairPadding Q M (eligible j))
            (site j) (a j + x.val))) ≤
        Real.exp (-L ^ (9 / 10 : ℝ)) + bins.card * Real.exp (101 * L) * Real.exp (-(L ^ 9)) := by
  obtain ⟨A, hA, hb⟩ := eventually_fullPadding_shifted_rare_deletion hTheta hBr
  refine ⟨A, hA, ?_⟩
  intro W C hW hC
  have hb := hb W C hW hC
  filter_upwards [hb] with L hb
  intro h hL hlocal η hη hηone bins eligible he hbins
  dsimp only
  intro site a N hN
  by_cases hempty : bins = ∅
  · subst bins
    simp only [sum_empty, card_empty, Nat.cast_zero, zero_mul, add_zero]
    positivity
  let T : ℝ := bins.card
  let cost := fun j : ℤ => uniformAverage (fun x : Fin (N j) =>
    shiftedProhibitedRow (fullPaddingTraceFamily h W L (eligible j) hL (by linarith) hlocal)
      ⌊L ^ (1 / 10 : ℝ)⌋₊
      (primeTupleDivisors (centeredPrimeBands ∅ (L ^ (199 / 200 : ℝ)) W (primeSupplyCount W L)))
      (canonicalPairPadding (paddingPrimeSupply ∅ L) ⌊100 * Real.log L⌋₊ (eligible j))
      (site j) (a j + x.val))
  have hT : 0 < T := by
    dsimp only [T]
    exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr hempty)
  have heach (j : ℤ) (hj : j ∈ bins) : T * cost j ≤
      Real.exp (-L ^ (9 / 10 : ℝ)) + T * Real.exp (101 * L) * Real.exp (-(L ^ 9)) :=
    hb h hL hlocal η hη hηone (eligible j) (he j hj) T hT.le hbins (site j) (a j) (N j) (hN j hj)
  have hsum : T * (∑ j ∈ bins, cost j) ≤
      T * (Real.exp (-L ^ (9 / 10 : ℝ)) + T * Real.exp (101 * L) * Real.exp (-(L ^ 9))) := by
    rw [mul_sum]
    calc
      _ ≤ ∑ _j ∈ bins, (Real.exp (-L ^ (9 / 10 : ℝ)) +
          T * Real.exp (101 * L) * Real.exp (-(L ^ 9))) := sum_le_sum heach
      _ = _ := by simp only [sum_const, nsmul_eq_mul]; rfl
  exact le_of_mul_le_mul_left hsum hT

noncomputable def fullPaddingShiftedSourceDeletion (h : ℕ) (W L η K : ℝ)
    (hL : 1 ≤ L) (hW : 1 ≤ W)
    (hlocal : ∀ p ∈ centeredPrimePool ∅ (L ^ (199 / 200 : ℝ)) W
      (primeSupplyCount W L), ¬p ∣ h)
    (bins : Finset ℤ) (c : ℕ → ℝ) (eligible : ℤ → ℕ → ℕ → Prop)
    (site : ℤ → ℕ → ℕ → ℤ) (a N : ℤ → ℕ) : ℝ :=
  let J := primeSupplyCount W L
  let P := centeredPrimeBands ∅ (L ^ (199 / 200 : ℝ)) W J
  let Q := paddingPrimeSupply ∅ L
  let R := boundedPaddingDivisors Q ⌊100 * Real.log L⌋₊
  let bad := fun j n => ProhibitedSite h ⌊L ^ (1 / 10 : ℝ)⌋₊
    (fun d q => (d, q) ∈ (fullPaddingTraceFamily h W L (eligible j) hL hW hlocal).pairs) n
  ∑ j ∈ bins, ∑ d ∈ primeTupleDivisors P, ∑ q ∈ R,
    uniformAverage (fun x : Fin (N j) => positiveDeletionAtom (primeTuplePool P) Q R
      η c L K W eligible bad j d q ((a j + x.val : ℤ) + site j d q))

/-- One endpoint, arbitrary pair-dependent translation and bin-dependent prefix.
Both constants precede W, the number-of-bins exponent, and the shift. -/
theorem eventually_fullPadding_shifted_source_deletion
    (hBr : BravermanDepth22Input) (hTheta : ModFiveThetaInput) :
    ∃ A : ℕ, 1000 ≤ A ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (W Cbins : ℝ) (hW : 10 ≤ W) (_hC : 0 ≤ Cbins), ∀ᶠ L : ℝ in atTop,
      ∀ (h : ℕ) (hL : 1 ≤ L)
      (hlocal : ∀ p ∈ centeredPrimePool ∅ (L ^ (199 / 200 : ℝ)) W
        (primeSupplyCount W L), ¬p ∣ h) (η K : ℝ), 0 < η → η ≤ 1 → 0 < K →
      ∀ (bins : Finset ℤ) (c : ℕ → ℝ) (eligible : ℤ → ℕ → ℕ → Prop),
      (bins.card : ℝ) ≤ Real.exp (Cbins * Real.log L) →
      (∀ j ∈ bins, ∀ d q, eligible j d q → PaddingPairEligible L η d q) →
      (∀ j ∈ bins, ∀ d q, eligible j d q → actualPaddingBin η (c d) j q) →
      ∀ (site : ℤ → ℕ → ℕ → ℤ) (a N : ℤ → ℕ),
      (∀ j ∈ bins, Real.exp (L ^ A / 2) ≤ (N j : ℝ)) →
      let J := primeSupplyCount W L
      let P := centeredPrimeBands ∅ (L ^ (199 / 200 : ℝ)) W J
      fullPaddingShiftedSourceDeletion h W L η K hL (by linarith) hlocal bins c eligible site a N /
        (paddingTiltNormalizer (paddingPrimeSupply ∅ L) * ∏ j, primeHarmonicMass (P j)) ≤
        (2 : ℝ) ^ J * (C / K + L ^ (-100 : ℝ) + Real.exp (-2 * W * J)) +
          2 * Real.exp (-L ^ (9 / 10 : ℝ)) := by
  obtain ⟨Ap, hAp, hp⟩ := hBr.eventually_shifted_padding_deletion_uniform hTheta
  obtain ⟨Ad, hAd, hd⟩ := hBr.eventually_shifted_tuple_degree_deletion
  obtain ⟨Ar, hAr, hr⟩ := eventually_fullPadding_shifted_variable_rare_deletion hTheta hBr
  obtain ⟨Cp, hCp, hp⟩ := hp ∅
  let A := Ap + Ad + Ar
  refine ⟨A, by dsimp [A]; omega, Cp, hCp, ?_⟩
  intro W Cbins hW hC
  have hr := hr W Cbins hW hC
  filter_upwards [hp, hd, hr, hTheta.eventually_actual_pool_masses ∅ W (by linarith),
    eventually_deletion_comparison_error Cbins hC, eventually_ge_atTop (4800 : ℝ)]
      with L hp hd hr hm herr hlarge
  intro h hL hlocal η K hη hηone hK bins c eligible hbins helig hbin site a N hN
  dsimp only
  let J := primeSupplyCount W L
  let P := centeredPrimeBands ∅ (L ^ (199 / 200 : ℝ)) W J
  let Q := paddingPrimeSupply ∅ L
  let R := boundedPaddingDivisors Q ⌊100 * Real.log L⌋₊
  let D := primeTupleDivisors P
  let data := fullPaddingTraceFamily h W L (fun _ _ => False) hL (by linarith) hlocal
  let hB := fullPaddingTraceFamily_residue_bound h W L (fun _ _ => False) hL (by linarith) hlocal
  let bad := fun j n => ProhibitedSite h ⌊L ^ (1 / 10 : ℝ)⌋₊
    (fun d q => (d, q) ∈ (fullPaddingTraceFamily h W L (eligible j) hL (by linarith) hlocal).pairs) n
  let S := paddingTiltNormalizer Q
  let V := ∏ j, primeHarmonicMass (P j)
  let pad := ∑ j ∈ bins, ∑ d ∈ D, ∑ q ∈ R, uniformAverage (fun x : Fin (N j) =>
    paddingRejectionAtom Q d.primeFactors R (actualPaddingBin η (c d) j) L K q
      ((a j + x.val : ℤ) + site j d q))
  let deg := ∑ j ∈ bins, ∑ d ∈ D, ∑ q ∈ R.filter (actualPaddingBin η (c d) j),
    uniformAverage (fun x : Fin (N j) =>
      positiveDegreeCost (primeTuplePool P) d.primeFactors W q ((a j + x.val : ℤ) + site j d q))
  let rare := ∑ j ∈ bins, ∑ d ∈ D, ∑ q ∈ R.filter (eligible j d),
    uniformAverage (fun x : Fin (N j) => actualPaddingCoefficient q *
      positivePrimeWeight d.primeFactors ((a j + x.val : ℤ) + site j d q) *
        if (q : ℤ) ∣ ((a j + x.val : ℤ) + site j d q) ∧ bad j ((a j + x.val : ℤ) + site j d q)
          then 1 else 0)
  have hN' (A' : ℕ) (hA' : A' ≤ A) (j : ℤ) (hj : j ∈ bins) :
      Real.exp (L ^ A' / 2) ≤ (N j : ℝ) :=
    (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (pow_le_pow_right₀ hL hA') (by norm_num))).trans (hN j hj)
  have hprime : ∀ j, ∀ p ∈ P j, p.Prime := centeredPrimeBands_prime _ _ _ _
  have hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l) :=
    centeredPrimeBands_disjoint _ _ _ _ (Real.rpow_nonneg (zero_le_one.trans hL) _) (by linarith)
  have hpool : (data.P ∪ data.Q).Nonempty := by
    by_contra hn
    have hempty : data.P = ∅ := not_nonempty_iff_eq_empty.mp
      (fun hp => hn (hp.mono subset_union_left))
    have hx := hm.2.2.1
    change 1 ≤ primeHarmonicMass data.P at hx
    rw [hempty] at hx
    norm_num [primeHarmonicMass] at hx
  have hJ : (J : ℝ) ≤ L ^ 2 := by
    have ht := (prime_trace_degree_budget W L (by linarith) hL).1
    have hj : (J : ℝ) ≤ ((J + ⌊100 * Real.log L⌋₊ : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_add_right J ⌊100 * Real.log L⌋₊
    have hl : Real.log L ≤ L :=
      (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    exact hj.trans (ht.trans (by nlinarith))
  have hR : R ⊆ retainedPrimeDivisors data.Q := filter_subset _ _
  have hdegree : ∀ q ∈ R, (q.primeFactors.card : ℝ) ≤ 100 * Real.log L := by
    intro q hq
    have hx : (q.primeFactors.card : ℝ) ≤ (⌊100 * Real.log L⌋₊ : ℝ) := by
      exact_mod_cast (mem_filter.mp hq).2
    exact hx.trans (prime_trace_degree_budget W L (by linarith) hL).2
  have hpad := hp h J ⌊100 * Real.log L⌋₊ ⌊Real.exp L⌋₊ data rfl hB hpool
    (Nat.floor_le (Real.exp_pos _).le) P rfl hprime hdisjoint hJ D subset_rfl R hR hdegree
      bins η K c hη hηone hK site a N (hN' Ap (by dsimp [A]; omega))
  have hdeg := hd h J ⌊100 * Real.log L⌋₊ ⌊Real.exp L⌋₊ data hB hpool
    (Nat.floor_le (Real.exp_pos _).le) P rfl hprime hdisjoint W hW
      (fun j => (hm.2.1 j).2.1) hJ
      (by have ht := primeSupplyCount_mul_bound W L (by linarith) hL; nlinarith [Real.log_nonneg hL])
      D subset_rfl R hR hdegree bins η c hη site a N (hN' Ad (by dsimp [A]; omega))
  have hrare := hr h hL hlocal η hη hηone bins eligible helig hbins site a N
    (hN' Ar (by dsimp [A]; omega))
  have hrare' : rare ≤ Real.exp (-L ^ (9 / 10 : ℝ)) +
      bins.card * Real.exp (101 * L) * Real.exp (-(L ^ 9)) := by
    simpa only [shiftedProhibitedRow, uniformAverage_finset_sum, canonicalPairPadding] using hrare
  have hS : 1 ≤ S := paddingTiltNormalizer_one_le Q
  have hV : 1 ≤ V := by
    apply one_le_prod₀
    intro j _
    exact (hm.2.1 j).1
  have hDcard : (D.card : ℝ) ≤ Real.exp (2 * L) := by
    have hc : D.card ≤ Fintype.card ((j : Fin J) → P j) := by
      exact (card_image_le).trans_eq card_univ
    have ht := primeTuple_card_le P hprime hdisjoint ⌊Real.exp (2 * L)⌋₊ (fun d =>
      centeredPrimeTuple_upper ∅ _ W L J
        (Real.rpow_pos_of_pos (zero_lt_one.trans_le hL) _) (by linarith)
        (primeSupplyScale_endpoint W L (by linarith) hL) (mem_image.mpr ⟨d, mem_univ _, rfl⟩))
    exact (show (D.card : ℝ) ≤ (⌊Real.exp (2 * L)⌋₊ : ℝ) by exact_mod_cast hc.trans ht).trans
      (Nat.floor_le (Real.exp_pos _).le)
  have herror := herr bins.card D.card R.card S V (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) hbins hDcard (boundedPaddingDivisors_card ∅ L hL) hS hV
  have hsplit := shifted_source_deletion_split (primeTuplePool P) Q D R bins η c L K W
    eligible bad (fun j hj d _ q _ => hbin j hj d q) site a N
  have hpad' : pad ≤ S * V * (2 : ℝ) ^ J * (Cp / K + L ^ (-100 : ℝ)) +
      2 * bins.card * D.card * R.card * Real.exp (-(L ^ 9)) := by
    change pad / S ≤ (2 : ℝ) ^ J * V * (Cp / K + L ^ (-100 : ℝ)) +
      (2 * bins.card * D.card * R.card * Real.exp (-(L ^ 9))) / S at hpad
    have hx := (div_le_iff₀ (show 0 < S from paddingTiltNormalizer_pos Q)).mp hpad
    rw [add_mul, div_mul_cancel₀ _ (show 0 < S from paddingTiltNormalizer_pos Q).ne'] at hx
    nlinarith
  have hdeg' : deg ≤ S * V * (2 : ℝ) ^ J * Real.exp (-2 * W * J) +
      bins.card * D.card * R.card * Real.exp (-(L ^ 9)) := by
    change deg ≤ ((2 : ℝ) ^ J * V) * S * Real.exp (-2 * W * J) +
      bins.card * D.card * R.card * Real.exp (-(L ^ 9)) at hdeg
    convert hdeg using 1; ring
  have hn := normalize_three_deletion_costs
    (fullPaddingShiftedSourceDeletion h W L η K hL (by linarith) hlocal bins c eligible site a N)
    pad deg rare S V ((2 : ℝ) ^ J) (Cp / K + L ^ (-100 : ℝ))
      (Real.exp (-2 * W * J)) (Real.exp (-L ^ (9 / 10 : ℝ)))
      (2 * bins.card * D.card * R.card * Real.exp (-(L ^ 9)))
      (bins.card * D.card * R.card * Real.exp (-(L ^ 9)))
      (bins.card * Real.exp (101 * L) * Real.exp (-(L ^ 9)))
    hS hV (Real.exp_pos _).le hsplit hpad' hdeg' hrare'
  have heq :
      (2 * bins.card * D.card * R.card * Real.exp (-(L ^ 9)) +
        bins.card * D.card * R.card * Real.exp (-(L ^ 9)) +
        bins.card * Real.exp (101 * L) * Real.exp (-(L ^ 9))) /
        (S * V) ≤ Real.exp (-L ^ (9 / 10 : ℝ)) := by
    convert herror using 1; ring
  change _ / (S * V) ≤ _
  linarith

/-- On the fixed tuple/padding pool, the full pair catalog is exactly the
numerical eligibility predicate. -/
lemma fullPaddingTraceFamily_pair_on_pool (h : ℕ) (W L : ℝ)
    (eligible : ℕ → ℕ → Prop) (hL : 1 ≤ L) (hW : 1 ≤ W)
    (hlocal : ∀ p ∈ centeredPrimePool ∅ (L ^ (199 / 200 : ℝ)) W
      (primeSupplyCount W L), ¬p ∣ h)
    (d q : ℕ)
    (hd : d ∈ primeTupleDivisors
      (centeredPrimeBands ∅ (L ^ (199 / 200 : ℝ)) W (primeSupplyCount W L)))
    (hq : q ∈ boundedPaddingDivisors (paddingPrimeSupply ∅ L) ⌊100 * Real.log L⌋₊) :
    (d, q) ∈ (fullPaddingTraceFamily h W L eligible hL hW hlocal).pairs ↔
      eligible d q := by
  change (d, q) ∈ primeFamilyPairs
    (centeredPrimeBands ∅ (L ^ (199 / 200 : ℝ)) W (primeSupplyCount W L))
    (paddingPrimeSupply ∅ L) ⌊100 * Real.log L⌋₊ eligible ↔ eligible d q
  rw [mem_primeFamilyPairs]
  exact ⟨fun hm => hm.2.2.2,
    fun he => ⟨hd, (mem_filter.mp hq).1, (mem_filter.mp hq).2, he⟩⟩

lemma fullPadding_complex_uncut_sub_retained_prefix (h : ℕ)
    (W L η : ℝ) (hL : 1 ≤ L) (hW : 1 ≤ W)
    (hlocal : ∀ p ∈ centeredPrimePool ∅ (L ^ (199 / 200 : ℝ)) W
      (primeSupplyCount W L), ¬p ∣ h)
    (c : ℕ → ℝ) (eligible : ℤ → ℕ → ℕ → Prop) (j : ℤ) (N : ℕ)
    (F G : ℤ → ℂ) (hF : ∀ n, ‖F n‖ ≤ 1) (hG : ∀ n, ‖G n‖ ≤ 1)
    (hbin : ∀ d q, eligible j d q → actualPaddingBin η (c d) j q) :
    let J := primeSupplyCount W L
    let P := centeredPrimeBands ∅ (L ^ (199 / 200 : ℝ)) W J
    let Q := paddingPrimeSupply ∅ L
    let R := boundedPaddingDivisors Q ⌊100 * Real.log L⌋₊
    let bad := fun k n => ProhibitedSite h ⌊L ^ (1 / 10 : ℝ)⌋₊
      (fun d q => (d, q) ∈ (fullPaddingTraceFamily h W L (eligible k) hL hW hlocal).pairs) n
    ‖canonicalComplexUncutPrefix h ∅ W L (eligible j) F G N -
      fullPaddingComplexPrefix h W L (eligible j) hL hW hlocal F G N‖ ≤
      (∑ d ∈ primeTupleDivisors P, ∑ q ∈ R,
        uniformAverage (fun x : Fin N => positiveDeletionAtom (primeTuplePool P) Q R
          η c L (Real.exp (4 * J)) W eligible bad j d q ((x.val + 1 : ℕ) : ℤ))) +
      (∑ d ∈ primeTupleDivisors P, ∑ q ∈ R,
        uniformAverage (fun x : Fin N => positiveDeletionAtom (primeTuplePool P) Q R
          η c L (Real.exp (4 * J)) W eligible bad j d q
            (((x.val + 1 : ℕ) : ℤ) + (h * q * d : ℕ)))) := by
  dsimp only
  let J := primeSupplyCount W L
  let P := centeredPrimeBands ∅ (L ^ (199 / 200 : ℝ)) W J
  let Q := paddingPrimeSupply ∅ L
  let R := boundedPaddingDivisors Q ⌊100 * Real.log L⌋₊
  let bad := fun k n => ProhibitedSite h ⌊L ^ (1 / 10 : ℝ)⌋₊
    (fun d q => (d, q) ∈ (fullPaddingTraceFamily h W L (eligible k) hL hW hlocal).pairs) n
  let active := fun d q => (d, q) ∈ (fullPaddingTraceFamily h W L (eligible j) hL hW hlocal).pairs
  have hp : ∀ i, ∀ p ∈ P i, p.Prime := centeredPrimeBands_prime _ _ _ _
  have hd : ∀ i k, k ≠ i → Disjoint (P i) (P k) := centeredPrimeBands_disjoint _ _ _ _
    (Real.rpow_nonneg (zero_le_one.trans hL) _) (zero_le_one.trans hW)
  have hcongr := untwistedRetainedPrefix_congr_eligible P R Q actualPaddingCoefficient
    active (eligible j) L (Real.exp (4 * J)) W (fun _ => actualPaddingDegreeCut Q L)
    h (fun _ _ _ => True) (fun z => ¬bad j z) F G N
    (fun d hd q hq => fullPaddingTraceFamily_pair_on_pool h W L (eligible j) hL hW hlocal d q hd hq)
  change ‖untwistedUncutPrefix P R (eligible j) h (fun _ _ _ => True) F G N -
    retainedComplexPrefix P R Q actualPaddingCoefficient active L (Real.exp (4 * J)) W
      (fun _ => actualPaddingDegreeCut Q L) h (fun _ _ _ => True)
      (fun z => ¬bad j z) F G N‖ ≤ _
  rw [retainedComplexPrefix_eq_numerical P hp hd R Q actualPaddingCoefficient active
    L (Real.exp (4 * J)) W (fun _ => actualPaddingDegreeCut Q L) h (fun _ _ _ => True)
    (fun z => ¬bad j z) F G N (by linarith), hcongr]
  exact complex_uncut_sub_retained_prefix_le P hp hd R Q η c L (Real.exp (4 * J)) W
    eligible h (fun _ _ _ => True) bad j N F G hF hG (fun d _ q _ => hbin d q)

lemma fullPadding_complex_weighted_correlation_deletion (h : ℕ)
    (W L η : ℝ) (hL : 1 ≤ L) (hW : 1 ≤ W)
    (hlocal : ∀ p ∈ centeredPrimePool ∅ (L ^ (199 / 200 : ℝ)) W
      (primeSupplyCount W L), ¬p ∣ h) (bins : Finset ℤ)
    (c : ℕ → ℝ) (eligible : ℤ → ℕ → ℕ → Prop) (N : ℤ → ℕ) (v : ℤ → ℂ)
    (F G : ℤ → ℂ) (hF : ∀ n, ‖F n‖ ≤ 1) (hG : ∀ n, ‖G n‖ ≤ 1)
    (hbin : ∀ j ∈ bins, ∀ d q, eligible j d q → actualPaddingBin η (c d) j q)
    (hv : ∀ j ∈ bins, ‖v j‖ ≤ 1) :
    ‖(∑ j ∈ bins, v j * canonicalComplexUncutPrefix h ∅ W L (eligible j) F G (N j)) -
      (∑ j ∈ bins, v j * fullPaddingComplexPrefix h W L (eligible j) hL hW hlocal F G (N j))‖ ≤
      fullPaddingShiftedSourceDeletion h W L η (Real.exp (4 * primeSupplyCount W L))
        hL hW hlocal bins c eligible (fun _ _ _ => 0) (fun _ => 1) N +
      fullPaddingShiftedSourceDeletion h W L η (Real.exp (4 * primeSupplyCount W L))
        hL hW hlocal bins c eligible (fun _ d q => (h * q * d : ℕ)) (fun _ => 1) N := by
  rw [← sum_sub_distrib]
  simp_rw [← mul_sub]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ j ∈ bins, ‖canonicalComplexUncutPrefix h ∅ W L (eligible j) F G (N j) -
        fullPaddingComplexPrefix h W L (eligible j) hL hW hlocal F G (N j)‖ := by
      apply sum_le_sum
      intro j hj
      rw [norm_mul]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (hv j hj) (norm_nonneg _)
    _ ≤ ∑ j ∈ bins, _ := sum_le_sum (fun j hj =>
      fullPadding_complex_uncut_sub_retained_prefix h W L η hL hW hlocal c eligible j (N j) F G hF hG (hbin j hj))
    _ = _ := by
      simp only [fullPaddingShiftedSourceDeletion, Nat.cast_one, prefix_start_one_add,
        sum_add_distrib, add_zero]

end LambertDigits.Correlation.Construction
