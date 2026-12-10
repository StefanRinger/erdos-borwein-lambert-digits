/- Module paths and namespaces were relocated; see PROVENANCE.md. -/



import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.PaddingBinSquare
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.PaddingRetainedProbability
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.PrimeReciprocalTheorem
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Fourier.ModFivePrimeNumberTheorem
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace LambertDigits.Correlation.Construction

open Finset Filter
open LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations
open scoped Classical

noncomputable section

/-- The padding supply with a moving cutoff. Both endpoints are explicit:
paddingPrimeSupply ∅ L ends at exp L, and the primes p≤L are removed. -/
def truncatedPaddingSupply (L : ℝ) : Finset ℕ :=
  paddingPrimeSupply ∅ L \ sievePrimesUpTo L

lemma truncatedPaddingSupply_eq_deleted (L : ℝ) :
    truncatedPaddingSupply L = paddingPrimeSupply (sievePrimesUpTo L) L := by
  simp [truncatedPaddingSupply, paddingPrimeSupply, deletedModFivePrimes]

lemma truncatedPaddingSupply_prime {L : ℝ} {p : ℕ}
    (hp : p ∈ truncatedPaddingSupply L) : p.Prime :=
  paddingPrimeSupply_prime (mem_sdiff.mp hp).1

lemma truncatedPaddingSupply_lower {L : ℝ} (hL : 0 ≤ L) {p : ℕ}
    (hp : p ∈ truncatedPaddingSupply L) : L < (p : ℝ) := by
  apply lt_of_not_ge
  intro hple
  apply (mem_sdiff.mp hp).2
  apply mem_filter.mpr
  exact ⟨mem_Iic.mpr ((Nat.le_floor_iff hL).mpr hple), truncatedPaddingSupply_prime hp⟩

lemma truncatedPaddingSupply_upper {L : ℝ} {p : ℕ}
    (hp : p ∈ truncatedPaddingSupply L) : (p : ℝ) ≤ Real.exp L := by
  have hp0 : p ∈ paddingPrimeSupply ∅ L := (mem_sdiff.mp hp).1
  exact modFivePrimesUpTo_le (Real.exp_pos L).le (mem_sdiff.mp hp0).1

/-- The moving exclusion contains every prime divisor of a positive shift
or modulus at most L. This supplies the hypothesis of the coprimality
lemmas for affine starting points. -/
lemma prime_divisor_mem_small_cutoff {L : ℝ} {l p : ℕ}
    (hL : 0 ≤ L) (hl : 0 < l) (hlL : (l : ℝ) ≤ L)
    (hp : p.Prime) (hpl : p ∣ l) : p ∈ sievePrimesUpTo L := by
  apply mem_filter.mpr
  refine ⟨mem_Iic.mpr ((Nat.le_floor_iff hL).mpr ?_), hp⟩
  exact (show (p : ℝ) ≤ (l : ℝ) by exact_mod_cast Nat.le_of_dvd hl hpl).trans hlL

/-- The same moving exclusion leaves the centered supplies unchanged
whenever their smallest prime already exceeds L. -/
theorem centeredPrimeSupply_truncate_irrelevant (L A W : ℝ) (i : ℕ)
    (hL : 0 ≤ L) (hA : 0 ≤ A) (hW : 0 ≤ W) (hcut : L ≤ Real.exp A) :
    centeredPrimeSupply (sievePrimesUpTo L) A W i =
      centeredPrimeSupply ∅ A W i := by
  ext p
  constructor
  · intro hp
    obtain ⟨hpi, hs, he⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hpi, hs, by simp⟩
  · intro hp
    have hmem := (modFivePrimeBand_mem (Real.exp_pos _).le (Real.exp_pos _).le).mp hp
    have hmono : A ≤ primeSupplyEndpoint A W i := by
      simpa only [primeSupplyEndpoint_zero] using
        primeSupplyEndpoint_mono A W hA hW (Nat.zero_le i)
    have hpL : L < (p : ℝ) :=
      hcut.trans_lt ((Real.exp_le_exp.mpr hmono).trans_lt hmem.1)
    apply (modFivePrimeBand_mem (Real.exp_pos _).le (Real.exp_pos _).le).mpr
    refine ⟨hmem.1, hmem.2.1, hmem.2.2.1, ?_⟩
    intro hs
    exact (not_lt_of_ge (sievePrimesUpTo_le L hL p hs)) hpL

lemma paddingAvailable_mean_mono {Q S : Finset ℕ} (hQS : Q ⊆ S) :
    (∑ p : Q, 5 / ((p.val : ℝ) + 4)) ≤
      ∑ p : S, 5 / ((p.val : ℝ) + 4) := by
  rw [sum_coe_sort Q (fun p : ℕ => 5 / ((p : ℝ) + 4)),
    sum_coe_sort S (fun p : ℕ => 5 / ((p : ℝ) + 4))]
  apply sum_le_sum_of_subset_of_nonneg hQS
  intro p hp hnot
  positivity

lemma reciprocalPadding_count_mono {Q S : Finset ℕ} (hQS : Q ⊆ S) :
    (reciprocalPaddingLaw Q).average booleanCount ≤
      (reciprocalPaddingLaw S).average booleanCount := by
  rw [reciprocal_padding_count_average, reciprocal_padding_count_average]
  rw [sum_coe_sort Q (fun p : ℕ => 4 / ((p : ℝ) + 4)),
    sum_coe_sort S (fun p : ℕ => 4 / ((p : ℝ) + 4))]
  apply sum_le_sum_of_subset_of_nonneg hQS
  intro p hp hnot
  positivity

lemma reciprocalPadding_log_mono {Q S : Finset ℕ} (hQS : Q ⊆ S) :
    (reciprocalPaddingLaw Q).average (paddingLog Q) ≤
      (reciprocalPaddingLaw S).average (paddingLog S) := by
  rw [reciprocal_padding_log_average, reciprocal_padding_log_average]
  rw [sum_coe_sort Q (fun p : ℕ => (4 / ((p : ℝ) + 4)) * Real.log p),
    sum_coe_sort S (fun p : ℕ => (4 / ((p : ℝ) + 4)) * Real.log p)]
  apply sum_le_sum_of_subset_of_nonneg hQS
  intro p hp hnot
  exact mul_nonneg (by positivity) (log_nat_nonneg p)

/-- The three means required for degree deletion and retained bin mass
are obtained solely from the full supply with E=∅. -/
theorem truncatedPadding_mean_bounds :
    ∀ᶠ L : ℝ in atTop,
      (∑ p : truncatedPaddingSupply L, 5 / ((p.val : ℝ) + 4)) ≤ 4 * Real.log L ∧
      (reciprocalPaddingLaw (truncatedPaddingSupply L)).average booleanCount ≤
        4 * Real.log L ∧
      (reciprocalPaddingLaw (truncatedPaddingSupply L)).average
          (paddingLog (truncatedPaddingSupply L)) ≤ 4 * L := by
  filter_upwards [modFiveThetaInput.eventually_padding_mean ∅,
    modFiveThetaInput.eventually_reciprocal_padding_count_mean ∅,
    modFiveThetaInput.eventually_reciprocal_padding_log_mean ∅]
    with L ha hc hl
  have hsub : truncatedPaddingSupply L ⊆ paddingPrimeSupply ∅ L := sdiff_subset
  refine ⟨(paddingAvailable_mean_mono hsub).trans ha,
    (reciprocalPadding_count_mono hsub).trans hc, ?_⟩
  apply (reciprocalPadding_log_mono hsub).trans
  rw [reciprocal_padding_log_average]
  exact hl

/-- Finite loss estimate without asymptotic or prime-distribution hypotheses.
In particular, no threshold for fixed E is applied to E=E(L). -/
theorem paddingOscillation_sdiff_loss (Q S : Finset ℕ) (t : ℝ) :
    paddingOscillation Q t - 2 * (∑ p ∈ S, 1 / (p : ℝ)) ≤
      paddingOscillation (Q \ S) t := by
  have hsmall : paddingOscillation (Q ∩ S) t ≤ 2 * (∑ p ∈ S, 1 / (p : ℝ)) := by
    calc
      _ ≤ ∑ p ∈ Q ∩ S, 2 / (p : ℝ) := by
        apply sum_le_sum
        intro p hp
        exact div_le_div_of_nonneg_right (one_sub_cos_bounds _).2 (Nat.cast_nonneg p)
      _ ≤ ∑ p ∈ S, 2 / (p : ℝ) := by
        apply sum_le_sum_of_subset_of_nonneg inter_subset_right
        intro p hp hnot
        positivity
      _ = _ := by
        rw [mul_sum]
        apply sum_congr rfl
        intro p hp
        ring
  have hsplit := sum_inter_add_sum_sdiff Q S
    (fun p : ℕ => (1 - Real.cos (t * Real.log p)) / (p : ℝ))
  change paddingOscillation (Q ∩ S) t + paddingOscillation (Q \ S) t =
    paddingOscillation Q t at hsplit
  linarith

/-- A uniform lower oscillation bound with explicit loss 2 log log L.
The constant is chosen before L and t. -/
theorem truncatedPadding_oscillation_of_inputs
    (hP : ModFiveThetaInput) (hM : PrimeReciprocalInput) :
    ∃ C : ℝ, ∀ (L t : ℝ), 2 ≤ L → |t| ≤ 2 →
      (3 / 4 : ℝ) * Real.log (1 + L * |t|) -
          (C + 2 * Real.log (Real.log L)) ≤
        paddingOscillation (truncatedPaddingSupply L) t := by
  obtain ⟨C₀, hC₀, hfull⟩ := hP.padding_oscillation ∅
  obtain ⟨C₁, hm⟩ := hM
  refine ⟨C₀ + 2 * C₁, ?_⟩
  intro L t hL ht
  have hbase := hfull L t (by linarith) ht
  have hprimes := (abs_le.mp (hm L hL)).2
  have hdelete := paddingOscillation_sdiff_loss (paddingPrimeSupply ∅ L)
    (sievePrimesUpTo L) t
  change paddingOscillation (paddingPrimeSupply ∅ L) t -
    2 * (∑ p ∈ sievePrimesUpTo L, 1 / (p : ℝ)) ≤
      paddingOscillation (truncatedPaddingSupply L) t at hdelete
  linarith

/-- The small-ball bound for the actual independent padding-difference
space, with an absolute constant and absolute starting point L=2. -/
theorem truncatedPadding_small_ball_of_inputs
    (hP : ModFiveThetaInput) (hM : PrimeReciprocalInput) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 2 ≤ L →
      (paddingDifferenceLaw (truncatedPaddingSupply L)
        (fun _ hp => (truncatedPaddingSupply_prime hp).two_le)).probability
          (fun x => |paddingDifferenceValue (truncatedPaddingSupply L) x| ≤ 1) ≤
        C * (Real.log L) ^ (16 / 5 : ℝ) / L := by
  obtain ⟨C₀, hosc⟩ := truncatedPadding_oscillation_of_inputs hP hM
  refine ⟨20 * Real.exp ((8 / 5 : ℝ) * C₀ + 64 / 5), by positivity, ?_⟩
  intro L hL
  have hLp : 0 < L := by linarith
  have hlog : 0 < Real.log L := Real.log_pos (by linarith)
  have hball := paddingDifference_small_ball (truncatedPaddingSupply L)
    (fun _ hp => (truncatedPaddingSupply_prime hp).two_le)
    L (C₀ + 2 * Real.log (Real.log L)) hLp (by
      intro t ht
      apply hosc L t hL
      rw [abs_of_nonneg ht.1]
      linarith [ht.2])
  apply hball.trans_eq
  rw [Real.rpow_def_of_pos hlog]
  rw [show (8 / 5 : ℝ) * (C₀ + 2 * Real.log (Real.log L)) + 64 / 5 =
    ((8 / 5 : ℝ) * C₀ + 64 / 5) + Real.log (Real.log L) * (16 / 5) by ring]
  rw [Real.exp_add]
  ring

theorem truncatedPadding_small_ball :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 2 ≤ L →
      (paddingDifferenceLaw (truncatedPaddingSupply L)
        (fun _ hp => (truncatedPaddingSupply_prime hp).two_le)).probability
          (fun x => |paddingDifferenceValue (truncatedPaddingSupply L) x| ≤ 1) ≤
        C * (Real.log L) ^ (16 / 5 : ℝ) / L :=
  truncatedPadding_small_ball_of_inputs modFiveThetaInput primeReciprocalInput

/-- The bin-square bound used here is also uniform in the bin width,
common translation, and finite choice of bin indices. -/
theorem truncatedPadding_bin_square :
    ∃ C : ℝ, 0 < C ∧ ∀ (L η c : ℝ) (B : Finset ℤ),
      2 ≤ L → 0 < η → η ≤ 1 →
      (paddingAvailableLaw (truncatedPaddingSupply L)
        (fun _ hp => (truncatedPaddingSupply_prime hp).two_le)).average (fun a =>
          ∑ j ∈ B, (paddingBinMass (truncatedPaddingSupply L) a η c j) ^ 2) ≤
        C * (Real.log L) ^ (16 / 5 : ℝ) / L := by
  obtain ⟨C, hC, hball⟩ := truncatedPadding_small_ball
  refine ⟨C, hC, ?_⟩
  intro L η c B hL hη hη1
  exact (padding_bin_square_small_ball _ _ η c hη hη1 B).trans (hball L hL)

/-- The additional polylogarithmic factor is absorbed by the actual
2^J / exp(4J) deletion error. The theorem is uniform over all
J≥τ log L - 1, including J=⌊τ log L⌋. -/
theorem truncatedPadding_polylog_absorbed (C τ : ℝ) (hC : 0 < C) (hτ : 0 < τ) :
    ∀ᶠ L : ℝ in atTop, ∀ J : ℕ, τ * Real.log L - 1 ≤ (J : ℝ) →
      C * (2 : ℝ) ^ J / Real.exp (4 * (J : ℝ)) *
          (Real.log L) ^ (16 / 5 : ℝ) ≤ Real.exp (-(J : ℝ)) := by
  have hsmall := (isLittleO_log_rpow_rpow_atTop (16 / 5 : ℝ) hτ).bound
    (div_pos (Real.exp_pos (-1)) hC)
  filter_upwards [hsmall, eventually_gt_atTop (1 : ℝ)] with L hsmall hL
  have hLp : 0 < L := zero_lt_one.trans hL
  have hlog : 0 < Real.log L := Real.log_pos hL
  have hpow : 0 ≤ (Real.log L) ^ (16 / 5 : ℝ) := Real.rpow_nonneg hlog.le _
  have hLpow : 0 ≤ L ^ τ := Real.rpow_nonneg hLp.le _
  rw [Real.norm_of_nonneg hpow, Real.norm_of_nonneg hLpow] at hsmall
  have hscaled := mul_le_mul_of_nonneg_left hsmall hC.le
  have hpoly : C * (Real.log L) ^ (16 / 5 : ℝ) ≤
      Real.exp (τ * Real.log L - 1) := by
    calc
      _ ≤ C * (Real.exp (-1) / C * L ^ τ) := hscaled
      _ = Real.exp (τ * Real.log L - 1) := by
        rw [Real.rpow_def_of_pos hLp]
        have hcanc : C * (Real.exp (-1) / C * Real.exp (Real.log L * τ)) =
            Real.exp (-1) * Real.exp (Real.log L * τ) := by
          field_simp [hC.ne']
        rw [hcanc, ← Real.exp_add]
        congr 1
        ring
  intro J hJ
  have hpolyJ := hpoly.trans (Real.exp_le_exp.mpr hJ)
  have htwo : (2 : ℝ) ^ J ≤ Real.exp (J : ℝ) := by
    calc
      _ ≤ (Real.exp 1) ^ J := by
        gcongr
        linarith [Real.add_one_le_exp (1 : ℝ)]
      _ = _ := Real.exp_one_pow J
  calc
    _ = (2 : ℝ) ^ J * (C * (Real.log L) ^ (16 / 5 : ℝ)) /
        Real.exp (4 * (J : ℝ)) := by ring
    _ ≤ Real.exp (J : ℝ) * Real.exp (J : ℝ) / Real.exp (4 * (J : ℝ)) :=
      div_le_div_of_nonneg_right (mul_le_mul htwo hpolyJ (mul_nonneg hC.le hpow)
        (Real.exp_pos _).le) (Real.exp_pos _).le
    _ = Real.exp (-2 * (J : ℝ)) := by
      rw [← Real.exp_add, ← Real.exp_sub]
      congr 1
      ring
    _ ≤ Real.exp (-(J : ℝ)) := by
      apply Real.exp_le_exp.mpr
      nlinarith [show (0 : ℝ) ≤ (J : ℝ) by positivity]

/-! For the shorter full-padding route, only the normalizer of the removed
small primes is paid. The full internal anti-concentration law can stay
unchanged. These bounds use the same Mertens input already imported above. -/

lemma paddingTiltNormalizer_le_exp_reciprocal (Q : Finset ℕ) :
    paddingTiltNormalizer Q ≤ Real.exp (4 * ∑ p ∈ Q, 1 / (p : ℝ)) := by
  calc
    _ = ∏ p ∈ Q, (1 + 4 / (p : ℝ)) := by
      exact Finset.prod_coe_sort Q (fun p : ℕ => 1 + 4 / (p : ℝ))
    _ ≤ Real.exp (∑ p ∈ Q, 4 / (p : ℝ)) :=
      Real.prod_one_add_le_exp_sum Q (fun _ => by positivity)
    _ = _ := by
      congr 1
      rw [mul_sum]
      apply sum_congr rfl
      intro p hp
      ring

/-- Absolute polylogarithmic cost of retaining all small padding primes
inside the graph while masking them out of the selected numerical pairs. -/
theorem smallPrime_paddingNormalizer_of_input (hM : PrimeReciprocalInput) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 2 ≤ L →
      ∀ Q : Finset ℕ, Q ⊆ sievePrimesUpTo L →
        paddingTiltNormalizer Q ≤ C * (Real.log L) ^ (4 : ℝ) := by
  obtain ⟨CM, hCM⟩ := hM
  refine ⟨Real.exp (4 * CM), Real.exp_pos _, ?_⟩
  intro L hL Q hQ
  have hlog : 0 < Real.log L := Real.log_pos (by linarith)
  have hsum : (∑ p ∈ Q, 1 / (p : ℝ)) ≤ Real.log (Real.log L) + CM := by
    have hmono : (∑ p ∈ Q, 1 / (p : ℝ)) ≤
        ∑ p ∈ sievePrimesUpTo L, 1 / (p : ℝ) :=
      sum_le_sum_of_subset_of_nonneg hQ (fun _ _ _ => by positivity)
    have hupper := (abs_le.mp (hCM L hL)).2
    linarith
  calc
    _ ≤ Real.exp (4 * ∑ p ∈ Q, 1 / (p : ℝ)) :=
      paddingTiltNormalizer_le_exp_reciprocal Q
    _ ≤ Real.exp (4 * (Real.log (Real.log L) + CM)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsum (by norm_num))
    _ = _ := by
      rw [Real.rpow_def_of_pos hlog, ← Real.exp_add]
      congr 1
      ring

theorem smallPrime_paddingNormalizer :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 2 ≤ L →
      ∀ Q : Finset ℕ, Q ⊆ sievePrimesUpTo L →
        paddingTiltNormalizer Q ≤ C * (Real.log L) ^ (4 : ℝ) :=
  smallPrime_paddingNormalizer_of_input primeReciprocalInput

lemma fullPadding_removed_subset_small (L : ℝ) :
    paddingPrimeSupply ∅ L \ truncatedPaddingSupply L ⊆ sievePrimesUpTo L := by
  intro p hp
  by_contra hn
  exact (mem_sdiff.mp hp).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp hp).1, hn⟩)

theorem fullPadding_removed_normalizer :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 2 ≤ L →
      paddingTiltNormalizer (paddingPrimeSupply ∅ L \ truncatedPaddingSupply L) ≤
        C * (Real.log L) ^ (4 : ℝ) := by
  obtain ⟨C, hC, hbound⟩ := smallPrime_paddingNormalizer
  exact ⟨C, hC, fun L hL =>
    hbound L hL _ (fullPadding_removed_subset_small L)⟩

/-- A fixed polylogarithmic full/truncated normalizer loss consumes only
half of the graph saving. All J above the same absolute logarithmic lower
bound are covered simultaneously. -/
theorem padding_polylog_absorbed (C τ r : ℝ) (hC : 0 < C) (hτ : 0 < τ) :
    ∀ᶠ L : ℝ in atTop, ∀ J : ℕ, τ * Real.log L - 1 ≤ (J : ℝ) →
      C * (Real.log L) ^ r * Real.exp (-(J : ℝ)) ≤
        Real.exp (-(J : ℝ) / 2) := by
  have hsmall := (isLittleO_log_rpow_rpow_atTop r (half_pos hτ)).bound
    (div_pos (Real.exp_pos (-(1 / 2 : ℝ))) hC)
  filter_upwards [hsmall, eventually_gt_atTop (1 : ℝ)] with L hsmall hL
  have hLp : 0 < L := zero_lt_one.trans hL
  have hlog : 0 < Real.log L := Real.log_pos hL
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog.le r),
    Real.norm_of_nonneg (Real.rpow_nonneg hLp.le (τ / 2))] at hsmall
  have hscaled := mul_le_mul_of_nonneg_left hsmall hC.le
  have hpoly : C * (Real.log L) ^ r ≤ Real.exp ((τ * Real.log L - 1) / 2) := by
    calc
      _ ≤ C * (Real.exp (-(1 / 2 : ℝ)) / C * L ^ (τ / 2)) := hscaled
      _ = Real.exp ((τ * Real.log L - 1) / 2) := by
        rw [Real.rpow_def_of_pos hLp]
        have hcanc : C * (Real.exp (-(1 / 2 : ℝ)) / C *
            Real.exp (Real.log L * (τ / 2))) =
            Real.exp (-(1 / 2 : ℝ)) * Real.exp (Real.log L * (τ / 2)) := by
          field_simp [hC.ne']
        rw [hcanc, ← Real.exp_add]
        congr 1
        ring
  intro J hJ
  have hpolyJ : C * (Real.log L) ^ r ≤ Real.exp ((J : ℝ) / 2) :=
    hpoly.trans (Real.exp_le_exp.mpr (by linarith))
  calc
    _ ≤ Real.exp ((J : ℝ) / 2) * Real.exp (-(J : ℝ)) :=
      mul_le_mul_of_nonneg_right hpolyJ (Real.exp_pos _).le
    _ = _ := by
      rw [← Real.exp_add]
      congr 1
      ring

end

end LambertDigits.Correlation.Construction
