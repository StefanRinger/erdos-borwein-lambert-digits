import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Fourier.FejerBounds
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Entropy.Geometric
import LambertDigits.Averages.Basic.Harmonic

/-! # First absolute moment of the discrete Fejér dither

Each positive centered integer distance has at most two grid points. We split the
finite sum at `K=M/F`, use `K_F≤F` below the cutoff and the reciprocal tail bound above
it. Harmonic sums are bounded by logarithmic differences, so the estimate is entirely
finite (the discrete version of Lemma).
-/

open Finset Real

namespace LambertDigits.Averages

variable {M : ℕ} [NeZero M]

/-- A centered integer magnitude occurs at most twice on the grid.
-/
theorem card_grid_magnitude_fiber_le_two (n : ℕ) :
    ((univ : Finset (ZMod M)).filter fun k => k.valMinAbs.natAbs = n).card ≤ 2 := by
  have hsub : ((univ : Finset (ZMod M)).filter fun k => k.valMinAbs.natAbs = n) ⊆
      {(n : ZMod M), -(n : ZMod M)} := by
    intro k hk
    have hkn := (mem_filter.mp hk).2
    have hcast := ZMod.natCast_natAbs_valMinAbs k
    rw [hkn] at hcast
    simp only [mem_insert, mem_singleton]
    split_ifs at hcast with hsign
    · exact Or.inl hcast.symm
    · exact Or.inr (by simpa only [neg_neg] using (congrArg Neg.neg hcast).symm)
  have hcard : ({(n : ZMod M), -(n : ZMod M)} : Finset (ZMod M)).card ≤ 2 := by
    rcases card_pair_eq_one_or_two (a := (n : ZMod M)) (b := -(n : ZMod M)) with h | h <;> omega
  exact (card_le_card hsub).trans hcard

/-- A grid sum can be grouped by the absolute value of its centered representative.
-/
theorem sum_grid_magnitude_eq (f : ℕ → ℝ) :
    ∑ k : ZMod M, f k.valMinAbs.natAbs =
      ∑ n ∈ range (M / 2 + 1),
        ((((univ : Finset (ZMod M)).filter fun k => k.valMinAbs.natAbs = n).card : ℝ) * f n) := by
  have hmap : ∀ k ∈ (univ : Finset (ZMod M)), k.valMinAbs.natAbs ∈ range (M / 2 + 1) := by
    intro k _
    exact mem_range.mpr (Nat.lt_succ_of_le k.natAbs_valMinAbs_le)
  have hfiber := sum_fiberwise_of_maps_to (s := (univ : Finset (ZMod M)))
    (t := range (M / 2 + 1)) (g := fun k : ZMod M => k.valMinAbs.natAbs)
    hmap (fun k => f k.valMinAbs.natAbs)
  rw [← hfiber]
  refine sum_congr rfl fun n _ => ?_
  calc ∑ k ∈ (univ : Finset (ZMod M)) with k.valMinAbs.natAbs = n, f k.valMinAbs.natAbs
      = ∑ _k ∈ (univ : Finset (ZMod M)) with _k.valMinAbs.natAbs = n, f n :=
        sum_congr rfl fun k hk => congrArg f (mem_filter.mp hk).2
    _ = _ := by rw [sum_const, nsmul_eq_mul]

/-- Summing a nonnegative function of centered distance costs at most a factor of two.
-/
theorem sum_grid_magnitude_le_two (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) :
    ∑ k : ZMod M, f k.valMinAbs.natAbs ≤ 2 * ∑ n ∈ range (M / 2 + 1), f n := by
  rw [sum_grid_magnitude_eq, mul_sum]
  refine sum_le_sum fun n _ => mul_le_mul_of_nonneg_right ?_ (hf n)
  exact Nat.cast_le.mpr (card_grid_magnitude_fiber_le_two (M := M) n)

/-- A piecewise majorant for the first-moment contribution at integer distance `n`.
-/
noncomputable def fejerMomentEnvelope (F M K n : ℕ) : ℝ :=
  if n ≤ K then (F : ℝ) * n / (M : ℝ) ^ 2 else 1 / (4 * (F : ℝ) * n)

/-- The Fejér moment majorant is nonnegative.
-/
theorem fejerMomentEnvelope_nonneg (F M K n : ℕ) : 0 ≤ fejerMomentEnvelope F M K n := by
  unfold fejerMomentEnvelope
  split_ifs <;> positivity

/-- The pointwise Fejér bounds control the moment envelope at any cutoff.
-/
theorem fejerWeight_mul_abs_le_envelope {F : ℕ} (hF : 0 < F) (K : ℕ) (k : ZMod M) :
    fejerWeight F k * |fejerReal k| ≤ fejerMomentEnvelope F M K k.valMinAbs.natAbs := by
  unfold fejerMomentEnvelope
  split_ifs with hk
  · calc fejerWeight F k * |fejerReal k|
        ≤ ((F : ℝ) / M) * |fejerReal k| :=
          mul_le_mul_of_nonneg_right (fejerWeight_le hF k) (abs_nonneg _)
      _ = (F : ℝ) * k.valMinAbs.natAbs / (M : ℝ) ^ 2 := by
          rw [abs_fejerReal]
          ring
  · exact fejerWeight_mul_abs_le hF k (by omega)

/-- The Fejér first absolute moment is bounded by twice the one-sided envelope sum.
-/
theorem fejerSample_mean_abs_le_envelope {F : ℕ} (hF : 0 < F) (hFM : F ≤ M) (K : ℕ) :
    (fejerSample hF hFM).mean (fun k => |fejerReal k|) ≤
      2 * ∑ n ∈ range (M / 2 + 1), fejerMomentEnvelope F M K n := by
  exact (sum_le_sum (fun k (_ : k ∈ (univ : Finset (ZMod M))) =>
    fejerWeight_mul_abs_le_envelope hF K k)).trans
      (sum_grid_magnitude_le_two _ (fejerMomentEnvelope_nonneg F M K))

/-- Splitting the envelope at its integer cutoff gives a polynomial part and a harmonic
part.
-/
theorem sum_fejerMomentEnvelope {F M K m : ℕ} (hKm : K ≤ m) :
    ∑ n ∈ range (m + 1), fejerMomentEnvelope F M K n =
      (F : ℝ) / (M : ℝ) ^ 2 * (∑ n ∈ range (K + 1), (n : ℝ)) +
        (1 / (4 * (F : ℝ))) * ∑ n ∈ Ioc K m, (1 : ℝ) / n := by
  have hIco : Ico (K + 1) (m + 1) = Ioc K m := by ext n; simp only [mem_Ico, mem_Ioc]; omega
  rw [← sum_range_add_sum_Ico (fejerMomentEnvelope F M K) (Nat.succ_le_succ hKm), hIco]
  congr 1
  · rw [mul_sum]
    refine sum_congr rfl fun n hn => ?_
    rw [fejerMomentEnvelope, if_pos (by have h := mem_range.mp hn; omega)]
    ring
  · rw [mul_sum]
    refine sum_congr rfl fun n hn => ?_
    rw [fejerMomentEnvelope, if_neg (not_le.mpr (mem_Ioc.mp hn).1)]
    ring

/-- A finite harmonic tail is bounded by the logarithmic difference of its endpoints.
-/
theorem sum_Ioc_inv_le_log_sub {K : ℕ} (hK : 0 < K) :
    ∀ m, K ≤ m → ∑ n ∈ Ioc K m, (1 : ℝ) / n ≤ log m - log K := by
  intro m hKm
  induction m, hKm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [sum_Ioc_succ_top hm]
    have hinv := inv_succ_le_log_sub (k := m) (by omega)
    push_cast
    linarith

/-- The sum of the first `K` nonnegative integers, in a form convenient for the Fejér
main term.
-/
theorem sum_range_natCast_eq (K : ℕ) :
    ∑ n ∈ range (K + 1), (n : ℝ) = (K : ℝ) * (K + 1) / 2 := by
  have h := sum_range_id_mul_two (K + 1)
  simp only [Nat.add_sub_cancel] at h
  have hr := congrArg (fun n : ℕ => (n : ℝ)) h
  push_cast at hr
  linarith

omit [NeZero M] in
/-- For `M=FK` with `F≥2`, the cutoff is no larger than the centered half-grid.
-/
theorem fejer_cutoff_le_half {F K : ℕ} (hF : 2 ≤ F) (hM : F * K = M) : K ≤ M / 2 := by
  have h := Nat.mul_le_mul_right K hF
  omega

omit [NeZero M] in
/-- The polynomial part of the Fejér moment gives exactly `1/F+1/M`.
-/
theorem two_mul_fejerMoment_mainTerm {F K : ℕ} (hF : 0 < F) (hK : 0 < K)
    (hM : F * K = M) :
    2 * ((F : ℝ) / (M : ℝ) ^ 2 * (∑ n ∈ range (K + 1), (n : ℝ))) =
      1 / (F : ℝ) + 1 / M := by
  have hFr : (F : ℝ) ≠ 0 := by exact_mod_cast hF.ne'
  have hKr : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
  rw [sum_range_natCast_eq, ← hM]
  push_cast
  field_simp

omit [NeZero M] in
/-- The harmonic range has logarithmic ratio at most `log(F/2)`.
-/
theorem fejer_log_tail_le {F K : ℕ} (hF : 2 ≤ F) (hK : 0 < K) (hM : F * K = M) :
    log ((M / 2 : ℕ) : ℝ) - log K ≤ log ((F : ℝ) / 2) := by
  have hKm := fejer_cutoff_le_half hF hM
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hmr : (0 : ℝ) < (M / 2 : ℕ) := by exact_mod_cast hK.trans_le hKm
  have hhalf : 2 * ((M / 2 : ℕ) : ℝ) ≤ M := by
    exact_mod_cast (by omega : 2 * (M / 2) ≤ M)
  have hMr : (F : ℝ) * K = M := by exact_mod_cast hM
  have hratio : ((M / 2 : ℕ) : ℝ) / K ≤ (F : ℝ) / 2 := by
    rw [div_le_iff₀ hKr]
    nlinarith
  have hlog := log_le_log (div_pos hmr hKr) hratio
  rwa [log_div hmr.ne' hKr.ne'] at hlog

omit [NeZero M] in
/-- The finite Fejér envelope satisfies the following
logarithmic bound.
-/
theorem two_mul_sum_fejerMomentEnvelope_le {F K : ℕ} (hF : 2 ≤ F) (hK : 0 < K)
    (hM : F * K = M) :
    2 * ∑ n ∈ range (M / 2 + 1), fejerMomentEnvelope F M K n ≤
      1 / (F : ℝ) + 1 / M + log ((F : ℝ) / 2) / (2 * F) := by
  have hKm := fejer_cutoff_le_half hF hM
  have hmain := two_mul_fejerMoment_mainTerm (by omega : 0 < F) hK hM
  have htail := (sum_Ioc_inv_le_log_sub hK (M / 2) hKm).trans (fejer_log_tail_le hF hK hM)
  have htail' := mul_le_mul_of_nonneg_left htail
    (by positivity : (0 : ℝ) ≤ 1 / (2 * (F : ℝ)))
  rw [sum_fejerMomentEnvelope hKm]
  calc 2 * ((F : ℝ) / (M : ℝ) ^ 2 * (∑ n ∈ range (K + 1), (n : ℝ)) +
        (1 / (4 * (F : ℝ))) * ∑ n ∈ Ioc K (M / 2), (1 : ℝ) / n)
      = 2 * ((F : ℝ) / (M : ℝ) ^ 2 * (∑ n ∈ range (K + 1), (n : ℝ))) +
          (1 / (2 * (F : ℝ))) * ∑ n ∈ Ioc K (M / 2), (1 : ℝ) / n := by ring
    _ ≤ (1 / (F : ℝ) + 1 / M) + (1 / (2 * (F : ℝ))) * log ((F : ℝ) / 2) :=
        add_le_add hmain.le htail'
    _ = _ := by ring

/-- **Lemma, discrete Fejér moment.** If `F≥2` divides `M`, the noise supported on
centered `M`-grid points has first absolute moment at most
`1/F+1/M+log(F/2)/(2F)`.
-/
theorem fejerSample_mean_abs_le {F : ℕ} (hF : 2 ≤ F) (hdiv : F ∣ M) :
    (fejerSample (by omega : 0 < F) (Nat.le_of_dvd (NeZero.pos M) hdiv)).mean
      (fun k => |fejerReal k|) ≤
        1 / (F : ℝ) + 1 / M + log ((F : ℝ) / 2) / (2 * F) := by
  obtain ⟨K, hMK⟩ := hdiv
  have hK : 0 < K := Nat.pos_of_ne_zero (fun h => NeZero.ne M (by simpa [h] using hMK))
  exact (fejerSample_mean_abs_le_envelope (by omega : 0 < F)
    (Nat.le_of_dvd (NeZero.pos M) ⟨K, hMK⟩) K).trans
      (two_mul_sum_fejerMomentEnvelope_le hF hK hMK.symm)

/-- The paper's bandwidth factor absorbs the logarithm in the Fejér moment.
-/
theorem fejer_log_scale_bound {s₀ C : ℕ} (hs₀ : 0 < s₀) (hC : 4 ≤ C)
    (hlogC : 2 * log (s₀ : ℝ) + 4 ≤ C) :
    2 + log (((s₀ * C : ℕ) : ℝ) / 2) ≤ C := by
  have hs₀r : (0 : ℝ) < s₀ := by exact_mod_cast hs₀
  have hCr : (0 : ℝ) < C := by exact_mod_cast (by omega : 0 < C)
  have hlog := log_le_sub_one_of_pos (show (0 : ℝ) < (C : ℝ) / 2 by positivity)
  rw [Nat.cast_mul, show (s₀ : ℝ) * C / 2 = (s₀ : ℝ) * ((C : ℝ) / 2) by ring,
    log_mul hs₀r.ne' (by positivity)]
  nlinarith

/-- With the bandwidth factor from the paper, the scaled Fejér moment is at most
`1/2+s₀/M`.
-/
theorem fejerSample_scaled_mean_abs_le {s₀ C : ℕ} (hs₀ : 0 < s₀) (hC : 4 ≤ C)
    (hlogC : 2 * log (s₀ : ℝ) + 4 ≤ C) (hdiv : s₀ * C ∣ M) :
    (s₀ : ℝ) * (fejerSample (Nat.mul_pos hs₀ (by omega : 0 < C))
      (Nat.le_of_dvd (NeZero.pos M) hdiv)).mean (fun k => |fejerReal k|) ≤
        1 / 2 + (s₀ : ℝ) / M := by
  have hs₀r : (0 : ℝ) < s₀ := by exact_mod_cast hs₀
  have hCr : (0 : ℝ) < C := by exact_mod_cast (by omega : 0 < C)
  have hMr : (0 : ℝ) < M := by exact_mod_cast NeZero.pos M
  have hF : 2 ≤ s₀ * C := by nlinarith
  have hmoment := mul_le_mul_of_nonneg_left (fejerSample_mean_abs_le hF hdiv) hs₀r.le
  have hlog := fejer_log_scale_bound hs₀ hC hlogC
  calc (s₀ : ℝ) * (fejerSample (Nat.mul_pos hs₀ (by omega : 0 < C))
        (Nat.le_of_dvd (NeZero.pos M) hdiv)).mean (fun k => |fejerReal k|)
      ≤ (s₀ : ℝ) * (1 / ((s₀ * C : ℕ) : ℝ) + 1 / M +
          log (((s₀ * C : ℕ) : ℝ) / 2) / (2 * ((s₀ * C : ℕ) : ℝ))) := hmoment
    _ = (2 + log (((s₀ * C : ℕ) : ℝ) / 2)) / (2 * (C : ℝ)) + (s₀ : ℝ) / M := by
        push_cast
        field_simp
        ring
    _ ≤ 1 / 2 + (s₀ : ℝ) / M := by
        apply add_le_add _ le_rfl
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * C)]
        linarith

/-- **Lemma, discrete scaled Fejér moment.** The bandwidth factor and `M≥2F`
ensure `s₀ E|U|≤1`, as required by the code-perturbation estimate.
-/
theorem fejerSample_scaled_mean_abs_le_one {s₀ C : ℕ} (hs₀ : 0 < s₀) (hC : 4 ≤ C)
    (hlogC : 2 * log (s₀ : ℝ) + 4 ≤ C) (hdiv : s₀ * C ∣ M)
    (hM : 2 * (s₀ * C) ≤ M) :
    (s₀ : ℝ) * (fejerSample (Nat.mul_pos hs₀ (by omega : 0 < C))
      (Nat.le_of_dvd (NeZero.pos M) hdiv)).mean (fun k => |fejerReal k|) ≤ 1 := by
  have hsF : s₀ ≤ s₀ * C := Nat.le_mul_of_pos_right _ (by omega)
  have hsmall : (s₀ : ℝ) / M ≤ 1 / 2 := by
    have hMr : (0 : ℝ) < M := by exact_mod_cast NeZero.pos M
    have hMs : (2 : ℝ) * s₀ ≤ M := by exact_mod_cast (by omega : 2 * s₀ ≤ M)
    rw [div_le_iff₀ hMr]
    linarith
  exact (fejerSample_scaled_mean_abs_le hs₀ hC hlogC hdiv).trans (by linarith)

end LambertDigits.Averages
