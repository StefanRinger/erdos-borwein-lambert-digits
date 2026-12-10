import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Fourier.DitherReal
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Fourier.FejerMoment

/-! # Moments on the common dither sample

Independent enlargement preserves the original laws, expectations and entropies.
Each coordinate has its prescribed scalar noise law. The first absolute moments
therefore give the perturbation budget `1/4 + 1 + 1/10 ≤ 2` used to transfer the
smoothed entropy to the true code in Proposition.
-/

open Finset

namespace LambertDigits.Averages

namespace Sample

variable {ι κ α : Type*} (S : LambertDigits.Averages.Sample ι) (Q : LambertDigits.Averages.Sample κ)

/-- Independent enlargement preserves expectations of the first sample.
-/
theorem mean_prod_fst (f : ι → ℝ) : (S.prod Q).mean (fun p => f p.1) = S.mean f := by
  simp only [mean, prod, sum_product, ← sum_mul, ← mul_sum, Q.sum_w, mul_one]

/-- Independent enlargement preserves expectations of the second sample.
-/
theorem mean_prod_snd (f : κ → ℝ) : (S.prod Q).mean (fun p => f p.2) = Q.mean f := by
  simp only [mean, prod, sum_product, mul_assoc, ← mul_sum, ← sum_mul, S.sum_w, one_mul]

/-- Independent enlargement preserves the complete first-coordinate law.
-/
theorem law_prod_fst [DecidableEq α] (X : ι → α) (a : α) :
    (S.prod Q).law (fun p => X p.1) a = S.law X a := by
  have hf : ((S.s ×ˢ Q.s).filter fun p => X p.1 = a) =
      (S.s.filter fun i => X i = a) ×ˢ Q.s := filter_product_left (fun i => X i = a)
  change (∑ p ∈ (S.s ×ˢ Q.s).filter (fun p => X p.1 = a), S.w p.1 * Q.w p.2) = _
  rw [hf]
  simp only [sum_product, ← mul_sum, Q.sum_w, mul_one, law]

/-- Independent enlargement preserves the original entropy.
-/
theorem H_prod_fst [DecidableEq α] (X : ι → α) :
    (S.prod Q).H (fun p => X p.1) = S.H X := by
  apply mul_right_cancel₀ log_two_pos'.ne'
  rw [H_mul_log_two_eq_sum, H_mul_log_two_eq_sum]
  simp_rw [S.law_prod_fst Q X]
  exact S.mean_prod_fst Q (fun i => -Real.log (S.law X (X i)))

/-- One coordinate of an independent product has the original expectation.
-/
theorem power_mean_coord {T : ℕ} (f : ι → ℝ) (k : Fin T) :
    (S.power T).mean (fun x => f (x k)) = S.mean f := by
  have hp (x : Fin T → ι) : (∏ j, S.w (x j)) * f (x k) =
      ∏ j, S.w (x j) * (if j = k then f (x j) else 1) := by
    rw [prod_mul_distrib, prod_ite_eq', if_pos (mem_univ k)]
  have hs (j : Fin T) : (∑ i ∈ S.s, S.w i * (if j = k then f i else 1)) =
      if j = k then S.mean f else 1 := by
    by_cases h : j = k
    · simp only [h, if_true, mean]
    · simp only [if_neg h, mul_one, S.sum_w]
  change (∑ x ∈ Fintype.piFinset (fun _ : Fin T => S.s), (∏ j, S.w (x j)) * f (x k)) = _
  simp_rw [hp]
  rw [← prod_univ_sum (fun _ : Fin T => S.s)
    (fun j i => S.w i * (if j = k then f i else 1))]
  simp only [hs, prod_ite_eq', mem_univ, if_true]

end Sample

variable {M T q s₀ C : ℕ} [NeZero M]

/-- The first noise coordinate has exactly the scalar box moment.
-/
theorem boxFejerSample_mean_box_abs {F : ℕ} (hq : 0 < q) (hF : 0 < F) (hFM : F ≤ M)
    (j : Fin T) :
    (boxFejerSample T hq hF hFM).mean (fun p => |boxReal M q (p.1 j)|) =
      (boxSample q hq).mean (fun k => |boxReal M q k|) := by
  exact (Sample.mean_prod_fst ((boxSample q hq).power T) ((fejerSample hF hFM).power T)
    (fun v => |boxReal M q (v j)|)).trans
      ((boxSample q hq).power_mean_coord (fun k => |boxReal M q k|) j)

/-- The second noise coordinate has exactly the scalar Fejér moment.
-/
theorem boxFejerSample_mean_fejer_abs {F : ℕ} (hq : 0 < q) (hF : 0 < F) (hFM : F ≤ M)
    (j : Fin T) :
    (boxFejerSample T hq hF hFM).mean (fun p => |fejerReal (p.2 j)|) =
      (fejerSample hF hFM).mean (fun k => |fejerReal k|) := by
  exact (Sample.mean_prod_snd ((boxSample q hq).power T) ((fejerSample hF hFM).power T)
    (fun u => |fejerReal (u j)|)).trans
      ((fejerSample hF hFM).power_mean_coord (fun k => |fejerReal k|) j)

/-- The combined noise uses at most `5/4` of the scaled first-moment budget. The grid divisibility and parity assumptions are explicit.
-/
theorem boxFejerSample_scaled_mean_abs_le_five_fourths
    (hq : 0 < q) (heven : Even q) (hs₀ : 0 < s₀) (hM : q * s₀ = M)
    (hC : 4 ≤ C) (hlogC : 2 * Real.log s₀ + 4 ≤ C) (hdiv : s₀ * C ∣ M)
    (hFM : 2 * (s₀ * C) ≤ M) (j : Fin T) :
    (s₀ : ℝ) * (boxFejerSample T hq (Nat.mul_pos hs₀ (by omega))
      (by omega : s₀ * C ≤ M)).mean (fun p => |boxFejerReal q p j|) ≤ 5 / 4 := by
  have hF : 0 < s₀ * C := Nat.mul_pos hs₀ (by omega)
  let Q := boxFejerSample T hq hF (by omega : s₀ * C ≤ M)
  have hsplit : Q.mean (fun p => |boxFejerReal q p j|) ≤
      (boxSample q hq).mean (fun k => |boxReal M q k|) +
        (fejerSample hF (by omega : s₀ * C ≤ M)).mean (fun k => |fejerReal k|) := by
    calc Q.mean (fun p => |boxFejerReal q p j|)
        ≤ Q.mean (fun p => |boxReal M q (p.1 j)| + |fejerReal (p.2 j)|) :=
          Q.mean_mono fun p _ => abs_add_le _ _
      _ = _ := by
        rw [Q.mean_add, boxFejerSample_mean_box_abs, boxFejerSample_mean_fejer_abs]
  have hb := boxSample_scaled_mean_abs (M := M) hq heven hM
  have hu := fejerSample_scaled_mean_abs_le_one (M := M) hs₀ hC hlogC hdiv hFM
  have h := mul_le_mul_of_nonneg_left hsplit (Nat.cast_nonneg s₀ : (0 : ℝ) ≤ s₀)
  change (s₀ : ℝ) * Q.mean (fun p => |boxFejerReal q p j|) ≤ _
  nlinarith only [h, hb, hu]

namespace Sample

variable {ι : Type*} (S : LambertDigits.Averages.Sample ι)

/-- The dither sample preserves the entropy of every original observable.
-/
theorem H_dither_fst {α : Type*} [DecidableEq α] {F : ℕ} (hq : 0 < q)
    (hF : 0 < F) (hFM : F ≤ M) (X : ι → α) :
    (S.dither T hq hF hFM).H (fun p => X p.1) = S.H X :=
  S.H_prod_fst (boxFejerSample T hq hF hFM) X

/-- The actual perturbation `V+U-E` satisfies the first-moment hypothesis of
Lemma, on the same sample used in the Fourier proof of Proposition.
-/
theorem dither_scaled_mean_perturb_le_two
    (hq : 0 < q) (heven : Even q) (hs₀ : 0 < s₀) (hM : q * s₀ = M)
    (hC : 4 ≤ C) (hlogC : 2 * Real.log s₀ + 4 ≤ C) (hdiv : s₀ * C ∣ M)
    (hFM : 2 * (s₀ * C) ≤ M) (E : ι → Fin T → ℝ)
    (hE : ∀ j, (s₀ : ℝ) * S.mean (fun i => |E i j|) ≤ 1 / 10) (j : Fin T) :
    (s₀ : ℝ) * (S.dither T hq (Nat.mul_pos hs₀ (by omega))
      (by omega : s₀ * C ≤ M)).mean
      (fun p => |boxFejerReal q p.2 j - E p.1 j|) ≤ 2 := by
  have hF : 0 < s₀ * C := Nat.mul_pos hs₀ (by omega)
  let Q := boxFejerSample T hq hF (by omega : s₀ * C ≤ M)
  have hsplit : (S.prod Q).mean (fun p => |boxFejerReal q p.2 j - E p.1 j|) ≤
      Q.mean (fun p => |boxFejerReal q p j|) + S.mean (fun i => |E i j|) := by
    calc (S.prod Q).mean (fun p => |boxFejerReal q p.2 j - E p.1 j|)
        ≤ (S.prod Q).mean (fun p => |boxFejerReal q p.2 j| + |E p.1 j|) :=
          (S.prod Q).mean_mono fun p _ => abs_sub _ _
      _ = _ := by
        rw [mean_add]
        exact congrArg₂ (· + ·) (S.mean_prod_snd Q (fun p => |boxFejerReal q p j|))
          (S.mean_prod_fst Q (fun i => |E i j|))
  have hn := boxFejerSample_scaled_mean_abs_le_five_fourths hq heven hs₀ hM
    hC hlogC hdiv hFM j
  have h := mul_le_mul_of_nonneg_left hsplit (Nat.cast_nonneg s₀ : (0 : ℝ) ≤ s₀)
  change (s₀ : ℝ) * (S.prod Q).mean _ ≤ _
  nlinarith only [h, hn, hE j]

/-- The reconstruction convention `E-V-U` has the same perturbation budget
as `V+U-E`.
-/
theorem dither_scaled_mean_error_sub_noise_le_two
    (hq : 0 < q) (heven : Even q) (hs₀ : 0 < s₀) (hM : q * s₀ = M)
    (hC : 4 ≤ C) (hlogC : 2 * Real.log s₀ + 4 ≤ C) (hdiv : s₀ * C ∣ M)
    (hFM : 2 * (s₀ * C) ≤ M) (E : ι → Fin T → ℝ)
    (hE : ∀ j, (s₀ : ℝ) * S.mean (fun i => |E i j|) ≤ 1 / 10) (j : Fin T) :
    (s₀ : ℝ) * (S.dither T hq (Nat.mul_pos hs₀ (by omega))
      (by omega : s₀ * C ≤ M)).mean
      (fun p => |E p.1 j - boxFejerReal q p.2 j|) ≤ 2 := by
  simpa only [abs_sub_comm] using
    S.dither_scaled_mean_perturb_le_two hq heven hs₀ hM hC hlogC hdiv hFM E hE j

end Sample

end LambertDigits.Averages
