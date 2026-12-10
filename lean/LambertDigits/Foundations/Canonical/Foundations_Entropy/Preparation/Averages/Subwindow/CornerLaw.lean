import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Subwindow.NaturalDyadic
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Subwindow.Indices

/-! # The averaged corner law is the ordinary dyadic law

Theorem: the residue-dependent corner root is exactly `ceil(n/d)+ℓt` on
its progression. Uniform residue mixing, ceiling blocks and fixed-shift bounds
then identify every averaged corner law with the requested dyadic orbit law,
up to an explicit error `O((L+D+W)/N)`.
-/

open Finset

namespace LambertDigits.Averages

/-- The true orbit code at an arbitrary real number's arithmetic corner. -/
noncomputable def cornerCode {D W ℓ : ℕ} (B : ℕ) (α : ℝ)
    (c : SubwindowCorner D W ℓ) (s n : ℤ) : ℕ :=
  wordCode B ℓ ((B : ℝ) ^ cornerRoot c s n * α)

/-- On its progression the corner's natural time is the exact ceiling time. -/
theorem cornerRoot_on_progression {N : ℝ} {L D W ℓ : ℕ} (hL : 0 < L)
    (hN : 0 ≤ N) (c : SubwindowCorner D W ℓ) (hdL : c.divisor ∣ L)
    (s n : ℤ) (hn : n ∈ progressionSet N L s) :
    cornerRoot c s n = (⌈(n : ℝ) / c.divisor⌉ + (ℓ * c.block : ℕ)).toNat := by
  have hnreal := (mem_progressionSet_iff hL s n).mp hn
  have hn0 : (0 : ℤ) ≤ n := by
    have : (0 : ℝ) ≤ n := hN.trans hnreal.1.le
    exact_mod_cast this
  have hdiv : (c.divisor : ℤ) ∣ n + residueLift c.divisor s := by
    obtain ⟨k, _, rfl⟩ := mem_image.mp hn
    exact dvd_affine_add_residueLift hdL s k
  have h := congrArg Int.toNat (cornerRoot_eq_ceil c s n hn0 hdiv)
  simpa only [Int.toNat_natCast, Nat.cast_mul] using h

/-- The mixture's residue-dependent corner observable has exactly the law of
the universal ceiling-and-shift observable.
-/
theorem progressionMixture_cornerCode_law {N : ℝ} {L D W ℓ : ℕ}
    (hL : 0 < L) (hN : 2 * (L : ℝ) ≤ N) (c : SubwindowCorner D W ℓ)
    (hdL : c.divisor ∣ L) (B : ℕ) (α : ℝ) (v : ℕ) :
    (progressionMixture N L hL hN).law (fun p => cornerCode B α c p.1.val p.2) v =
      (progressionMixture N L hL hN).law (fun p =>
        wordCode B ℓ ((B : ℝ) ^
          (⌈(p.2 : ℝ) / c.divisor⌉ + (ℓ * c.block : ℕ)).toNat * α)) v := by
  have hN0 : 0 ≤ N := (by positivity : (0 : ℝ) ≤ 2 * L).trans hN
  apply Sample.law_congr
  intro p hp
  have hn : p.2 ∈ progressionSet N L p.1.val := (mem_sigma.mp hp).2
  unfold cornerCode
  rw [cornerRoot_on_progression hL hN0 c hdL p.1.val p.2 hn]

/-- The offset `dℓt` lies below the sub-window width (the relevant section).
-/
theorem SubwindowCorner.mul_offset_le {D W ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (c : SubwindowCorner D W ℓ) : c.divisor * (ℓ * c.block) ≤ W := by
  have h := cornerBase_lt_window hℓ c (0 : ℤ)
  simp only [cornerBase, residueLift, neg_zero, Int.zero_emod, zero_add] at h
  exact_mod_cast h.le

/-- **Theorem, corner-law comparison.** Every averaged corner has the
ordinary dyadic law at scale `N/d`, with an error uniform in the corner and
in the word value. No regularity of the real orbit is assumed.
-/
theorem abs_cornerCode_law_sub_dyadicFreq_le {N : ℝ} {L D W ℓ : ℕ}
    (hL : 0 < L) (hN : 2 * (L : ℝ) ≤ N) (hN2 : 2 ≤ N) (hℓ : 1 ≤ ℓ)
    (c : SubwindowCorner D W ℓ) (hdL : c.divisor ∣ L) (hNd : 2 ≤ N / c.divisor)
    (B : ℕ) (α : ℝ) (v : ℕ) :
    |(progressionMixture N L hL hN).law (fun p => cornerCode B α c p.1.val p.2) v -
      dyadicFreq B ℓ α (N / c.divisor) v| ≤
        (2 * ((L : ℝ) + 1) + 8 * (D + W)) / N := by
  have hNpos : 0 < N := by linarith
  let X : ℤ → ℕ := fun m => wordCode B ℓ ((B : ℝ) ^ m.toNat * α)
  have hmix := abs_progressionMixture_law_sub_le_div hL hN hN2
    (fun n => X (⌈(n : ℝ) / c.divisor⌉ + (ℓ * c.block : ℕ))) v
  have hceil := abs_dyadic_law_ceil_shift_sub_le c.divisor_pos hN2 hNd
    (ℓ * c.block) X v
  rw [progressionMixture_cornerCode_law hL hN c hdL]
  rw [← progressionSample_one_wordCode_law ℓ α (N / c.divisor) hNd v]
  have hsize : (c.divisor : ℝ) * (1 + (ℓ * c.block : ℕ)) ≤ D + W := by
    have hnat : c.divisor * (1 + ℓ * c.block) ≤ D + W := by
      have hw := c.mul_offset_le hℓ
      have hd := c.divisor_le
      nlinarith
    exact_mod_cast hnat
  calc _ ≤ _ := by
          exact abs_sub_le _
            ((progressionSample N 1 0 (by decide) (by simpa using hN2)).law
              (fun n => X (⌈(n : ℝ) / c.divisor⌉ + (ℓ * c.block : ℕ))) v) _
    _ ≤ 2 * ((L : ℝ) + 1) / N + 8 * c.divisor * (1 + (ℓ * c.block : ℕ)) / N :=
      add_le_add hmix hceil
    _ ≤ 2 * ((L : ℝ) + 1) / N + 8 * (D + W) / N := by
      apply add_le_add le_rfl
      apply div_le_div_of_nonneg_right _ hNpos.le
      nlinarith
    _ = _ := by ring

end LambertDigits.Averages
