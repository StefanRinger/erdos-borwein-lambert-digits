import LambertDigits.Thin.DisksPatterns
import LambertDigits.Thin.DisksMean

/-! # Finite exception counts for Lemma

Both events are filters of the finite integer sample. The support event
also uses an explicit finite upper endpoint.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Thin
open LambertDigits.Applications.Classical LambertDigits.Averages

/-- The p-event at some position outside the center of the window. -/
def slicePBad (p v N i₀ I M T : ℕ) : Finset ℤ :=
  (nonMultipleSample p T).filter fun t =>
    ∃ i ∈ Icc (1 : ℤ) (I : ℤ), i ≠ (i₀ : ℤ) ∧
      ((p ^ v : ℕ) : ℤ) ∣ (N : ℤ) + i + t * M

/-- A new nonzero divisor coefficient above H at any window position;
every possible divisor lies in the finite interval. -/
def sliceLargeBad (c : ℕ → ℤ) (p N I M T H : ℕ) : Finset ℤ :=
  (nonMultipleSample p T).filter fun t =>
    ∃ i ∈ Icc (1 : ℕ) I,
      ∃ a ∈ (Ioc H (N + i + T * M)).filter (fun a => c a ≠ 0),
        (a : ℤ) ∣ ((N + i : ℕ) : ℤ) + t * M

/-- The union bound and (9.7) for the large-support event. -/
theorem sliceLargeBad_proportion_le {c : ℕ → ℤ} (hc : IsThin c)
    {p T : ℕ} (hp : 2 ≤ p) (hT : 0 < T) (N I M H : ℕ) :
    ((sliceLargeBad c p N I M T H).card : ℝ) / (nonMultipleSample p T).card ≤
      ∑ i ∈ Icc (1 : ℕ) I,
        (2 * ((N + i : ℕ) : ℝ) * thinTailMass c H +
          (2 / (T : ℝ)) * coefficientPrefix c (N + i + T * M)) := by
  let s := nonMultipleSample p T
  let A : ℕ → Finset ℕ := fun i => (Ioc H (N + i + T * M)).filter (fun a => c a ≠ 0)
  let P : ℕ → ℤ → Prop := fun i t => ∃ a ∈ A i,
    (a : ℤ) ∣ ((N + i : ℕ) : ℤ) + t * M
  have hfirst := finite_union_count s (Icc (1 : ℕ) I) P
  have hfirstR : ((sliceLargeBad c p N I M T H).card : ℝ) ≤
      ∑ i ∈ Icc (1 : ℕ) I, ((s.filter (P i)).card : ℝ) := by
    have hh : (sliceLargeBad c p N I M T H).card ≤
        ∑ i ∈ Icc (1 : ℕ) I, (s.filter (P i)).card := by
      simpa only [sliceLargeBad, s, P, A] using hfirst
    exact_mod_cast hh
  calc
    _ ≤ (∑ i ∈ Icc (1 : ℕ) I, ((s.filter (P i)).card : ℝ)) / s.card :=
      div_le_div_of_nonneg_right hfirstR (Nat.cast_nonneg _)
    _ = ∑ i ∈ Icc (1 : ℕ) I, ((s.filter (P i)).card : ℝ) / s.card := sum_div _ _ _
    _ ≤ _ := by
      apply sum_le_sum
      intro i hi
      have hi1 := (mem_Icc.mp hi).1
      have hsecond := finite_union_count s (A i)
        (fun a t => (a : ℤ) ∣ ((N + i : ℕ) : ℤ) + t * M)
      have hsecondR : ((s.filter (P i)).card : ℝ) ≤
          ∑ a ∈ A i, ((s.filter fun t => (a : ℤ) ∣ ((N + i : ℕ) : ℤ) + t * M).card : ℝ) := by
        have hh : (s.filter (P i)).card ≤
            ∑ a ∈ A i, (s.filter fun t => (a : ℤ) ∣ ((N + i : ℕ) : ℤ) + t * M).card := by
          convert hsecond using 1
          · congr 1
            ext t
            simp only [mem_filter, P]
          · apply sum_congr rfl
            intro a ha
            congr 1
            ext t
            simp only [mem_filter]
        exact_mod_cast hh
      calc
        _ ≤ (∑ a ∈ A i, ((s.filter fun t => (a : ℤ) ∣ ((N + i : ℕ) : ℤ) + t * M).card : ℝ)) / s.card :=
          div_le_div_of_nonneg_right hsecondR (Nat.cast_nonneg _)
        _ = ∑ a ∈ A i, ((s.filter fun t => (a : ℤ) ∣ ((N + i : ℕ) : ℤ) + t * M).card : ℝ) / s.card := sum_div _ _ _
        _ ≤ _ := thin_progression_tail_hits_finset_le hc (by omega) hT hp M H

/-- The literal bound 1/32 for the large-support event. -/
theorem sliceLargeBad_proportion_le_one_div_32 {c : ℕ → ℤ} (hc : IsThin c)
    {p N I M T H : ℕ} {Y : ℝ} (hp : 2 ≤ p) (hI : 1 ≤ I) (hT : 0 < T)
    (hY : 1 ≤ Y)
    (hN : ∀ i ∈ Icc (1 : ℕ) I, ((N + i : ℕ) : ℝ) ≤ 3 * Y)
    (hend : ∀ i ∈ Icc (1 : ℕ) I, N + i + T * M ≤ 3 * T * M)
    (hprefix : coefficientPrefix c (3 * T * M) ≤ (T : ℝ) / (128 * I))
    (htail : thinTailMass c H ≤ 1 / (384 * Y * I)) :
    ((sliceLargeBad c p N I M T H).card : ℝ) / (nonMultipleSample p T).card ≤ 1 / 32 := by
  have hIR : (0 : ℝ) < I := by exact_mod_cast hI
  have hTR : (0 : ℝ) < T := by exact_mod_cast hT
  have hYR : 0 < Y := by linarith
  have heta := thinTailMass_nonneg c H
  have hone (i : ℕ) (hi : i ∈ Icc (1 : ℕ) I) :
      2 * ((N + i : ℕ) : ℝ) * thinTailMass c H +
        (2 / (T : ℝ)) * coefficientPrefix c (N + i + T * M) ≤
      6 * Y * thinTailMass c H + 1 / (64 * I) := by
    have hpre : coefficientPrefix c (N + i + T * M) ≤ (T : ℝ) / (128 * I) :=
      (coefficientPrefix_mono c (hend i hi)).trans hprefix
    have hR : (2 / (T : ℝ)) * coefficientPrefix c (N + i + T * M) ≤ 1 / (64 * I) := by
      calc
        _ ≤ (2 / (T : ℝ)) * ((T : ℝ) / (128 * I)) :=
          mul_le_mul_of_nonneg_left hpre (by positivity)
        _ = _ := by field_simp <;> ring
    have hn := mul_le_mul_of_nonneg_right (hN i hi) heta
    nlinarith
  calc
    _ ≤ ∑ i ∈ Icc (1 : ℕ) I,
        (2 * ((N + i : ℕ) : ℝ) * thinTailMass c H +
          (2 / (T : ℝ)) * coefficientPrefix c (N + i + T * M)) :=
      sliceLargeBad_proportion_le hc hp hT N I M H
    _ ≤ ∑ _i ∈ Icc (1 : ℕ) I, (6 * Y * thinTailMass c H + 1 / (64 * I)) :=
      sum_le_sum hone
    _ = (I : ℝ) * (6 * Y * thinTailMass c H + 1 / (64 * I)) := by
      simp [nsmul_eq_mul]
      ring
    _ ≤ (I : ℝ) * (6 * Y * (1 / (384 * Y * I)) + 1 / (64 * I)) := by
      gcongr
    _ = 1 / 32 := by field_simp <;> ring

/-- The p-event can occur only at nonzero offsets divisible by p^(v−1).
The gcd count gives its full proportion. -/
theorem slicePBad_proportion_le_of_gcd {p v N i₀ I T M : ℕ}
    (hp : p.Prime) (hv : 1 ≤ v) (hi₀ : 1 ≤ i₀) (hi₀I : i₀ ≤ I)
    (hT : 0 < T) (hm : p ^ v ∣ N + i₀)
    (hgcd : Nat.gcd (p ^ v) M = p ^ (v - 1)) :
    ((slicePBad p v N i₀ I M T).card : ℝ) /
      (nonMultipleSample p T).card ≤
        2 * (I : ℝ) / (p ^ v : ℕ) + 2 * (I : ℝ) / T := by
  let s := nonMultipleSample p T
  let w := p ^ (v - 1)
  let J := (Icc (1 : ℤ) (I : ℤ)).filter fun i => i ≠ (i₀ : ℤ) ∧ (w : ℤ) ∣ i - i₀
  have hwpos : 0 < w := pow_pos hp.pos _
  have hwR : (0 : ℝ) < w := by exact_mod_cast hwpos
  have hw1 : (1 : ℝ) ≤ w := by exact_mod_cast hwpos
  have hpv : 0 < p ^ v := pow_pos hp.pos _
  have hpvR : (0 : ℝ) < (p ^ v : ℕ) := by exact_mod_cast hpv
  have hTR : (0 : ℝ) < T := by exact_mod_cast hT
  have hwm : (w : ℤ) ∣ (N : ℤ) + i₀ := by
    have hd : w ∣ N + i₀ := (pow_dvd_pow p (Nat.sub_le v 1)).trans hm
    exact_mod_cast hd
  have hsub : slicePBad p v N i₀ I M T ⊆
      s.filter (fun t => ∃ i ∈ J, ((p ^ v : ℕ) : ℤ) ∣ (N : ℤ) + i + t * M) := by
    intro t ht
    obtain ⟨hts, i, hiI, hii₀, hdiv⟩ := mem_filter.mp ht
    have hgn : (w : ℤ) ∣ (N : ℤ) + i := by
      simpa only [hgcd] using (gcd_dvd_of_dvd_progression hdiv)
    have hgap : (w : ℤ) ∣ i - i₀ := by
      convert Int.dvd_sub hgn hwm using 1 <;> ring
    exact mem_filter.mpr ⟨hts, i, mem_filter.mpr ⟨hiI, hii₀, hgap⟩, hdiv⟩
  have hc : (slicePBad p v N i₀ I M T).card ≤
      ∑ i ∈ J, (s.filter fun t => ((p ^ v : ℕ) : ℤ) ∣ (N : ℤ) + i + t * M).card := by
    apply (card_le_card hsub).trans
    have hu := finite_union_count s J
      (fun i t => ((p ^ v : ℕ) : ℤ) ∣ (N : ℤ) + i + t * M)
    convert hu using 1 <;> congr
    funext i
    congr
  have hcR : ((slicePBad p v N i₀ I M T).card : ℝ) ≤
      ∑ i ∈ J, ((s.filter fun t => ((p ^ v : ℕ) : ℤ) ∣ (N : ℤ) + i + t * M).card : ℝ) := by
    exact_mod_cast hc
  have hJ : (J.card : ℝ) ≤ (I : ℝ) / w := offcenter_window_multiples_card_le hi₀ hi₀I w
  have hC : 0 ≤ 2 * (w : ℝ) / (p ^ v : ℕ) + 2 / (T : ℝ) := by positivity
  calc
    _ ≤ (∑ i ∈ J, ((s.filter fun t => ((p ^ v : ℕ) : ℤ) ∣ (N : ℤ) + i + t * M).card : ℝ)) / s.card :=
      div_le_div_of_nonneg_right hcR (Nat.cast_nonneg _)
    _ = ∑ i ∈ J, ((s.filter fun t => ((p ^ v : ℕ) : ℤ) ∣ (N : ℤ) + i + t * M).card : ℝ) / s.card := sum_div _ _ _
    _ ≤ ∑ _i ∈ J, (2 * (w : ℝ) / (p ^ v : ℕ) + 2 / (T : ℝ)) := by
      apply sum_le_sum
      intro i _
      simpa only [hgcd] using nonMultipleSample_gcdM_divisibility_proportion_le hpv hT hp.two_le M ((N : ℤ) + i)
    _ = (J.card : ℝ) * (2 * (w : ℝ) / (p ^ v : ℕ) + 2 / (T : ℝ)) := by simp [nsmul_eq_mul]; ring
    _ ≤ ((I : ℝ) / w) * (2 * (w : ℝ) / (p ^ v : ℕ) + 2 / (T : ℝ)) :=
      mul_le_mul_of_nonneg_right hJ hC
    _ = 2 * (I : ℝ) / (p ^ v : ℕ) + (2 * (I : ℝ) / T) / w := by field_simp <;> ring
    _ ≤ _ := by
      apply add_le_add (le_refl _)
      apply (div_le_iff₀ hwR).mpr
      have hnonneg : 0 ≤ 2 * (I : ℝ) / T := by positivity
      nlinarith only [mul_nonneg hnonneg (sub_nonneg.mpr hw1)]

/-- Specialization to the modulus actually chosen. -/
theorem slicePBad_proportion_le {p v N i₀ I T : ℕ}
    (hp : p.Prime) (hv : 1 ≤ v) (hi₀ : 1 ≤ i₀) (hi₀I : i₀ ≤ I)
    (hT : 0 < T) (H : ℕ) (hm : p ^ v ∣ N + i₀) :
    ((slicePBad p v N i₀ I (sliceModulus p v H) T).card : ℝ) /
      (nonMultipleSample p T).card ≤
        2 * (I : ℝ) / (p ^ v : ℕ) + 2 * (I : ℝ) / T :=
  slicePBad_proportion_le_of_gcd hp hv hi₀ hi₀I hT hm (sliceModulus_gcd hp hv H)

/-- The two numerical contributions to the p-event are exactly 1/16 and 1/64. -/
theorem slicePBad_proportion_le_five_div_64 {p v N i₀ I T : ℕ}
    (hp : p.Prime) (hv : 1 ≤ v) (hi₀ : 1 ≤ i₀) (hi₀I : i₀ ≤ I)
    (hlarge : 32 * I ≤ p ^ v) (hT : 128 * I ≤ T)
    (H : ℕ) (hm : p ^ v ∣ N + i₀) :
    ((slicePBad p v N i₀ I (sliceModulus p v H) T).card : ℝ) /
      (nonMultipleSample p T).card ≤ 5 / 64 := by
  have hI : 0 < I := by omega
  have hT0 : 0 < T := by nlinarith
  have hpvR : (0 : ℝ) < (p ^ v : ℕ) := by exact_mod_cast pow_pos hp.pos v
  have hTR : (0 : ℝ) < T := by exact_mod_cast hT0
  have hlargeR : 32 * (I : ℝ) ≤ (p ^ v : ℕ) := by exact_mod_cast hlarge
  have hTR' : 128 * (I : ℝ) ≤ T := by exact_mod_cast hT
  have h1 : 2 * (I : ℝ) / (p ^ v : ℕ) ≤ 1 / 16 := by
    apply (div_le_iff₀ hpvR).mpr
    linarith
  have h2 : 2 * (I : ℝ) / T ≤ 1 / 64 := by
    apply (div_le_iff₀ hTR).mpr
    linarith
  have h := slicePBad_proportion_le hp hv hi₀ hi₀I hT0 H hm
  linarith

end LambertDigits.Thin
