import LambertDigits.Thin.DisksCounting
import LambertDigits.Thin.DisksRemainder

/-!
# A joint good choice in the finite sample

The exceptions 5/64, 1/32, and 1/8 are counted on the same sample.
The free parameter T was chosen only after H and M.
-/

noncomputable section
open Filter Finset
open scoped BigOperators Topology Classical

namespace LambertDigits.Thin
open LambertDigits.Applications.Classical LambertDigits.Averages

/-- The Markov exceptional event for the absolute geometric remainder series. -/
def sliceTailBad (B q : ℕ) (c : ℕ → ℤ) (p N M i₀ I T : ℕ) : Finset ℤ :=
  (nonMultipleSample p T).filter fun t =>
    1 / (B : ℝ) ^ i₀ / (2 * q) ≤ sliceTailError B c N M I t

/-- Markov is used solely as a finite counting statement. -/
theorem sliceTailBad_proportion_le_one_div_eight {B q : ℕ}
    (hB : 2 ≤ B) (hq : 1 ≤ q) (c : ℕ → ℤ) (p N M i₀ I T : ℕ)
    (hmean : (∑ t ∈ nonMultipleSample p T, sliceTailError B c N M I t) /
      (nonMultipleSample p T).card ≤ 1 / (B : ℝ) ^ i₀ / (16 * q)) :
    ((sliceTailBad B q c p N M i₀ I T).card : ℝ) /
      (nonMultipleSample p T).card ≤ 1 / 8 := by
  have hb : (0 : ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hu : (0 : ℝ) < 1 / (B : ℝ) ^ i₀ / (2 * q) := by positivity
  have hmarkov := finite_markov_proportion (nonMultipleSample p T)
    (sliceTailError B c N M I) (fun t _ => sliceTailError_nonneg B c N M I t) hu
  calc
    _ ≤ ((∑ t ∈ nonMultipleSample p T, sliceTailError B c N M I t) /
      (nonMultipleSample p T).card) / (1 / (B : ℝ) ^ i₀ / (2 * q)) := hmarkov
    _ ≤ (1 / (B : ℝ) ^ i₀ / (16 * q)) / (1 / (B : ℝ) ^ i₀ / (2 * q)) :=
      div_le_div_of_nonneg_right hmean hu.le
    _ = 1 / 8 := by field_simp; ring

/-- Three events counted in the same finite set can be avoided jointly
once the sum of their proportion bounds is less than one. -/
theorem exists_avoid_three_finite_events {α : Type*} [DecidableEq α]
    (s A D E : Finset α) (hs : s.Nonempty) {a d e : ℝ}
    (hA : (A.card : ℝ) / s.card ≤ a) (hD : (D.card : ℝ) / s.card ≤ d)
    (hE : (E.card : ℝ) / s.card ≤ e) (hsum : a + d + e < 1) :
    ∃ t ∈ s, t ∉ A ∧ t ∉ D ∧ t ∉ E := by
  have hsR : (0 : ℝ) < s.card := by exact_mod_cast card_pos.mpr hs
  have ha := (div_le_iff₀ hsR).mp hA
  have hd := (div_le_iff₀ hsR).mp hD
  have he := (div_le_iff₀ hsR).mp hE
  have hcard : ((A ∪ D ∪ E).card : ℝ) < s.card := by
    have hh : ((A ∪ D ∪ E).card : ℝ) ≤ (A.card : ℝ) + D.card + E.card := by
      exact_mod_cast ((card_union_le (A ∪ D) E).trans
        (Nat.add_le_add_right (card_union_le A D) E.card))
    nlinarith [mul_lt_mul_of_pos_right hsum hsR]
  have hcardN : (A ∪ D ∪ E).card < s.card := by exact_mod_cast hcard
  obtain ⟨t, hts, ht⟩ := exists_mem_notMem_of_card_lt_card hcardN
  refine ⟨t, hts, ?_, ?_, ?_⟩
  · intro h
    exact ht (mem_union_left _ (mem_union_left _ h))
  · intro h
    exact ht (mem_union_left _ (mem_union_right _ h))
  · intro h
    exact ht (mem_union_right _ h)

/-- The three literal error bounds give a joint good shift. -/
theorem exists_good_slice_translation {B q : ℕ} (hB : 2 ≤ B) (hq : 1 ≤ q)
    {c : ℕ → ℤ} (hc : IsThin c) {p v N i₀ I T H : ℕ} {Y : ℝ}
    (hp : p.Prime) (hv : 1 ≤ v) (hi₀ : 1 ≤ i₀) (hi₀I : i₀ ≤ I)
    (hY : 1 ≤ Y) (hlarge : 32 * I ≤ p ^ v) (hT : 128 * I ≤ T)
    (hm : p ^ v ∣ N + i₀)
    (hN : ∀ i ∈ Icc (1 : ℕ) I, ((N + i : ℕ) : ℝ) ≤ 3 * Y)
    (hend : ∀ i ∈ Icc (1 : ℕ) I,
      N + i + T * sliceModulus p v H ≤ 3 * T * sliceModulus p v H)
    (hprefix : coefficientPrefix c (3 * T * sliceModulus p v H) ≤ (T : ℝ) / (128 * I))
    (htail : thinTailMass c H ≤ 1 / (384 * Y * I))
    (hmean : (∑ t ∈ nonMultipleSample p T,
        sliceTailError B c N (sliceModulus p v H) I t) /
      (nonMultipleSample p T).card ≤ 1 / (B : ℝ) ^ i₀ / (16 * q)) :
    ∃ t ∈ nonMultipleSample p T,
      t ∉ slicePBad p v N i₀ I (sliceModulus p v H) T ∧
      t ∉ sliceLargeBad c p N I (sliceModulus p v H) T H ∧
      t ∉ sliceTailBad B q c p N (sliceModulus p v H) i₀ I T := by
  have hI : 1 ≤ I := by omega
  have hT0 : 0 < T := by nlinarith
  apply exists_avoid_three_finite_events _ _ _ _ (nonMultipleSample_nonempty hp.two_le hT0)
    (slicePBad_proportion_le_five_div_64 hp hv hi₀ hi₀I hlarge hT H hm)
    (sliceLargeBad_proportion_le_one_div_32 hc hp.two_le hI hT0 hY hN hend hprefix htail)
    (sliceTailBad_proportion_le_one_div_eight hB hq c p N _ i₀ I T hmean)
  norm_num

end LambertDigits.Thin
