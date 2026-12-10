import LambertDigits.Foundations.Canonical.Facades.Foundations_Entropy.PreparationKernel

/-! # Positive lower natural density of every word

Scale-local maximal entropy gives a dyadic dilation in which a prescribed word
has at least half its uniform frequency. That interval lies in the ordinary
prefix and occupies a fixed positive proportion of it. This proves the exact
positive lower density conclusion in Theorem.
-/

open Finset Filter Topology

namespace LambertDigits.Averages

/-- Number of occurrences of a code among the first `X` orbit positions. The position convention agrees with `IsNormal`.
-/
noncomputable def wordCount (B r : ℕ) (α : ℝ) (X v : ℕ) : ℕ :=
  ((range X).filter fun m => wordCode B r ((B : ℝ) ^ m * α) = v).card

/-- Every finite word has positive lower natural density.
The eventual inequality `c X ≤ count` is equivalent to a positive lower bound
for the limiting lower relative frequency.
-/
def HasPositiveLowerWordDensity (B : ℕ) (α : ℝ) : Prop :=
  ∀ r v : ℕ, v < B ^ r → ∃ c : ℝ, 0 < c ∧
    ∀ᶠ X : ℕ in atTop, c * X ≤ wordCount B r α X v

/-- Each selected subscale is large enough once the prefix is at least `8D`.
-/
theorem one_le_prefix_subscale {D X : ℕ} (hX : 8 * D ≤ X) (d : Fin D) :
    1 ≤ ((X : ℝ) / 4) / (d.val + 1 : ℕ) := by
  have hd : ((d.val + 1 : ℕ) : ℝ) ≤ D := by exact_mod_cast (show d.val + 1 ≤ D by omega)
  have hx : 8 * (D : ℝ) ≤ X := by exact_mod_cast hX
  have hdpos : (0 : ℝ) < (d.val + 1 : ℕ) := by positivity
  rw [le_div_iff₀ hdpos, one_mul]
  linarith

/-- The selected dyadic subscale has at least `X/(8D)` positions.
-/
theorem prefix_subscale_card_ge {D X : ℕ} (hD : 1 ≤ D) (hX : 8 * D ≤ X) (d : Fin D) :
    (X : ℝ) / (8 * D) ≤ ((dyadicSet (((X : ℝ) / 4) / (d.val + 1 : ℕ))).card : ℝ) := by
  have hDr : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have hdpos : (0 : ℝ) < (d.val + 1 : ℕ) := by positivity
  have hd : ((d.val + 1 : ℕ) : ℝ) ≤ D := by exact_mod_cast (show d.val + 1 ≤ D by omega)
  have hlo : (X : ℝ) / (4 * D) ≤ ((X : ℝ) / 4) / (d.val + 1 : ℕ) := by
    simpa only [div_div] using div_le_div_of_nonneg_left (by positivity : 0 ≤ (X : ℝ) / 4)
      hdpos hd
  have hx : 1 ≤ (X : ℝ) / (8 * D) := by
    rw [le_div_iff₀ (by positivity), one_mul]
    exact_mod_cast hX
  have heq : (X : ℝ) / (4 * D) = 2 * ((X : ℝ) / (8 * D)) := by ring
  have hc := dyadicSet_card_ge (one_le_prefix_subscale hX d)
  linarith

/-- Every selected dyadic subscale lies strictly inside the ordinary prefix.
-/
theorem prefix_subscale_subset_range {D X : ℕ} (hD : 1 ≤ D) (hX : 8 * D ≤ X) (d : Fin D) :
    dyadicSet (((X : ℝ) / 4) / (d.val + 1 : ℕ)) ⊆ range X := by
  have hxpos : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hd1 : (1 : ℝ) ≤ (d.val + 1 : ℕ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le d.val)
  have hy : ((X : ℝ) / 4) / (d.val + 1 : ℕ) ≤ (X : ℝ) / 4 :=
    div_le_self (by positivity) hd1
  intro m hm
  have hmle := dyadicSet_le (le_trans zero_le_one (one_le_prefix_subscale hX d)) hm
  apply mem_range.mpr
  have hmx : (m : ℝ) < X := by linarith
  exact_mod_cast hmx

/-- A frequent word on one chosen dyadic subscale contributes a fixed fraction
to the ordinary prefix count.
-/
theorem wordCount_ge_of_prefix_subscale {B r D X v : ℕ} (α : ℝ)
    (hD : 1 ≤ D) (hX : 8 * D ≤ X) (d : Fin D) {c : ℝ} (hc : 0 ≤ c)
    (hfreq : c ≤ dyadicFreq B r α (((X : ℝ) / 4) / (d.val + 1 : ℕ)) v) :
    c * ((X : ℝ) / (8 * D)) ≤ wordCount B r α X v := by
  let N := ((X : ℝ) / 4) / (d.val + 1 : ℕ)
  have hN : 1 ≤ N := one_le_prefix_subscale hX d
  have hcard : (0 : ℝ) < (dyadicSet N).card := by
    exact_mod_cast (dyadicSet_nonempty hN).card_pos
  have hfreq' : c * ((dyadicSet N).card : ℝ) ≤
      (((dyadicSet N).filter fun m => wordCode B r ((B : ℝ) ^ m * α) = v).card : ℝ) :=
    (le_div_iff₀ hcard).mp hfreq
  have hsub : ((dyadicSet N).filter fun m => wordCode B r ((B : ℝ) ^ m * α) = v) ⊆
      (range X).filter (fun m => wordCode B r ((B : ℝ) ^ m * α) = v) :=
    filter_subset_filter _ (prefix_subscale_subset_range hD hX d)
  calc c * ((X : ℝ) / (8 * D)) ≤ c * ((dyadicSet N).card : ℝ) :=
        mul_le_mul_of_nonneg_left (prefix_subscale_card_ge hD hX d) hc
    _ ≤ _ := hfreq'.trans (Nat.cast_le.mpr (card_le_card hsub))

/-- Positive-length words have a positive eventual lower prefix count under
scale-local maximal entropy.
-/
theorem HasScaleLocalMaxEntropy.exists_pos_mul_le_wordCount {B : ℕ} (hB : 2 ≤ B)
    {α : ℝ} (h : HasScaleLocalMaxEntropy B α) (r : ℕ) (hr : 1 ≤ r)
    {v : ℕ} (hv : v < B ^ r) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop, c * X ≤ wordCount B r α X v := by
  obtain ⟨D, hD, hev⟩ := h.exists_eventually_dyadicFreq_ge_half hB r hr hv
  have hDr : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have hBr : (0 : ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  refine ⟨1 / (16 * D * (B : ℝ) ^ r), by positivity, ?_⟩
  have ht : Tendsto (fun X : ℕ => (X : ℝ) / 4) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num : (0 : ℝ) < 4)
  filter_upwards [ht.eventually hev, eventually_ge_atTop (8 * D)] with X hgood hX
  obtain ⟨d, _, hd⟩ := hgood
  have hc := wordCount_ge_of_prefix_subscale α hD hX d (by positivity) hd
  calc 1 / (16 * D * (B : ℝ) ^ r) * X =
      (1 / (2 * (B : ℝ) ^ r)) * ((X : ℝ) / (8 * D)) := by ring
    _ ≤ _ := hc

/-- **Positive word density conclusion of Theorem.** Every finite word,
including the empty word, has positive lower natural density.
-/
theorem HasScaleLocalMaxEntropy.positiveLowerWordDensity {B : ℕ} (hB : 2 ≤ B)
    {α : ℝ} (h : HasScaleLocalMaxEntropy B α) : HasPositiveLowerWordDensity B α := by
  intro r v hv
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have hv0 : v = 0 := by simpa only [pow_zero, Nat.lt_one_iff] using hv
    subst v
    refine ⟨1, zero_lt_one, Filter.Eventually.of_forall fun X => ?_⟩
    simp [wordCount, wordCode_zero]
  · exact h.exists_pos_mul_le_wordCount hB r hr hv

end LambertDigits.Averages
