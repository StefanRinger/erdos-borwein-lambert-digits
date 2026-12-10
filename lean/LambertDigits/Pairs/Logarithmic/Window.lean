import LambertDigits.Pairs.Logarithmic.Definitions
import LambertDigits.Pairs.Logarithmic.Telescoping
import LambertDigits.Arithmetic.Model.CollisionTransfer
import LambertDigits.Arithmetic.Model.MinusCollisionTransfer

/-! # From source windows to cumulative pairs

Finite embeddings use the existing collision counts `Cplus`, `Cminus`,
`F`, `Fminus`. Only the union of disjoint source-pair sets gives the
cumulative increment. No asymptotic lower bound is supplied for the
window statistic at an individual scale.
-/

noncomputable section
open Finset Filter
open scoped BigOperators Topology Classical

namespace LambertDigits.Pairs.Logarithmic

private theorem interval_card_add_prefix_le (P : ℕ × ℕ → Prop)
    (a b : ℕ) (hab : a ≤ b) :
    (((Icc 1 a) ×ˢ (Icc 1 a)).filter P).card +
        (((Ioc a b) ×ˢ (Ioc a b)).filter P).card ≤
      (((Icc 1 b) ×ˢ (Icc 1 b)).filter P).card := by
  let low := (((Icc 1 a) ×ˢ (Icc 1 a)).filter P)
  let win := (((Ioc a b) ×ˢ (Ioc a b)).filter P)
  let high := (((Icc 1 b) ×ˢ (Icc 1 b)).filter P)
  have hdisj : Disjoint low win := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    simp only [low, mem_filter, mem_product, mem_Icc] at hp
    simp only [win, mem_filter, mem_product, mem_Ioc] at hq
    have hl := hp.1.1.2
    have hw := hq.1.1.1
    omega
  have hsub : low ∪ win ⊆ high := by
    intro p hp
    rcases mem_union.mp hp with hp | hp
    · simp only [low, mem_filter, mem_product, mem_Icc] at hp
      simp only [high, mem_filter, mem_product, mem_Icc]
      exact ⟨⟨⟨hp.1.1.1, hp.1.1.2.trans hab⟩,
        ⟨hp.1.2.1, hp.1.2.2.trans hab⟩⟩, hp.2⟩
    · simp only [win, mem_filter, mem_product, mem_Ioc] at hp
      simp only [high, mem_filter, mem_product, mem_Icc]
      have hp1 := hp.1.1.1
      have hp2 := hp.1.2.1
      exact ⟨⟨⟨by omega, hp.1.1.2⟩, ⟨by omega, hp.1.2.2⟩⟩, hp.2⟩
  change low.card + win.card ≤ high.card
  rw [← card_union_of_disjoint hdisj]
  exact card_le_card hsub

/-- Unordered cumulative source pairs for an arbitrary map. -/
def cumulativePairs (h : ℕ → ℕ) (x : ℝ) : ℕ :=
  (((Icc 1 ⌊x⌋₊) ×ˢ (Icc 1 ⌊x⌋₊)).filter
    fun p => p.1 < p.2 ∧ h p.1 = h p.2).card

/-- Unordered source pairs with both sources in `(u,2u]`. -/
def windowPairs (h : ℕ → ℕ) (u : ℝ) : ℕ :=
  (((Ioc ⌊u⌋₊ ⌊2 * u⌋₊) ×ˢ (Ioc ⌊u⌋₊ ⌊2 * u⌋₊)).filter
    fun p => p.1 < p.2 ∧ h p.1 = h p.2).card

@[simp] theorem cumulative_pairs_h_plus (x : ℝ) :
    cumulativePairs LambertDigits.Arithmetic.Model.hPlus x = N2 x := rfl

@[simp] theorem cumulative_pairs_h_minus (x : ℝ) :
    cumulativePairs LambertDigits.Arithmetic.Model.hMinus x = N2minus x := rfl

@[simp] theorem window_pairs_h_plus (u : ℝ) :
    windowPairs LambertDigits.Arithmetic.Model.hPlus u =
      LambertDigits.Arithmetic.Model.intervalCollisionCount ⌊u⌋₊ ⌊2 * u⌋₊ := rfl

@[simp] theorem window_pairs_h_minus (u : ℝ) :
    windowPairs LambertDigits.Arithmetic.Model.hMinus u =
      LambertDigits.Arithmetic.Model.intervalCollisionCountMinus ⌊u⌋₊ ⌊2 * u⌋₊ := rfl

theorem cumulative_pairs_mono (h : ℕ → ℕ) {x y : ℝ} (hxy : x ≤ y) :
    cumulativePairs h x ≤ cumulativePairs h y := by
  apply card_le_card
  intro p hp
  simp only [mem_filter, mem_product, mem_Icc] at hp ⊢
  have hf := Nat.floor_mono hxy
  exact ⟨⟨⟨hp.1.1.1, hp.1.1.2.trans hf⟩,
    ⟨hp.1.2.1, hp.1.2.2.trans hf⟩⟩, hp.2⟩

/-- Window pairs are disjoint from pairs in the lower prefix.
Cross pairs are merely omitted; there are no assumptions on `h`. -/
theorem cumulative_pairs_add_window_pairs_le (h : ℕ → ℕ)
    (u : ℝ) (hu : 0 ≤ u) :
    cumulativePairs h u + windowPairs h u ≤ cumulativePairs h (2 * u) := by
  have hfloor : ⌊u⌋₊ ≤ ⌊2 * u⌋₊ := Nat.floor_mono (by linarith)
  have hfilter (s : Finset (ℕ × ℕ)) :
      @Finset.filter _ (fun p => p.1 < p.2 ∧ h p.1 = h p.2)
          (fun _ => Classical.propDecidable _) s =
        s.filter (fun p => p.1 < p.2 ∧ h p.1 = h p.2) :=
    filter_congr_decidable _ _ _
  have hcount := interval_card_add_prefix_le
    (fun p => p.1 < p.2 ∧ h p.1 = h p.2) ⌊u⌋₊ ⌊2 * u⌋₊ hfloor
  simpa only [cumulativePairs, windowPairs, hfilter] using hcount

theorem N2_add_intervalCollisionCount_le (u : ℝ) (hu : 0 ≤ u) :
    N2 u + LambertDigits.Arithmetic.Model.intervalCollisionCount ⌊u⌋₊ ⌊2 * u⌋₊ ≤ N2 (2 * u) :=
  cumulative_pairs_add_window_pairs_le LambertDigits.Arithmetic.Model.hPlus u hu

theorem N2minus_add_intervalCollisionCount_le (u : ℝ) (hu : 0 ≤ u) :
    N2minus u + LambertDigits.Arithmetic.Model.intervalCollisionCountMinus ⌊u⌋₊ ⌊2 * u⌋₊ ≤
      N2minus (2 * u) :=
  cumulative_pairs_add_window_pairs_le LambertDigits.Arithmetic.Model.hMinus u hu

/-- The exact normalization, with a nonnegative cross-pair error omitted. -/
theorem cplus_normalization {u : ℝ} (hu : 0 < u) :
    u * LambertDigits.Arithmetic.Model.Cplus u ≤ (N2 (2 * u) : ℝ) - (N2 u : ℝ) := by
  have hcount : (N2 u : ℝ) +
      (LambertDigits.Arithmetic.Model.intervalCollisionCount ⌊u⌋₊ ⌊2 * u⌋₊ : ℝ) ≤
      (N2 (2 * u) : ℝ) := by
    exact_mod_cast N2_add_intervalCollisionCount_le u hu.le
  have heq : u * LambertDigits.Arithmetic.Model.Cplus u =
      (LambertDigits.Arithmetic.Model.intervalCollisionCount ⌊u⌋₊ ⌊2 * u⌋₊ : ℝ) := by
    unfold LambertDigits.Arithmetic.Model.Cplus
    field_simp [ne_of_gt hu]
  rw [heq]
  linarith

theorem cminus_normalization {u : ℝ} (hu : 0 < u) :
    u * LambertDigits.Arithmetic.Model.Cminus u ≤ (N2minus (2 * u) : ℝ) - (N2minus u : ℝ) := by
  have hcount : (N2minus u : ℝ) +
      (LambertDigits.Arithmetic.Model.intervalCollisionCountMinus ⌊u⌋₊ ⌊2 * u⌋₊ : ℝ) ≤
      (N2minus (2 * u) : ℝ) := by
    exact_mod_cast N2minus_add_intervalCollisionCount_le u hu.le
  have heq : u * LambertDigits.Arithmetic.Model.Cminus u =
      (LambertDigits.Arithmetic.Model.intervalCollisionCountMinus ⌊u⌋₊ ⌊2 * u⌋₊ : ℝ) := by
    unfold LambertDigits.Arithmetic.Model.Cminus
    field_simp [ne_of_gt hu]
  rw [heq]
  linarith

/-- The window-to-prefix adapter for arbitrary maps, in particular
`LambertDigits.Additive.Model.shift w`. The denominator change uses `Y ≤ u`.
-/
theorem window_pairs_le_cumulative_interval (h : ℕ → ℕ) {Y u X : ℝ}
    (hY : 0 < Y) (hYu : Y ≤ u) (huX : 2 * u ≤ X) :
    (windowPairs h u : ℝ) / u ≤
      ((cumulativePairs h X : ℝ) - (cumulativePairs h Y : ℝ)) / Y := by
  have hu : 0 < u := hY.trans_le hYu
  have hcount : (cumulativePairs h u : ℝ) + (windowPairs h u : ℝ) ≤
      (cumulativePairs h (2 * u) : ℝ) := by
    exact_mod_cast cumulative_pairs_add_window_pairs_le h u hu.le
  have hlo : (cumulativePairs h Y : ℝ) ≤ (cumulativePairs h u : ℝ) := by
    exact_mod_cast cumulative_pairs_mono h hYu
  have hhi : (cumulativePairs h (2 * u) : ℝ) ≤ (cumulativePairs h X : ℝ) := by
    exact_mod_cast cumulative_pairs_mono h huX
  have hnum : (windowPairs h u : ℝ) ≤
      (cumulativePairs h X : ℝ) - (cumulativePairs h Y : ℝ) := by linarith
  have hnonneg : 0 ≤ (cumulativePairs h X : ℝ) - (cumulativePairs h Y : ℝ) :=
    (Nat.cast_nonneg _).trans hnum
  exact (div_le_div_of_nonneg_right hnum hu.le).trans
    (div_le_div_of_nonneg_left hnonneg hY hYu)

theorem cplus_le_cumulative_interval {Y u X : ℝ}
    (hY : 0 < Y) (hYu : Y ≤ u) (huX : 2 * u ≤ X) :
    LambertDigits.Arithmetic.Model.Cplus u ≤ ((N2 X : ℝ) - (N2 Y : ℝ)) / Y :=
  window_pairs_le_cumulative_interval LambertDigits.Arithmetic.Model.hPlus hY hYu huX

theorem cminus_le_cumulative_interval {Y u X : ℝ}
    (hY : 0 < Y) (hYu : Y ≤ u) (huX : 2 * u ≤ X) :
    LambertDigits.Arithmetic.Model.Cminus u ≤ ((N2minus X : ℝ) - (N2minus Y : ℝ)) / Y :=
  window_pairs_le_cumulative_interval LambertDigits.Arithmetic.Model.hMinus hY hYu huX

/-- Endpoints of a word restricted in advance. This follows from the
existing dilation positivity, upper-bound and restriction results, including d=D. -/
theorem dilations_scales {Y η : ℝ} (hY : 0 < Y) (hη : η < 1)
    {d : ℕ} (hd : d ∈ LambertDigits.Arithmetic.Model.PaperArray.words Y η) :
    Y ≤ LambertDigits.Arithmetic.Model.PaperParameter.N Y / d ∧
      2 * (LambertDigits.Arithmetic.Model.PaperParameter.N Y / d) ≤ Y / ((1 - η) / 2) := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast LambertDigits.Arithmetic.Model.dilations_pos hd
  have hdD : (d : ℝ) ≤ LambertDigits.Arithmetic.Model.PaperParameter.D Y := by
    exact_mod_cast LambertDigits.Arithmetic.Model.dilations_le hd
  have hnear := LambertDigits.Arithmetic.Model.dilations_restricted hd
  have hden : 0 < 1 - η := sub_pos.mpr hη
  constructor
  · apply (le_div_iff₀ hdpos).mpr
    have hm := mul_le_mul_of_nonneg_right hdD hY.le
    change Y * d ≤ (LambertDigits.Arithmetic.Model.PaperParameter.D Y : ℝ) * Y
    nlinarith
  · have hupper : LambertDigits.Arithmetic.Model.PaperParameter.N Y / d < Y / (1 - η) := by
      apply (div_lt_div_iff₀ hdpos hden).mpr
      have hm := mul_lt_mul_of_pos_right hnear hY
      change ((LambertDigits.Arithmetic.Model.PaperParameter.D Y : ℝ) * Y) * (1 - η) < Y * d
      nlinarith
    have heq : Y / ((1 - η) / 2) = 2 * (Y / (1 - η)) := by
      field_simp [ne_of_gt hden]
    rw [heq]
    linarith

/-- The restricted dilation average for arbitrary source maps. -/
def dilationPairsMean (h : ℕ → ℕ) (Y η : ℝ) : ℝ :=
  (∑ d ∈ LambertDigits.Arithmetic.Model.PaperArray.words Y η,
      (windowPairs h (LambertDigits.Arithmetic.Model.PaperParameter.N Y / d) : ℝ) /
        (LambertDigits.Arithmetic.Model.PaperParameter.N Y / d)) / LambertDigits.Arithmetic.Model.PaperArray.M Y η

@[simp] theorem dilation_pairs_mean_h_plus (Y η : ℝ) :
    dilationPairsMean LambertDigits.Arithmetic.Model.hPlus Y η =
      LambertDigits.Arithmetic.Model.PaperArray.dilationCollisionMean Y η := rfl

@[simp] theorem dilation_pairs_mean_h_minus (Y η : ℝ) :
    dilationPairsMean LambertDigits.Arithmetic.Model.hMinus Y η =
      LambertDigits.Arithmetic.Model.MinusArray.dilationCollisionMean Y η := rfl

/-- Each restricted average lies below the same cumulative increment;
no boundedness of individual summands is needed. -/
theorem dilation_pairs_mean_le_increment (h : ℕ → ℕ) {Y η : ℝ}
    (hY : 0 < Y) (hη0 : 0 < η) (hη1 : η < 1) :
    dilationPairsMean h Y η ≤
      ((cumulativePairs h (Y / ((1 - η) / 2)) : ℝ) -
        (cumulativePairs h Y : ℝ)) / Y := by
  have hM : (0 : ℝ) < LambertDigits.Arithmetic.Model.PaperArray.M Y η := by
    exact_mod_cast LambertDigits.Arithmetic.Model.PaperArray.M_pos Y hη0 hη1.le
  unfold dilationPairsMean
  apply (div_le_iff₀ hM).mpr
  calc
    _ ≤ ∑ _d ∈ LambertDigits.Arithmetic.Model.PaperArray.words Y η,
        ((cumulativePairs h (Y / ((1 - η) / 2)) : ℝ) -
          (cumulativePairs h Y : ℝ)) / Y := by
      apply sum_le_sum
      intro d hd
      have hs := dilations_scales hY hη1 hd
      exact window_pairs_le_cumulative_interval h hY hs.1 hs.2
    _ = _ := by
      simp only [sum_const, nsmul_eq_mul, LambertDigits.Arithmetic.Model.PaperArray.M]
      ring

theorem dilationCollisionMean_le_increment {Y η : ℝ}
    (hY : 0 < Y) (hη0 : 0 < η) (hη1 : η < 1) :
    LambertDigits.Arithmetic.Model.PaperArray.dilationCollisionMean Y η ≤
      ((N2 (Y / ((1 - η) / 2)) : ℝ) - (N2 Y : ℝ)) / Y :=
  dilation_pairs_mean_le_increment LambertDigits.Arithmetic.Model.hPlus hY hη0 hη1

theorem dilationCollisionMeanMinus_le_increment {Y η : ℝ}
    (hY : 0 < Y) (hη0 : 0 < η) (hη1 : η < 1) :
    LambertDigits.Arithmetic.Model.MinusArray.dilationCollisionMean Y η ≤
      ((N2minus (Y / ((1 - η) / 2)) : ℝ) - (N2minus Y : ℝ)) / Y :=
  dilation_pairs_mean_le_increment LambertDigits.Arithmetic.Model.hMinus hY hη0 hη1

/-- The general cumulative conclusion from restricted averages.
There is no assumption on the form or growth of `h`. -/
theorem cumulative_pairs_lower_bound_from_dilation_means (h : ℕ → ℕ) (Γ : ℝ)
    (hmean : ∀ η : ℝ, 0 < η → η < 1 / 4 →
      ∀ δ : ℝ, 0 < δ → ∀ᶠ Y in atTop,
        Γ - δ ≤ dilationPairsMean h Y η) :
    ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, 1 ≤ x₀ ∧
      ∀ x : ℝ, x₀ ≤ x → (Γ - ε) * x ≤ (cumulativePairs h x : ℝ) := by
  apply Telescoping.cumulative_lower_bound (fun x => (cumulativePairs h x : ℝ)) Γ
    (Eventually.of_forall (fun x => Nat.cast_nonneg _))
  intro η hη0 hη4 δ hδ
  filter_upwards [hmean η hη0 hη4 δ hδ,
    eventually_gt_atTop (0 : ℝ)] with Y hmeanY hY
  exact (le_div_iff₀ hY).mp (hmeanY.trans
    (dilation_pairs_mean_le_increment h hY hη0 (by linarith)))

/-- The entire cumulative conclusion in the plus case. The arithmetic
input still to be established remains exactly the restricted average. -/
theorem n2_lower_bound_from_dilation_means (Γ : ℝ)
    (hmean : ∀ η : ℝ, 0 < η → η < 1 / 4 →
      ∀ δ : ℝ, 0 < δ → ∀ᶠ Y in atTop,
        Γ - δ ≤ LambertDigits.Arithmetic.Model.PaperArray.dilationCollisionMean Y η) :
    ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, 1 ≤ x₀ ∧
      ∀ x : ℝ, x₀ ≤ x → (Γ - ε) * x ≤ (N2 x : ℝ) :=
  cumulative_pairs_lower_bound_from_dilation_means LambertDigits.Arithmetic.Model.hPlus Γ hmean

theorem n2_minus_lower_bound_from_dilation_means (Γ : ℝ)
    (hmean : ∀ η : ℝ, 0 < η → η < 1 / 4 →
      ∀ δ : ℝ, 0 < δ → ∀ᶠ Y in atTop,
        Γ - δ ≤ LambertDigits.Arithmetic.Model.MinusArray.dilationCollisionMean Y η) :
    ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, 1 ≤ x₀ ∧
      ∀ x : ℝ, x₀ ≤ x → (Γ - ε) * x ≤ (N2minus x : ℝ) :=
  cumulative_pairs_lower_bound_from_dilation_means LambertDigits.Arithmetic.Model.hMinus Γ hmean

#print axioms cumulative_pairs_mono
#print axioms cumulative_pairs_add_window_pairs_le
#print axioms N2_add_intervalCollisionCount_le
#print axioms N2minus_add_intervalCollisionCount_le
#print axioms cplus_normalization
#print axioms cminus_normalization
#print axioms window_pairs_le_cumulative_interval
#print axioms cplus_le_cumulative_interval
#print axioms cminus_le_cumulative_interval
#print axioms dilations_scales
#print axioms dilation_pairs_mean_le_increment
#print axioms dilationCollisionMean_le_increment
#print axioms dilationCollisionMeanMinus_le_increment
#print axioms cumulative_pairs_lower_bound_from_dilation_means
#print axioms n2_lower_bound_from_dilation_means
#print axioms n2_minus_lower_bound_from_dilation_means

end LambertDigits.Pairs.Logarithmic
