import LambertDigits.Binary.ProxyHeights
import LambertDigits.Arithmetic.Model.MinusOutsideSources

/-!
# Actual exterior sources for the fixed scaled height n-t*omega(n)

Far exterior sources are still controlled by the original high-omega tail.
The larger source interval has width ell+(t+1)*x0. Its difference from the
unscaled interval ell+x0 is a deterministic boundary of t*x0 sources. The
original source weights and target-cell normalization are retained.
-/

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology

namespace LambertDigits.Binary.ProxyOutsideSources
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray

def outsideHit (τ m L x : ℕ) : Prop :=
  ∃ q : ℕ, 1 ≤ q ∧ q ∉ Ioc m (m + L) ∧ proxyHeight 1 τ q = ((m + x : ℕ) : ℤ)

def physicalOutsideCellTest (τ m L x₀ ell : ℕ) : ℝ :=
  (∑ x ∈ Ioc x₀ ell, if outsideHit τ m L x then (1 : ℝ) else 0) / (ell - x₀ : ℕ)

theorem outside_right {τ q m L x : ℕ} (hx : 0 < x)
    (hnot : q ∉ Ioc m (m + L)) (hland : proxyHeight 1 τ q = ((m + x : ℕ) : ℤ)) :
    m + L < q := by
  have hheight : proxyHeight 1 τ q ≤ (q : ℤ) := by unfold proxyHeight; omega
  have hq : m + x ≤ q := by exact_mod_cast (hland ▸ hheight)
  by_contra hn
  exact hnot (mem_Ioc.mpr ⟨by omega, by omega⟩)

theorem outside_high_omega {τ q m L x₀ ell x : ℕ} (hx : x ∈ Ioc x₀ ell)
    (hL : ell + τ * x₀ ≤ L) (hnot : q ∉ Ioc m (m + L))
    (hland : proxyHeight 1 τ q = ((m + x : ℕ) : ℤ)) : x₀ < omega q := by
  have hr := outside_right (by have := (mem_Ioc.mp hx).1; omega) hnot hland
  have he : q = m + x + τ * omega q := by
    have hz : (q : ℤ) = (m + x + τ * omega q : ℕ) := by
      simp only [proxyHeight, Nat.div_one, Nat.cast_add, Nat.cast_mul] at hland ⊢
      change (q : ℤ) - (τ : ℤ) * (omega q : ℤ) = (m : ℤ) + (x : ℤ) at hland
      linarith
    exact_mod_cast hz
  by_contra hn
  have hb := Nat.mul_le_mul_left τ (show omega q ≤ x₀ by omega)
  have hxell := (mem_Ioc.mp hx).2
  omega

theorem outside_source {τ m L x₀ ell x U : ℕ} (hx : x ∈ Ioc x₀ ell)
    (hL : ell + τ * x₀ ≤ L) (hU : proxySourceThreshold τ ≤ U)
    (hm : 2 * (m + ell) ≤ U) (h : outsideHit τ m L x) :
    ∃ q ∈ outsideSources U x₀, proxyHeight 1 τ q = ((m + x : ℕ) : ℤ) := by
  obtain ⟨q, hq, hnot, hland⟩ := h
  have hs := source_bound_of_proxyHeight_le 1 τ ((m + x : ℕ) : ℤ) hland.le
  simp only [Int.toNat_natCast] at hs
  have hqU : q ≤ U := hs.trans (max_le hU (by have := (mem_Ioc.mp hx).2; omega))
  exact ⟨q, mem_filter.mpr ⟨mem_Icc.mpr ⟨hq, hqU⟩,
    outside_high_omega hx hL hnot hland⟩, hland⟩

theorem outside_indicator_le {τ m L x₀ ell x U : ℕ} (hx : x ∈ Ioc x₀ ell)
    (hL : ell + τ * x₀ ≤ L) (hU : proxySourceThreshold τ ≤ U)
    (hm : 2 * (m + ell) ≤ U) :
    (if outsideHit τ m L x then (1 : ℝ) else 0) ≤
      ∑ q ∈ outsideSources U x₀,
        if proxyHeight 1 τ q = ((m + x : ℕ) : ℤ) then (1 : ℝ) else 0 := by
  by_cases h : outsideHit τ m L x
  · rw [if_pos h]
    obtain ⟨q, hq, hland⟩ := outside_source hx hL hU hm h
    have hs := single_le_sum
      (f := fun q => if proxyHeight 1 τ q = ((m + x : ℕ) : ℤ) then (1 : ℝ) else 0)
      (fun q _ => by split_ifs <;> norm_num) hq
    simpa only [if_pos hland] using hs
  · rw [if_neg h]
    exact sum_nonneg fun _ _ => by split_ifs <;> norm_num

theorem integer_landing_le_atom (T : Finset ℕ) {d : ℕ} (hd : 0 < d)
    (height : ℤ) (x : ℕ) (weight : ℕ → ℝ) {α : ℝ} (hα : 0 ≤ α)
    (hw0 : ∀ n ∈ T, 0 ≤ weight n) (hw1 : ∀ n ∈ T, weight n ≤ α) :
    (∑ n ∈ T, weight n *
      if height = ((coverIndex d n + x : ℕ) : ℤ) then (1 : ℝ) else 0) ≤ (d : ℝ) * α := by
  apply le_trans ?_ (weighted_landing_le_atom T hd height.toNat x weight hα hw0 hw1)
  apply sum_le_sum
  intro n hn
  apply mul_le_mul_of_nonneg_left _ (hw0 n hn)
  by_cases he : height = ((coverIndex d n + x : ℕ) : ℤ)
  · have hn := congrArg Int.toNat he
    simp only [Int.toNat_natCast] at hn
    simp only [he, hn, if_true, Int.toNat_natCast, le_refl]
  · simp only [he, if_false]
    split_ifs <;> norm_num

theorem weighted_outside_hit_le (τ : ℕ) (T : Finset ℕ) {d L x₀ ell x U : ℕ}
    (hd : 0 < d) (hx : x ∈ Ioc x₀ ell) (hL : ell + τ * x₀ ≤ L)
    (hU : proxySourceThreshold τ ≤ U)
    (hm : ∀ n ∈ T, 2 * (coverIndex d n + ell) ≤ U) (weight : ℕ → ℝ) {α : ℝ}
    (hα : 0 ≤ α) (hw0 : ∀ n ∈ T, 0 ≤ weight n) (hw1 : ∀ n ∈ T, weight n ≤ α) :
    (∑ n ∈ T, weight n * if outsideHit τ (coverIndex d n) L x then (1 : ℝ) else 0) ≤
      (d : ℝ) * α * (outsideSources U x₀).card := by
  calc
    _ ≤ ∑ n ∈ T, weight n * ∑ q ∈ outsideSources U x₀,
        if proxyHeight 1 τ q = ((coverIndex d n + x : ℕ) : ℤ) then (1 : ℝ) else 0 :=
      sum_le_sum fun n hn => mul_le_mul_of_nonneg_left
        (outside_indicator_le hx hL hU (hm n hn)) (hw0 n hn)
    _ = ∑ q ∈ outsideSources U x₀, ∑ n ∈ T, weight n *
        if proxyHeight 1 τ q = ((coverIndex d n + x : ℕ) : ℤ) then (1 : ℝ) else 0 := by
      simp_rw [mul_sum]
      rw [sum_comm]
    _ ≤ ∑ _q ∈ outsideSources U x₀, (d : ℝ) * α :=
      sum_le_sum fun q _ => integer_landing_le_atom T hd (proxyHeight 1 τ q) x weight hα hw0 hw1
    _ = _ := by simp [mul_comm]

def nearCells (τ m L W : ℕ) : Finset ℕ :=
  (Ioc (m + L) (m + W)).image (fun q => (proxyHeight 1 τ q - m).toNat)

theorem nearCells_card_le (τ m L W : ℕ) : (nearCells τ m L W).card ≤ W - L := by
  exact (card_image_le).trans_eq (by simp only [Nat.card_Ioc, Nat.add_sub_add_left])

theorem outside_indicator_split (τ m L W x : ℕ) (hx : 0 < x) :
    (if outsideHit τ m L x then (1 : ℝ) else 0) ≤
      (if x ∈ nearCells τ m L W then (1 : ℝ) else 0) +
      (if outsideHit τ m W x then (1 : ℝ) else 0) := by
  by_cases h : outsideHit τ m L x
  · rw [if_pos h]
    by_cases hw : outsideHit τ m W x
    · simp only [hw, if_true]
      split_ifs <;> norm_num
    · rw [if_neg hw]
      obtain ⟨q, hq, hnot, hland⟩ := h
      have hr := outside_right hx hnot hland
      have hqW : q ∈ Ioc m (m + W) := by
        by_contra hno
        exact hw ⟨q, hq, hno, hland⟩
      have hc : x ∈ nearCells τ m L W := by
        apply mem_image.mpr
        refine ⟨q, mem_Ioc.mpr ⟨hr, (mem_Ioc.mp hqW).2⟩, ?_⟩
        rw [hland]
        simp only [Nat.cast_add, add_sub_cancel_left, Int.toNat_natCast]
      simp only [hc, if_true, add_zero, le_refl]
  · rw [if_neg h]
    split_ifs <;> norm_num

theorem outsideCellTest_boundary_le (τ m L W x₀ ell : ℕ) :
    physicalOutsideCellTest τ m L x₀ ell ≤
      ((W - L : ℕ) : ℝ) / (ell - x₀ : ℕ) + physicalOutsideCellTest τ m W x₀ ell := by
  have hsum : (∑ x ∈ Ioc x₀ ell, if outsideHit τ m L x then (1 : ℝ) else 0) ≤
      (W - L : ℕ) + ∑ x ∈ Ioc x₀ ell, if outsideHit τ m W x then (1 : ℝ) else 0 := by
    calc
      _ ≤ ∑ x ∈ Ioc x₀ ell,
          ((if x ∈ nearCells τ m L W then (1 : ℝ) else 0) +
            (if outsideHit τ m W x then (1 : ℝ) else 0)) :=
        sum_le_sum fun x hx => outside_indicator_split τ m L W x
          (by have := (mem_Ioc.mp hx).1; omega)
      _ = ((Ioc x₀ ell).filter (fun x => x ∈ nearCells τ m L W)).card +
          ∑ x ∈ Ioc x₀ ell, if outsideHit τ m W x then (1 : ℝ) else 0 := by
        rw [sum_add_distrib, sum_boole]
      _ ≤ _ := by
        apply add_le_add _ le_rfl
        exact_mod_cast (card_le_card (show (Ioc x₀ ell).filter (fun x => x ∈ nearCells τ m L W) ⊆
          nearCells τ m L W from fun x hx => (mem_filter.mp hx).2)).trans
            (nearCells_card_le τ m L W)
  have hh := div_le_div_of_nonneg_right hsum (Nat.cast_nonneg (ell - x₀) : (0 : ℝ) ≤ _)
  simpa only [add_div, physicalOutsideCellTest] using hh

def wideLength (τ : ℕ) (Y : ℝ) : ℕ := ell Y + (τ + 1) * x0 Y

theorem wideLength_sub_LPrime (τ : ℕ) (Y : ℝ) : wideLength τ Y - LPrime Y = τ * x0 Y := by
  unfold wideLength LPrime
  rw [Nat.add_mul, Nat.one_mul]
  omega

theorem weighted_outside_cellTest_le (τ : ℕ) (T : Finset ℕ) {d L x₀ ell U : ℕ}
    (hd : 0 < d) (hmargin : x₀ < ell) (hL : ell + τ * x₀ ≤ L)
    (hU : proxySourceThreshold τ ≤ U)
    (hm : ∀ n ∈ T, 2 * (coverIndex d n + ell) ≤ U) (weight : ℕ → ℝ) {α : ℝ}
    (hα : 0 ≤ α) (hw0 : ∀ n ∈ T, 0 ≤ weight n) (hw1 : ∀ n ∈ T, weight n ≤ α) :
    (∑ n ∈ T, weight n * physicalOutsideCellTest τ (coverIndex d n) L x₀ ell) ≤
      (d : ℝ) * α * (outsideSources U x₀).card := by
  have hk : (0 : ℝ) < (ell - x₀ : ℕ) := by exact_mod_cast Nat.sub_pos_of_lt hmargin
  have heq : (∑ n ∈ T, weight n * physicalOutsideCellTest τ (coverIndex d n) L x₀ ell) =
      (∑ x ∈ Ioc x₀ ell, ∑ n ∈ T,
        weight n * if outsideHit τ (coverIndex d n) L x then (1 : ℝ) else 0) /
          (ell - x₀ : ℕ) := by
    unfold physicalOutsideCellTest
    simp_rw [← mul_div_assoc, mul_sum, ← sum_div]
    rw [sum_comm]
  rw [heq]
  apply (div_le_iff₀ hk).mpr
  calc
    _ ≤ ∑ _x ∈ Ioc x₀ ell, (d : ℝ) * α * (outsideSources U x₀).card :=
      sum_le_sum fun x hx => weighted_outside_hit_le τ T hd hx hL hU hm weight hα hw0 hw1
    _ = _ := by simp [mul_comm]

theorem wide_word_mean_le (τ : ℕ) {Y η : ℝ} (hY : 3 ≤ Y) (hη : η ≤ 1 / 4)
    (hN : 4 * (Q Y : ℝ) ≤ N Y) (hmargin : x0 Y < ell Y)
    (hell : (ell Y : ℝ) ≤ Y) (hThreshold : (proxySourceThreshold τ : ℝ) ≤ Y)
    {d : ℕ} (hd : d ∈ words Y η) {z : ℝ} (hz1 : 1 < z) (hz2 : z < 2) :
    (∑ n ∈ probe Y, totalWeight Y n *
      physicalOutsideCellTest τ (coverIndex d n) (wideLength τ Y) (x0 Y) (ell Y)) ≤
      16 * z ^ (-(x0 Y : ℝ)) *
        Real.exp ((z - 1) * primeReciprocal (8 * Y) + momentError z) := by
  have hY0 : 0 < Y := by linarith
  have hN0 := N_pos hY0
  have hD0 : (0 : ℝ) < D Y := by exact_mod_cast D_pos Y
  have hz0 : 0 < z := by linarith
  have hw0 : ∀ n ∈ probe Y, 0 ≤ totalWeight Y n := by
    intro n _
    rw [total_weight_eq_point_mass]
    exact point_mass_nonneg _ _ _
  have hw1 : ∀ n ∈ probe Y, totalWeight Y n ≤ 2 / N Y := by
    intro n _
    rw [total_weight_eq_point_mass]
    exact point_mass_le_two_div (Q_pos Y) hN
  have hU : proxySourceThreshold τ ≤ ⌊8 * Y⌋₊ := by
    apply (Nat.le_floor_iff (by positivity : (0 : ℝ) ≤ 8 * Y)).mpr
    linarith
  have hwide : ell Y + τ * x0 Y ≤ wideLength τ Y := by
    unfold wideLength
    nlinarith
  have hfin := weighted_outside_cellTest_le τ (probe Y) (dilations_pos hd)
    hmargin hwide hU
    (fun n hn => MinusArray.outside_index_le_eight_y hY hη hell hd hn) (totalWeight Y)
    (by positivity : 0 ≤ 2 / N Y) hw0 hw1
  have htail := outside_sources_card_le ⌊8 * Y⌋₊ (x0 Y) hz1 hz2
  change ((outsideSources ⌊8 * Y⌋₊ (x0 Y)).card : ℝ) ≤
    z ^ (-(x0 Y : ℝ)) * (⌊8 * Y⌋₊ : ℝ) *
      Real.exp ((z - 1) * primeReciprocal (8 * Y) + momentError z) at htail
  have hdD : (d : ℝ) ≤ D Y := by exact_mod_cast dilations_le hd
  have hfactor : (d : ℝ) * (2 / N Y) ≤ 2 / Y := by
    calc
      (d : ℝ) * (2 / N Y) ≤ (D Y : ℝ) * (2 / N Y) :=
        mul_le_mul_of_nonneg_right hdD (by positivity)
      _ = 2 / Y := by unfold N; field_simp
  have hUfloor : (⌊8 * Y⌋₊ : ℝ) ≤ 8 * Y := Nat.floor_le (by positivity)
  have hUfactor : (2 / Y) * (⌊8 * Y⌋₊ : ℝ) ≤ 16 := by
    have h := mul_le_mul_of_nonneg_left hUfloor (by positivity : 0 ≤ 2 / Y)
    have heq : (2 / Y) * (8 * Y) = 16 := by field_simp; norm_num
    exact h.trans_eq heq
  calc
    _ ≤ (d : ℝ) * (2 / N Y) * (outsideSources ⌊8 * Y⌋₊ (x0 Y)).card := hfin
    _ ≤ (2 / Y) * (outsideSources ⌊8 * Y⌋₊ (x0 Y)).card :=
      mul_le_mul_of_nonneg_right hfactor (Nat.cast_nonneg _)
    _ ≤ (2 / Y) * (z ^ (-(x0 Y : ℝ)) * (⌊8 * Y⌋₊ : ℝ) *
        Real.exp ((z - 1) * primeReciprocal (8 * Y) + momentError z)) :=
      mul_le_mul_of_nonneg_left htail (by positivity)
    _ = ((2 / Y) * (⌊8 * Y⌋₊ : ℝ)) * (z ^ (-(x0 Y : ℝ)) *
        Real.exp ((z - 1) * primeReciprocal (8 * Y) + momentError z)) := by ring
    _ ≤ 16 * (z ^ (-(x0 Y : ℝ)) *
        Real.exp ((z - 1) * primeReciprocal (8 * Y) + momentError z)) :=
      mul_le_mul_of_nonneg_right hUfactor (by positivity)
    _ = _ := by ring

def boundaryRate (τ : ℕ) (Y : ℝ) : ℝ :=
  ((τ * x0 Y : ℕ) : ℝ) / (ell Y - x0 Y : ℕ)

theorem boundaryRate_nonneg (τ : ℕ) (Y : ℝ) : 0 ≤ boundaryRate τ Y := by
  unfold boundaryRate
  positivity

theorem boundaryRate_tendsto (τ : ℕ) : Tendsto (boundaryRate τ) atTop (𝓝 0) := by
  have hh := (x0_div_ell_tendsto.const_mul (τ : ℝ)).div
    ((tendsto_const_nhds (x := (1 : ℝ))).sub x0_div_ell_tendsto) (by norm_num)
  simp only [mul_zero, sub_zero, zero_div] at hh
  apply hh.congr'
  filter_upwards [eventually_x0_lt_ell] with Y hY
  have he : (ell Y : ℝ) ≠ 0 := by exact_mod_cast (show ell Y ≠ 0 by omega)
  have hd : (ell Y : ℝ) - x0 Y ≠ 0 := by
    have hx : (x0 Y : ℝ) < ell Y := by exact_mod_cast hY
    linarith
  unfold boundaryRate
  rw [Nat.cast_mul, Nat.cast_sub hY.le]
  dsimp only [Pi.div_apply]
  field_simp

theorem word_outside_mean_le (τ : ℕ) {Y η : ℝ} (hY : 3 ≤ Y) (hη : η ≤ 1 / 4)
    (hN : 4 * (Q Y : ℝ) ≤ N Y) (hmargin : x0 Y < ell Y)
    (hell : (ell Y : ℝ) ≤ Y) (hThreshold : (proxySourceThreshold τ : ℝ) ≤ Y)
    {d : ℕ} (hd : d ∈ words Y η) :
    (∑ n ∈ probe Y, totalWeight Y n *
      physicalOutsideCellTest τ (coverIndex d n) (LPrime Y) (x0 Y) (ell Y)) ≤
      boundaryRate τ Y + MinusArray.outsideError Y := by
  have hw0 (n : ℕ) (hn : n ∈ probe Y) : 0 ≤ totalWeight Y n := by
    rw [total_weight_eq_point_mass]
    exact point_mass_nonneg _ _ _
  have hsum := total_weight_sum Y (show 2 * (Q Y : ℝ) ≤ N Y by nlinarith [Nat.cast_nonneg (α := ℝ) (Q Y)])
  have hfar := wide_word_mean_le τ hY hη hN hmargin hell hThreshold hd
    (by norm_num : (1 : ℝ) < 3 / 2) (by norm_num : (3 / 2 : ℝ) < 2)
  norm_num only [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num] at hfar
  calc
    _ ≤ ∑ n ∈ probe Y, totalWeight Y n *
        (boundaryRate τ Y + physicalOutsideCellTest τ (coverIndex d n) (wideLength τ Y) (x0 Y) (ell Y)) := by
      apply sum_le_sum
      intro n hn
      apply mul_le_mul_of_nonneg_left _ (hw0 n hn)
      simpa only [wideLength_sub_LPrime, boundaryRate] using
        outsideCellTest_boundary_le τ (coverIndex d n) (LPrime Y) (wideLength τ Y) (x0 Y) (ell Y)
    _ = boundaryRate τ Y + ∑ n ∈ probe Y, totalWeight Y n *
        physicalOutsideCellTest τ (coverIndex d n) (wideLength τ Y) (x0 Y) (ell Y) := by
      simp only [mul_add, sum_add_distrib, ← sum_mul, hsum, one_mul]
    _ ≤ _ := add_le_add le_rfl hfar

def proxyOutsideMean (τ : ℕ) (Y η : ℝ) : ℝ :=
  (∑ d ∈ words Y η, ∑ n ∈ probe Y, totalWeight Y n *
    physicalOutsideCellTest τ (coverIndex d n) (LPrime Y) (x0 Y) (ell Y)) / M Y η

theorem outsideMean_nonneg (τ : ℕ) (Y η : ℝ) : 0 ≤ proxyOutsideMean τ Y η := by
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply sum_nonneg
  intro d hd
  apply sum_nonneg
  intro n hn
  apply mul_nonneg
  · rw [total_weight_eq_point_mass]
    exact point_mass_nonneg _ _ _
  · apply div_nonneg _ (Nat.cast_nonneg _)
    exact sum_nonneg fun _ _ => by split_ifs <;> norm_num

theorem outsideMean_le (τ : ℕ) {Y η : ℝ} (hY : 3 ≤ Y) (hη0 : 0 < η) (hη1 : η ≤ 1 / 4)
    (hN : 4 * (Q Y : ℝ) ≤ N Y) (hmargin : x0 Y < ell Y)
    (hell : (ell Y : ℝ) ≤ Y) (hThreshold : (proxySourceThreshold τ : ℝ) ≤ Y) :
    proxyOutsideMean τ Y η ≤ boundaryRate τ Y + MinusArray.outsideError Y := by
  have hM : (0 : ℝ) < M Y η := by exact_mod_cast M_pos Y hη0 (by linarith)
  unfold proxyOutsideMean
  apply (div_le_iff₀ hM).mpr
  calc
    _ ≤ ∑ _d ∈ words Y η, (boundaryRate τ Y + MinusArray.outsideError Y) :=
      sum_le_sum fun d hd => word_outside_mean_le τ hY hη1 hN hmargin hell hThreshold hd
    _ = _ := by simp [M, mul_comm] <;> ring

/-- The literal exterior-source cost, on the original finite source interval,
vanishes for every fixed scaling without a correlation hypothesis. -/
theorem outsideMean_tendsto (τ : ℕ) {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 4) :
    Tendsto (fun Y => proxyOutsideMean τ Y η) atTop (𝓝 0) := by
  have hh : Tendsto (fun Y => boundaryRate τ Y + MinusArray.outsideError Y) atTop (𝓝 0) := by
    simpa only [add_zero] using (boundaryRate_tendsto τ).add MinusArray.outside_error_tendsto
  apply squeeze_zero' (Eventually.of_forall fun Y => outsideMean_nonneg τ Y η) ?_ hh
  have hell : ∀ᶠ Y : ℝ in atTop, (ell Y : ℝ) ≤ Y := by
    filter_upwards [ell_div_Y_tendsto.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1)),
      eventually_gt_atTop (0 : ℝ)] with Y hratio hY
    exact (div_le_iff₀ hY).mp hratio |>.trans_eq (one_mul Y)
  filter_upwards [eventually_ge_atTop (3 : ℝ), eventually_four_Q_le_N,
    eventually_x0_lt_ell, hell, eventually_ge_atTop (proxySourceThreshold τ : ℝ)]
    with Y hY hN hmargin hellY hThreshold
  exact outsideMean_le τ hY hη0 hη1 hN hmargin hellY hThreshold

#print axioms outside_source
#print axioms weighted_outside_cellTest_le
#print axioms outsideCellTest_boundary_le
#print axioms outsideMean_tendsto

end LambertDigits.Binary.ProxyOutsideSources
