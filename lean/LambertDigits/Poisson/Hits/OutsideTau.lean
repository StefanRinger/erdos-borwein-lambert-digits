import LambertDigits.Poisson.Hits.OutsideMinus
import LambertDigits.Poisson.Hits.MarksDecomposition

/-!
# All external tau sources in the full dilation average

E=v₂(τ) is controlled by Ω. The existing moment (3.32) already applies
to Ω, so it gives the same vanishing external majorant.
The source bound 12Y and all original weights remain unchanged.
-/

noncomputable section
open Filter Finset
open scoped Topology BigOperators Classical
namespace LambertDigits.Poisson.Hits
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray

def tauOutsideSources (U x0 : ℕ) : Finset ℕ :=
  (Icc 1 U).filter (fun q => x0 < LambertDigits.Digits.Laws.vTau q)

def tauOutsideHits (m L x : ℕ) : Prop :=
  ∃ q : ℕ, 1 ≤ q ∧ q ∉ Ioc m (m + L) ∧ LambertDigits.Digits.Laws.hTau q = m + x

def tauOutsideCellTest (m L x0 ell : ℕ) : ℝ :=
  (∑ x ∈ Ioc x0 ell, if tauOutsideHits m L x then (1 : ℝ) else 0) /
    (ell - x0 : ℕ)

theorem tau_outside_right {q m L x : ℕ} (hx : 0 < x)
    (hnot : q ∉ Ioc m (m + L)) (hland : LambertDigits.Digits.Laws.hTau q = m + x) :
    m + L < q := by
  have hheight : LambertDigits.Digits.Laws.hTau q ≤ q := Nat.sub_le _ _
  rw [hland] at hheight
  by_contra hright
  apply hnot
  exact mem_Ioc.mpr ⟨by omega, by omega⟩

theorem tau_outside_exponent {q m L x0 ell x : ℕ} (hx : x ∈ Ioc x0 ell)
    (hL : ell + x0 ≤ L) (hnot : q ∉ Ioc m (m + L))
    (hland : LambertDigits.Digits.Laws.hTau q = m + x) : x0 < LambertDigits.Digits.Laws.vTau q := by
  have hx0 := (mem_Ioc.mp hx).1
  have hxell := (mem_Ioc.mp hx).2
  have hright := tau_outside_right (by omega : 0 < x) hnot hland
  unfold LambertDigits.Digits.Laws.hTau at hland
  omega

theorem tau_outside_hits_source {m L x0 ell x U : ℕ} (hx : x ∈ Ioc x0 ell)
    (hL : ell + x0 ≤ L) (hm : 2 * (m + ell) ≤ U)
    (h : tauOutsideHits m L x) :
    ∃ q ∈ tauOutsideSources U x0, LambertDigits.Digits.Laws.hTau q = m + x := by
  obtain ⟨q, hq, hnot, hland⟩ := h
  have hsource : q ≤ 2 * (m + x) := by
    simpa only [hland] using LambertDigits.Digits.Laws.source_le_two_hTau (by omega : q ≠ 0)
  have hqU : q ≤ U := hsource.trans ((Nat.mul_le_mul_left 2
    (Nat.add_le_add_left (mem_Ioc.mp hx).2 m)).trans hm)
  exact ⟨q, mem_filter.mpr ⟨mem_Icc.mpr ⟨hq, hqU⟩,
    tau_outside_exponent hx hL hnot hland⟩, hland⟩

theorem tau_outside_hits_indicator_le {m L x0 ell x U : ℕ} (hx : x ∈ Ioc x0 ell)
    (hL : ell + x0 ≤ L) (hm : 2 * (m + ell) ≤ U) :
    (if tauOutsideHits m L x then (1 : ℝ) else 0) ≤
      ∑ q ∈ tauOutsideSources U x0, if LambertDigits.Digits.Laws.hTau q = m + x then (1 : ℝ) else 0 := by
  by_cases h : tauOutsideHits m L x
  · rw [if_pos h]
    obtain ⟨q, hq, hland⟩ := tau_outside_hits_source hx hL hm h
    have hs := single_le_sum
      (f := fun q => if LambertDigits.Digits.Laws.hTau q = m + x then (1 : ℝ) else 0)
      (fun q _ => by split_ifs <;> norm_num) hq
    simpa only [if_pos hland] using hs
  · rw [if_neg h]
    exact sum_nonneg fun _ _ => by split_ifs <;> norm_num

/-- One target cell: the atom bound times the number of possible sources with large ω. -/
theorem weighted_tau_outside_hits_le (T : Finset ℕ) {d L x0 ell x U : ℕ}
    (hd : 0 < d) (hx : x ∈ Ioc x0 ell) (hL : ell + x0 ≤ L)
    (hm : ∀ n ∈ T, 2 * (coverIndex d n + ell) ≤ U) (weight : ℕ → ℝ) {α : ℝ}
    (hα : 0 ≤ α) (hw0 : ∀ n ∈ T, 0 ≤ weight n)
    (hw1 : ∀ n ∈ T, weight n ≤ α) :
    (∑ n ∈ T, weight n * if tauOutsideHits (coverIndex d n) L x then (1 : ℝ) else 0) ≤
      (d : ℝ) * α * (tauOutsideSources U x0).card := by
  calc
    _ ≤ ∑ n ∈ T, weight n *
        ∑ q ∈ tauOutsideSources U x0, if LambertDigits.Digits.Laws.hTau q = coverIndex d n + x then (1 : ℝ) else 0 :=
      sum_le_sum fun n hn => mul_le_mul_of_nonneg_left
        (tau_outside_hits_indicator_le hx hL (hm n hn)) (hw0 n hn)
    _ = ∑ q ∈ tauOutsideSources U x0, ∑ n ∈ T,
        weight n * if LambertDigits.Digits.Laws.hTau q = coverIndex d n + x then (1 : ℝ) else 0 := by
      simp_rw [mul_sum]
      rw [sum_comm]
    _ ≤ ∑ _q ∈ tauOutsideSources U x0, (d : ℝ) * α :=
      sum_le_sum fun q _ => weighted_landing_le_atom T hd (LambertDigits.Digits.Laws.hTau q) x weight hα hw0 hw1
    _ = (d : ℝ) * α * (tauOutsideSources U x0).card := by simp [mul_comm]

/-- The exact cell normalization cancels the factor ell−x₀ again. -/
theorem weighted_tau_outside_cell_test_le (T : Finset ℕ) {d L x0 ell U : ℕ}
    (hd : 0 < d) (hmargin : x0 < ell) (hL : ell + x0 ≤ L)
    (hm : ∀ n ∈ T, 2 * (coverIndex d n + ell) ≤ U) (weight : ℕ → ℝ) {α : ℝ}
    (hα : 0 ≤ α) (hw0 : ∀ n ∈ T, 0 ≤ weight n)
    (hw1 : ∀ n ∈ T, weight n ≤ α) :
    (∑ n ∈ T, weight n * tauOutsideCellTest (coverIndex d n) L x0 ell) ≤
      (d : ℝ) * α * (tauOutsideSources U x0).card := by
  have hk : (0 : ℝ) < (ell - x0 : ℕ) := by exact_mod_cast Nat.sub_pos_of_lt hmargin
  have heq : (∑ n ∈ T, weight n * tauOutsideCellTest (coverIndex d n) L x0 ell) =
      (∑ x ∈ Ioc x0 ell, ∑ n ∈ T,
        weight n * if tauOutsideHits (coverIndex d n) L x then (1 : ℝ) else 0) /
          (ell - x0 : ℕ) := by
    unfold tauOutsideCellTest
    simp_rw [← mul_div_assoc, mul_sum, ← sum_div]
    rw [sum_comm]
  rw [heq]
  apply (div_le_iff₀ hk).mpr
  calc
    _ ≤ ∑ _x ∈ Ioc x0 ell, (d : ℝ) * α * (tauOutsideSources U x0).card :=
      sum_le_sum fun x hx => weighted_tau_outside_hits_le T hd hx hL hm weight hα hw0 hw1
    _ = _ := by simp [mul_comm]

theorem tau_outside_sources_card_le (U x0 : ℕ) {z : ℝ} (hz1 : 1 < z) (hz2 : z < 2) :
    ((tauOutsideSources U x0).card : ℝ) ≤
      z ^ (-(x0 : ℝ)) * (U : ℝ) *
        Real.exp ((z - 1) * ∑ p ∈ U.primesLE, (p : ℝ)⁻¹ + momentError z) := by
  have hz0 : 0 < z := by linarith
  have hpoint (q : ℕ) (hq : q ∈ tauOutsideSources U x0) :
      (1 : ℝ) ≤ z ^ (-(x0 : ℝ)) * z ^ OmegaIn Set.univ q := by
    have hΩ : LambertDigits.Digits.Laws.vTau q ≤ OmegaIn Set.univ q := by
      rw [OmegaIn_univ_eq_cardFactors]
      exact vTau_le_totalFactors (by have := (mem_Icc.mp (mem_filter.mp hq).1).1; omega)
    have hqω := (mem_filter.mp hq).2
    have hqΩ : (x0 : ℝ) < (OmegaIn Set.univ q : ℝ) := by
      exact_mod_cast hqω.trans_le hΩ
    have h := omega_deletion_le (b := 1) (B := (x0 : ℝ))
      (k := OmegaIn Set.univ q) (by norm_num) hz1
    simpa only [if_pos hqΩ, mul_one] using h
  have hm := moment_prefix_nat_le Set.univ hz1.le hz2 U
  simp only [Set.mem_univ, filter_true] at hm
  calc
    ((tauOutsideSources U x0).card : ℝ) = ∑ _q ∈ tauOutsideSources U x0, (1 : ℝ) := by simp
    _ ≤ ∑ q ∈ tauOutsideSources U x0, z ^ (-(x0 : ℝ)) * z ^ OmegaIn Set.univ q :=
      sum_le_sum hpoint
    _ ≤ ∑ q ∈ Icc 1 U, z ^ (-(x0 : ℝ)) * z ^ OmegaIn Set.univ q :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    _ = z ^ (-(x0 : ℝ)) * ∑ q ∈ Icc 1 U, z ^ OmegaIn Set.univ q := by rw [mul_sum]
    _ ≤ z ^ (-(x0 : ℝ)) * ((U : ℝ) *
        Real.exp ((z - 1) * ∑ p ∈ U.primesLE, (p : ℝ)⁻¹ + momentError z)) :=
      mul_le_mul_of_nonneg_left hm (by positivity)
    _ = _ := by ring

theorem tau_word_outside_full_le {Y : ℝ} (hY : 1 ≤ Y)
    (hN : 4 * (Q Y : ℝ) ≤ N Y) (hmargin : x0 Y < ell Y)
    (hell : (ell Y : ℝ) ≤ Y) {d : ℕ} (hd : d ∈ words Y (1 / 2)) :
    (∑ n ∈ probe Y, totalWeight Y n *
      tauOutsideCellTest (coverIndex d n) (LPrime Y) (x0 Y) (ell Y)) ≤
      minusOutsideErrorFull Y := by
  have hY0 : 0 < Y := lt_of_lt_of_le zero_lt_one hY
  have hN0 := N_pos hY0
  have hD0 : (0 : ℝ) < D Y := by exact_mod_cast D_pos Y
  have hw0 : ∀ n ∈ probe Y, 0 ≤ totalWeight Y n := by
    intro n _
    rw [total_weight_eq_point_mass]
    exact point_mass_nonneg _ _ _
  have hw1 : ∀ n ∈ probe Y, totalWeight Y n ≤ 2 / N Y := by
    intro n _
    rw [total_weight_eq_point_mass]
    exact point_mass_le_two_div (Q_pos Y) hN
  have hfin := weighted_tau_outside_cell_test_le (probe Y) (dilations_pos hd)
    hmargin (le_rfl : ell Y + x0 Y ≤ LPrime Y)
    (fun n hn => minus_outside_index_le_twelve_y hY hell hd hn) (totalWeight Y)
    (by positivity : 0 ≤ 2 / N Y) hw0 hw1
  have htail := tau_outside_sources_card_le ⌊12 * Y⌋₊ (x0 Y)
    (by norm_num : (1 : ℝ) < 3/2) (by norm_num : (3/2 : ℝ) < 2)
  norm_num only [show (3/2 : ℝ)-1=1/2 by norm_num] at htail
  have hdD : (d : ℝ) ≤ D Y := by exact_mod_cast dilations_le hd
  have hfactor : (d : ℝ) * (2 / N Y) ≤ 2 / Y := by
    calc
      _ ≤ (D Y : ℝ) * (2 / N Y) :=
        mul_le_mul_of_nonneg_right hdD (by positivity)
      _ = _ := by unfold N; field_simp
  have hUfactor : (2 / Y) * (⌊12 * Y⌋₊ : ℝ) ≤ 24 := by
    have h := mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity : 0 ≤ 12 * Y))
      (by positivity : 0 ≤ 2 / Y)
    have heq : (2 / Y) * (12 * Y) = 24 := by field_simp; norm_num
    exact h.trans_eq heq
  calc
    _ ≤ (d : ℝ) * (2 / N Y) * (tauOutsideSources ⌊12 * Y⌋₊ (x0 Y)).card := hfin
    _ ≤ (2 / Y) * (tauOutsideSources ⌊12 * Y⌋₊ (x0 Y)).card :=
      mul_le_mul_of_nonneg_right hfactor (Nat.cast_nonneg _)
    _ ≤ (2 / Y) * ((3 / 2 : ℝ) ^ (-(x0 Y : ℝ)) * (⌊12 * Y⌋₊ : ℝ) *
        Real.exp ((1 / 2 : ℝ) * primeReciprocal (12 * Y) + momentError (3 / 2))) :=
      mul_le_mul_of_nonneg_left htail (by positivity)
    _ = ((2 / Y) * (⌊12 * Y⌋₊ : ℝ)) * ((3 / 2 : ℝ) ^ (-(x0 Y : ℝ)) *
        Real.exp ((1 / 2 : ℝ) * primeReciprocal (12 * Y) + momentError (3 / 2))) := by ring
    _ ≤ 24 * ((3 / 2 : ℝ) ^ (-(x0 Y : ℝ)) *
        Real.exp ((1 / 2 : ℝ) * primeReciprocal (12 * Y) + momentError (3 / 2))) :=
      mul_le_mul_of_nonneg_right hUfactor (by positivity)
    _ = _ := by unfold minusOutsideErrorFull; ring

def tauOutsideMean (Y η : ℝ) : ℝ :=
  (∑ d ∈ words Y η, ∑ n ∈ probe Y,
    totalWeight Y n * tauOutsideCellTest (coverIndex d n) (LPrime Y) (x0 Y) (ell Y)) /
      M Y η

theorem tau_outside_mean_full_le {Y : ℝ} (hY : 1 ≤ Y)
    (hN : 4 * (Q Y : ℝ) ≤ N Y) (hmargin : x0 Y < ell Y)
    (hell : (ell Y : ℝ) ≤ Y) :
    tauOutsideMean Y (1 / 2) ≤ minusOutsideErrorFull Y := by
  have hM : (0 : ℝ) < M Y (1 / 2) := by
    exact_mod_cast M_pos Y (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) ≤ 1)
  unfold tauOutsideMean
  apply (div_le_iff₀ hM).mpr
  calc
    _ ≤ ∑ _d ∈ words Y (1 / 2), minusOutsideErrorFull Y :=
      sum_le_sum (fun d hd => tau_word_outside_full_le hY hN hmargin hell hd)
    _ = minusOutsideErrorFull Y * (M Y (1 / 2) : ℝ) := by simp [M, mul_comm]

theorem tau_outside_mean_full_tendsto :
    Tendsto (fun Y => tauOutsideMean Y (1 / 2)) atTop (𝓝 0) := by
  apply squeeze_zero' ?_ ?_ minus_outside_error_full_tendsto
  · exact Eventually.of_forall (fun Y => by
      unfold tauOutsideMean tauOutsideCellTest
      apply div_nonneg _ (Nat.cast_nonneg _)
      apply sum_nonneg
      intro d hd
      apply sum_nonneg
      intro n hn
      apply mul_nonneg
      · rw [total_weight_eq_point_mass]
        exact point_mass_nonneg _ _ _
      · apply div_nonneg _ (Nat.cast_nonneg _)
        exact sum_nonneg (fun x hx => by split_ifs <;> norm_num))
  · filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_four_Q_le_N,
      eventually_x0_lt_ell, eventually_ell_le_Y] with Y hY hN hm he
    exact tau_outside_mean_full_le hY hN hm he

#print axioms tau_outside_sources_card_le
#print axioms tau_word_outside_full_le
#print axioms tau_outside_mean_full_tendsto
end LambertDigits.Poisson.Hits
