import LambertDigits.Arithmetic.Model.PositionsTransfer
import LambertDigits.Arithmetic.Model.Exceptions
import LambertDigits.Arithmetic.Model.ParameterBounds

/-! # External sources in the plus case

Paper: Proposition, “Restoring all arithmetic sources”, lines
1850–1878. Right external sources cannot hit a target cell. Every left
external source has more than x₀ distinct prime factors. The finite
bound below counts the expected proportion of affected cells; their
exact count ell−x₀ cancels. The same atom and moment estimates as in
the paper are used.
-/

noncomputable section
open Filter Finset
open scoped Topology BigOperators Classical

namespace LambertDigits.Arithmetic.Model

def outsideHits (m L x : ℕ) : Prop :=
  ∃ q : ℕ, 1 ≤ q ∧ q ∉ Ioc m (m + L) ∧ hPlus q = m + x

def outsideCellTest (m L x0 ell : ℕ) : ℝ :=
  (∑ x ∈ Ioc x0 ell, if outsideHits m L x then (1 : ℝ) else 0) / (ell - x0 : ℕ)

def outsideSources (U x0 : ℕ) : Finset ℕ :=
  (Icc 1 U).filter fun q => x0 < omega q

/-- Right external sources are impossible in the plus case. -/
theorem outside_plus_left {q m L x : ℕ} (hx : x ≤ L)
    (hnot : q ∉ Ioc m (m + L)) (hland : hPlus q = m + x) : q ≤ m := by
  have hheight := source_le_height q
  rw [hland] at hheight
  by_contra hleft
  apply hnot
  exact mem_Ioc.mpr ⟨by omega, by omega⟩

/-- The large-ω condition used in the paper, without an asymptotic hypothesis. -/
theorem outside_plus_omega {q m L x0 ell x : ℕ} (hx : x ∈ Ioc x0 ell)
    (hL : ell ≤ L) (hnot : q ∉ Ioc m (m + L)) (hland : hPlus q = m + x) :
    x0 < omega q := by
  have hleft := outside_plus_left ((mem_Ioc.mp hx).2.trans hL) hnot hland
  have hx0 := (mem_Ioc.mp hx).1
  unfold hPlus at hland
  omega

theorem outside_hits_source {m L x0 ell x U : ℕ} (hx : x ∈ Ioc x0 ell)
    (hL : ell ≤ L) (hm : m ≤ U) (h : outsideHits m L x) :
    ∃ q ∈ outsideSources U x0, hPlus q = m + x := by
  obtain ⟨q, hq, hnot, hland⟩ := h
  have hleft := outside_plus_left ((mem_Ioc.mp hx).2.trans hL) hnot hland
  exact ⟨q, mem_filter.mpr ⟨mem_Icc.mpr ⟨hq, hleft.trans hm⟩,
    outside_plus_omega hx hL hnot hland⟩, hland⟩

theorem outside_hits_indicator_le {m L x0 ell x U : ℕ} (hx : x ∈ Ioc x0 ell)
    (hL : ell ≤ L) (hm : m ≤ U) :
    (if outsideHits m L x then (1 : ℝ) else 0) ≤
      ∑ q ∈ outsideSources U x0, if hPlus q = m + x then (1 : ℝ) else 0 := by
  by_cases h : outsideHits m L x
  · rw [if_pos h]
    obtain ⟨q, hq, hland⟩ := outside_hits_source hx hL hm h
    have hs := single_le_sum
      (f := fun q => if hPlus q = m + x then (1 : ℝ) else 0)
      (fun q _ => by split_ifs <;> norm_num) hq
    simpa only [if_pos hland] using hs
  · rw [if_neg h]
    exact sum_nonneg fun _ _ => by split_ifs <;> norm_num

theorem weighted_landing_le_atom (T : Finset ℕ) {d : ℕ} (hd : 0 < d)
    (height x : ℕ) (weight : ℕ → ℝ) {α : ℝ} (hα : 0 ≤ α)
    (hw0 : ∀ n ∈ T, 0 ≤ weight n) (hw1 : ∀ n ∈ T, weight n ≤ α) :
    (∑ n ∈ T, weight n * if height = coverIndex d n + x then (1 : ℝ) else 0) ≤
      (d : ℝ) * α := by
  have heq : (∑ n ∈ T, weight n * if height = coverIndex d n + x then (1 : ℝ) else 0) =
      ∑ n ∈ T.filter (fun n => height = coverIndex d n + x), weight n := by
    simp only [sum_filter, mul_ite, mul_one, mul_zero]
  rw [heq]
  have hsub : T.filter (fun n => height = coverIndex d n + x) ⊆
      T.filter (fun n => coverIndex d n = height - x) := by
    intro n hn
    obtain ⟨hnT, hland⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨hnT, by omega⟩
  exact (sum_le_sum_of_subset_of_nonneg hsub
    (fun n hn _ => hw0 n (mem_filter.mp hn).1)).trans
    (cover_atom_le T hd (height - x) weight hα hw1)

/-- One target cell: the atom bound times the number of possible sources with large ω. -/
theorem weighted_outside_hits_le (T : Finset ℕ) {d L x0 ell x U : ℕ}
    (hd : 0 < d) (hx : x ∈ Ioc x0 ell) (hL : ell ≤ L)
    (hm : ∀ n ∈ T, coverIndex d n ≤ U) (weight : ℕ → ℝ) {α : ℝ}
    (hα : 0 ≤ α) (hw0 : ∀ n ∈ T, 0 ≤ weight n)
    (hw1 : ∀ n ∈ T, weight n ≤ α) :
    (∑ n ∈ T, weight n * if outsideHits (coverIndex d n) L x then (1 : ℝ) else 0) ≤
      (d : ℝ) * α * (outsideSources U x0).card := by
  calc
    _ ≤ ∑ n ∈ T, weight n *
        ∑ q ∈ outsideSources U x0, if hPlus q = coverIndex d n + x then (1 : ℝ) else 0 :=
      sum_le_sum fun n hn => mul_le_mul_of_nonneg_left
        (outside_hits_indicator_le hx hL (hm n hn)) (hw0 n hn)
    _ = ∑ q ∈ outsideSources U x0, ∑ n ∈ T,
        weight n * if hPlus q = coverIndex d n + x then (1 : ℝ) else 0 := by
      simp_rw [mul_sum]
      rw [sum_comm]
    _ ≤ ∑ _q ∈ outsideSources U x0, (d : ℝ) * α :=
      sum_le_sum fun q _ => weighted_landing_le_atom T hd (hPlus q) x weight hα hw0 hw1
    _ = (d : ℝ) * α * (outsideSources U x0).card := by simp [mul_comm]

/-- The exact cell normalization cancels the factor ell−x₀ again. -/
theorem weighted_outside_cell_test_le (T : Finset ℕ) {d L x0 ell U : ℕ}
    (hd : 0 < d) (hmargin : x0 < ell) (hL : ell ≤ L)
    (hm : ∀ n ∈ T, coverIndex d n ≤ U) (weight : ℕ → ℝ) {α : ℝ}
    (hα : 0 ≤ α) (hw0 : ∀ n ∈ T, 0 ≤ weight n)
    (hw1 : ∀ n ∈ T, weight n ≤ α) :
    (∑ n ∈ T, weight n * outsideCellTest (coverIndex d n) L x0 ell) ≤
      (d : ℝ) * α * (outsideSources U x0).card := by
  have hk : (0 : ℝ) < (ell - x0 : ℕ) := by exact_mod_cast Nat.sub_pos_of_lt hmargin
  have heq : (∑ n ∈ T, weight n * outsideCellTest (coverIndex d n) L x0 ell) =
      (∑ x ∈ Ioc x0 ell, ∑ n ∈ T,
        weight n * if outsideHits (coverIndex d n) L x then (1 : ℝ) else 0) /
          (ell - x0 : ℕ) := by
    unfold outsideCellTest
    simp_rw [← mul_div_assoc, mul_sum, ← sum_div]
    rw [sum_comm]
  rw [heq]
  apply (div_le_iff₀ hk).mpr
  calc
    _ ≤ ∑ _x ∈ Ioc x0 ell, (d : ℝ) * α * (outsideSources U x0).card :=
      sum_le_sum fun x hx => weighted_outside_hits_le T hd hx hL hm weight hα hw0 hw1
    _ = _ := by simp [mul_comm]

/-- Moment (3.32) supplies the finite large-ω tail bound. -/
theorem outside_sources_card_le (U x0 : ℕ) {z : ℝ} (hz1 : 1 < z) (hz2 : z < 2) :
    ((outsideSources U x0).card : ℝ) ≤
      z ^ (-(x0 : ℝ)) * (U : ℝ) *
        Real.exp ((z - 1) * ∑ p ∈ U.primesLE, (p : ℝ)⁻¹ + momentError z) := by
  have hz0 : 0 < z := by linarith
  have hpoint (q : ℕ) (hq : q ∈ outsideSources U x0) :
      (1 : ℝ) ≤ z ^ (-(x0 : ℝ)) * z ^ OmegaIn Set.univ q := by
    have hΩ : omega q ≤ OmegaIn Set.univ q := by
      simpa only [array_omega_eq_card, Set.mem_univ, filter_true] using
        restricted_primeFactors_card_le_OmegaIn Set.univ q
    have hqω := (mem_filter.mp hq).2
    have hqΩ : (x0 : ℝ) < (OmegaIn Set.univ q : ℝ) := by
      exact_mod_cast hqω.trans_le hΩ
    have h := omega_deletion_le (b := 1) (B := (x0 : ℝ))
      (k := OmegaIn Set.univ q) (by norm_num) hz1
    simpa only [if_pos hqΩ, mul_one] using h
  have hm := moment_prefix_nat_le Set.univ hz1.le hz2 U
  simp only [Set.mem_univ, filter_true] at hm
  calc
    ((outsideSources U x0).card : ℝ) = ∑ _q ∈ outsideSources U x0, (1 : ℝ) := by simp
    _ ≤ ∑ q ∈ outsideSources U x0, z ^ (-(x0 : ℝ)) * z ^ OmegaIn Set.univ q :=
      sum_le_sum hpoint
    _ ≤ ∑ q ∈ Icc 1 U, z ^ (-(x0 : ℝ)) * z ^ OmegaIn Set.univ q :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    _ = z ^ (-(x0 : ℝ)) * ∑ q ∈ Icc 1 U, z ^ OmegaIn Set.univ q := by rw [mul_sum]
    _ ≤ z ^ (-(x0 : ℝ)) * ((U : ℝ) *
        Real.exp ((z - 1) * ∑ p ∈ U.primesLE, (p : ℝ)⁻¹ + momentError z)) :=
      mul_le_mul_of_nonneg_left hm (by positivity)
    _ = _ := by ring

namespace PaperArray
open PaperParameter

theorem cover_index_le_three_y {Y η : ℝ} (hY : 3 ≤ Y) (hη : η ≤ 1 / 4)
    {d n : ℕ} (hd : d ∈ words Y η) (hn : n ∈ probe Y) :
    coverIndex d n ≤ ⌊3 * Y⌋₊ := by
  have hY0 : 0 < Y := by linarith
  have hN0 := N_pos hY0
  have hd0 := dilations_pos hd
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  have hDr : (0 : ℝ) ≤ D Y := Nat.cast_nonneg _
  have hnear := dilations_restricted hd
  have hthree : 3 * (D Y : ℝ) ≤ 4 * d := by
    nlinarith [mul_le_mul_of_nonneg_right hη hDr]
  have hn2 : (n : ℝ) ≤ 2 * N Y :=
    (by exact_mod_cast (mem_Ioc.mp hn).2 : (n : ℝ) ≤ ⌊2 * N Y⌋₊).trans
      (Nat.floor_le (by positivity : 0 ≤ 2 * N Y))
  have hndiv : (n : ℝ) / d ≤ 2 * N Y / d := div_le_div_of_nonneg_right hn2 hdR.le
  have hscale : 2 * N Y / d ≤ (8 / 3 : ℝ) * Y := by
    apply (div_le_iff₀ hdR).mpr
    unfold N
    nlinarith [mul_le_mul_of_nonneg_right hthree hY0.le]
  have hceil := Nat.ceil_lt_add_one (div_nonneg (Nat.cast_nonneg n) hdR.le)
  change (coverIndex d n : ℝ) < (n : ℝ) / d + 1 at hceil
  apply (Nat.le_floor_iff (by positivity : 0 ≤ 3 * Y)).mpr
  linarith

/-- Expected proportion of cells touched by external sources, averaged over
    the words that have already been restricted. -/
def outsideMean (Y η : ℝ) : ℝ :=
  (∑ d ∈ words Y η, ∑ n ∈ probe Y,
    totalWeight Y n * outsideCellTest (coverIndex d n) (LPrime Y) (x0 Y) (ell Y)) /
      M Y η

def outsideError (Y : ℝ) : ℝ :=
  6 * (3 / 2 : ℝ) ^ (-(x0 Y : ℝ)) *
    Real.exp ((1 / 2 : ℝ) * primeReciprocal (3 * Y) + momentError (3 / 2))

theorem word_outside_mean_le {Y η : ℝ} (hY : 3 ≤ Y) (hη : η ≤ 1 / 4)
    (hN : 4 * (Q Y : ℝ) ≤ N Y) (hmargin : x0 Y < ell Y)
    {d : ℕ} (hd : d ∈ words Y η) {z : ℝ} (hz1 : 1 < z) (hz2 : z < 2) :
    (∑ n ∈ probe Y, totalWeight Y n *
      outsideCellTest (coverIndex d n) (LPrime Y) (x0 Y) (ell Y)) ≤
      6 * z ^ (-(x0 Y : ℝ)) *
        Real.exp ((z - 1) * primeReciprocal (3 * Y) + momentError z) := by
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
  have hfin := weighted_outside_cell_test_le (probe Y) (dilations_pos hd)
    hmargin (by simp only [LPrime]; omega : ell Y ≤ LPrime Y)
    (fun n hn => cover_index_le_three_y hY hη hd hn) (totalWeight Y)
    (by positivity : 0 ≤ 2 / N Y) hw0 hw1
  have htail := outside_sources_card_le ⌊3 * Y⌋₊ (x0 Y) hz1 hz2
  change ((outsideSources ⌊3 * Y⌋₊ (x0 Y)).card : ℝ) ≤
    z ^ (-(x0 Y : ℝ)) * (⌊3 * Y⌋₊ : ℝ) *
      Real.exp ((z - 1) * primeReciprocal (3 * Y) + momentError z) at htail
  have hdD : (d : ℝ) ≤ D Y := by exact_mod_cast dilations_le hd
  have hfactor : (d : ℝ) * (2 / N Y) ≤ 2 / Y := by
    calc
      (d : ℝ) * (2 / N Y) ≤ (D Y : ℝ) * (2 / N Y) :=
        mul_le_mul_of_nonneg_right hdD (by positivity)
      _ = 2 / Y := by unfold N; field_simp
  have hU : (⌊3 * Y⌋₊ : ℝ) ≤ 3 * Y := Nat.floor_le (by positivity)
  have hUfactor : (2 / Y) * (⌊3 * Y⌋₊ : ℝ) ≤ 6 := by
    have h := mul_le_mul_of_nonneg_left hU (by positivity : 0 ≤ 2 / Y)
    have heq : (2 / Y) * (3 * Y) = 6 := by field_simp; norm_num
    exact h.trans_eq heq
  calc
    _ ≤ (d : ℝ) * (2 / N Y) * (outsideSources ⌊3 * Y⌋₊ (x0 Y)).card := hfin
    _ ≤ (2 / Y) * (outsideSources ⌊3 * Y⌋₊ (x0 Y)).card :=
      mul_le_mul_of_nonneg_right hfactor (Nat.cast_nonneg _)
    _ ≤ (2 / Y) * (z ^ (-(x0 Y : ℝ)) * (⌊3 * Y⌋₊ : ℝ) *
        Real.exp ((z - 1) * primeReciprocal (3 * Y) + momentError z)) :=
      mul_le_mul_of_nonneg_left htail (by positivity)
    _ = ((2 / Y) * (⌊3 * Y⌋₊ : ℝ)) * (z ^ (-(x0 Y : ℝ)) *
        Real.exp ((z - 1) * primeReciprocal (3 * Y) + momentError z)) := by ring
    _ ≤ 6 * (z ^ (-(x0 Y : ℝ)) *
        Real.exp ((z - 1) * primeReciprocal (3 * Y) + momentError z)) :=
      mul_le_mul_of_nonneg_right hUfactor (by positivity)
    _ = _ := by ring

theorem outside_mean_le {Y η : ℝ} (hY : 3 ≤ Y) (hη0 : 0 < η) (hη1 : η ≤ 1 / 4)
    (hN : 4 * (Q Y : ℝ) ≤ N Y) (hmargin : x0 Y < ell Y) :
    outsideMean Y η ≤ outsideError Y := by
  have hM : (0 : ℝ) < M Y η := by exact_mod_cast M_pos Y hη0 (by linarith)
  unfold outsideMean
  apply (div_le_iff₀ hM).mpr
  calc
    _ ≤ ∑ _d ∈ words Y η, outsideError Y := by
      apply sum_le_sum
      intro d hd
      have h := word_outside_mean_le hY hη1 hN hmargin hd
        (by norm_num : (1 : ℝ) < 3 / 2) (by norm_num : (3 / 2 : ℝ) < 2)
      norm_num only [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num] at h
      exact h
    _ = outsideError Y * (M Y η : ℝ) := by simp [M, mul_comm]

theorem primeReciprocal_threeY_upper :
    ∃ C : ℝ, ∀ᶠ Y : ℝ in atTop, primeReciprocal (3 * Y) ≤ lambda Y + C := by
  obtain ⟨B, hB⟩ := mertens_threshold
  obtain ⟨X₀, _hX₀, hX⟩ := hB 1 (by norm_num)
  refine ⟨B + Real.log 2 + 1, ?_⟩
  filter_upwards [eventually_ge_atTop X₀, eventually_ge_atTop (3 : ℝ)] with Y hYX hY
  have hY0 : 0 < Y := by linarith
  have hY1 : 1 < Y := by linarith
  have hM := (abs_le.mp (hX (3 * Y) (by linarith))).2
  have hlog3 : Real.log 3 ≤ Real.log Y := Real.log_le_log (by norm_num) hY
  have hlogup : Real.log (3 * Y) ≤ 2 * Real.log Y := by
    rw [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) hY0.ne']
    linarith
  have hll : Real.log (Real.log (3 * Y)) ≤ lambda Y + Real.log 2 := by
    have h := Real.log_le_log (Real.log_pos (by linarith : 1 < 3 * Y)) hlogup
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (Real.log_pos hY1).ne'] at h
    simpa only [lambda, add_comm] using h
  linarith

theorem outside_error_nonneg (Y : ℝ) : 0 ≤ outsideError Y := by
  unfold outsideError
  positivity

/-- The remainder cost of external sources vanishes without any arithmetic import. -/
theorem outside_error_tendsto : Tendsto outsideError atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := primeReciprocal_threeY_upper
  let A : ℝ := C / 2 + momentError (3 / 2)
  have h4 : Tendsto (fun Y => 4 * lambda Y) atTop atTop :=
    lambda_tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 4)
  have hbound : Tendsto (fun Y => (6 * Real.exp A) * Real.exp (-(4 * lambda Y)))
      atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp h4).const_mul (6 * Real.exp A)
  apply squeeze_zero' (Eventually.of_forall outside_error_nonneg) ?_ hbound
  filter_upwards [hC, lambda_tendsto.eventually_ge_atTop 0] with Y hCY hlam
  have hx : 16 * lambda Y ≤ (x0 Y : ℝ) := by
    simpa only [x0, K, Nat.cast_ofNat] using Nat.le_ceil (16 * lambda Y)
  have hlog : (1 / 3 : ℝ) ≤ Real.log (3 / 2) := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 3 / 2)
    norm_num at h
    exact h
  have hlog0 : 0 ≤ Real.log (3 / 2) := Real.log_nonneg (by norm_num)
  have hmul1 := mul_le_mul_of_nonneg_left hx hlog0
  have hmul2 := mul_le_mul_of_nonneg_right hlog (show 0 ≤ 16 * lambda Y by positivity)
  have hexp : Real.log (3 / 2) * (-(x0 Y : ℝ)) +
      (1 / 2 : ℝ) * primeReciprocal (3 * Y) + momentError (3 / 2) ≤ A - 4 * lambda Y := by
    dsimp [A]
    nlinarith
  calc
    outsideError Y = 6 * Real.exp (Real.log (3 / 2) * (-(x0 Y : ℝ)) +
        (1 / 2 : ℝ) * primeReciprocal (3 * Y) + momentError (3 / 2)) := by
      unfold outsideError
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    _ ≤ 6 * Real.exp (A - 4 * lambda Y) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by norm_num)
    _ = (6 * Real.exp A) * Real.exp (-(4 * lambda Y)) := by
      rw [sub_eq_add_neg, Real.exp_add]
      ring

theorem outside_mean_threshold (ε : ℝ) (hε : 0 < ε) :
    ∃ Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y → ∀ η : ℝ, 0 < η → η ≤ 1 / 4 →
      outsideMean Y η ≤ ε := by
  apply eventually_atTop.mp
  filter_upwards [outside_error_tendsto.eventually (ge_mem_nhds hε),
    eventually_ge_atTop (3 : ℝ), eventually_four_Q_le_N, eventually_x0_lt_ell]
    with Y hεY hY hN hmargin
  intro η hη0 hη1
  exact (outside_mean_le hY hη0 hη1 hN hmargin).trans hεY

#print axioms weighted_outside_cell_test_le
#print axioms outside_sources_card_le
#print axioms outside_mean_threshold

end PaperArray
end LambertDigits.Arithmetic.Model
