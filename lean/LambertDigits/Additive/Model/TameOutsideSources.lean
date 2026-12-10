import LambertDigits.Additive.Model.Arithmetic
import LambertDigits.Additive.Model.TameParameters
import LambertDigits.Arithmetic.Model.OutsideSources

/-!
# Outer sources for the general tame plus shift

The geometric landing estimate is the existing atomic theorem. The only
new arithmetic input is f(n)<=C*Omega(n). The Omega moment is applied
with the real threshold x0/C. All sources are positive; sources to the
right of the window are impossible because f>=0. The cell count is
normalized exactly by ell-x0. C stays fixed in every passage to a limit.
-/

noncomputable section
open Filter Finset LambertDigits.Arithmetic.Model
open scoped Topology BigOperators Classical

namespace LambertDigits.Additive.Model.TameModel

def outsideHits (f : ℕ → ℕ) (m L x : ℕ) : Prop :=
  ∃ q : ℕ, 1 ≤ q ∧ q ∉ Ioc m (m + L) ∧ shift f q = m + x

def outsideCellTest (f : ℕ → ℕ) (m L x0 ell : ℕ) : ℝ :=
  (∑ x ∈ Ioc x0 ell, if outsideHits f m L x then (1 : ℝ) else 0) /
    (ell - x0 : ℕ)

def outsideSources (f : ℕ → ℕ) (U x0 : ℕ) : Finset ℕ :=
  (Icc 1 U).filter fun q => x0 < f q

theorem outside_plus_left (f : ℕ → ℕ) {q m L x : ℕ} (hx : x ≤ L)
    (hnot : q ∉ Ioc m (m + L)) (hland : shift f q = m + x) : q ≤ m := by
  have hheight := LambertDigits.Additive.Model.source_le_height f q
  rw [hland] at hheight
  by_contra hleft
  apply hnot
  exact mem_Ioc.mpr ⟨by omega, by omega⟩

theorem outside_plus_value (f : ℕ → ℕ) {q m L x0 ell x : ℕ}
    (hx : x ∈ Ioc x0 ell) (hL : ell ≤ L)
    (hnot : q ∉ Ioc m (m + L)) (hland : shift f q = m + x) :
    x0 < f q := by
  have hleft := outside_plus_left f ((mem_Ioc.mp hx).2.trans hL) hnot hland
  have hx0 := (mem_Ioc.mp hx).1
  unfold shift at hland
  omega

theorem outside_hits_source (f : ℕ → ℕ) {m L x0 ell x U : ℕ}
    (hx : x ∈ Ioc x0 ell) (hL : ell ≤ L) (hm : m ≤ U)
    (h : outsideHits f m L x) :
    ∃ q ∈ outsideSources f U x0, shift f q = m + x := by
  obtain ⟨q, hq, hnot, hland⟩ := h
  have hleft := outside_plus_left f ((mem_Ioc.mp hx).2.trans hL) hnot hland
  exact ⟨q, mem_filter.mpr ⟨mem_Icc.mpr ⟨hq, hleft.trans hm⟩,
    outside_plus_value f hx hL hnot hland⟩, hland⟩

theorem outside_hits_indicator_le (f : ℕ → ℕ) {m L x0 ell x U : ℕ}
    (hx : x ∈ Ioc x0 ell) (hL : ell ≤ L) (hm : m ≤ U) :
    (if outsideHits f m L x then (1 : ℝ) else 0) ≤
      ∑ q ∈ outsideSources f U x0,
        if shift f q = m + x then (1 : ℝ) else 0 := by
  by_cases h : outsideHits f m L x
  · rw [if_pos h]
    obtain ⟨q, hq, hland⟩ := outside_hits_source f hx hL hm h
    have hs := single_le_sum
      (f := fun q => if shift f q = m + x then (1 : ℝ) else 0)
      (fun q _ => by split_ifs <;> norm_num) hq
    simpa only [if_pos hland] using hs
  · rw [if_neg h]
    exact sum_nonneg fun _ _ => by split_ifs <;> norm_num

/-- The existing atomic landing theorem is independent of the height function. -/
theorem weighted_outside_hits_le (f : ℕ → ℕ) (T : Finset ℕ)
    {d L x0 ell x U : ℕ} (hd : 0 < d) (hx : x ∈ Ioc x0 ell) (hL : ell ≤ L)
    (hm : ∀ n ∈ T, coverIndex d n ≤ U) (weight : ℕ → ℝ) {α : ℝ}
    (hα : 0 ≤ α) (hw0 : ∀ n ∈ T, 0 ≤ weight n)
    (hw1 : ∀ n ∈ T, weight n ≤ α) :
    (∑ n ∈ T, weight n *
      if outsideHits f (coverIndex d n) L x then (1 : ℝ) else 0) ≤
      (d : ℝ) * α * (outsideSources f U x0).card := by
  calc
    _ ≤ ∑ n ∈ T, weight n * ∑ q ∈ outsideSources f U x0,
        if shift f q = coverIndex d n + x then (1 : ℝ) else 0 :=
      sum_le_sum fun n hn => mul_le_mul_of_nonneg_left
        (outside_hits_indicator_le f hx hL (hm n hn)) (hw0 n hn)
    _ = ∑ q ∈ outsideSources f U x0, ∑ n ∈ T,
        weight n * if shift f q = coverIndex d n + x then (1 : ℝ) else 0 := by
      simp_rw [mul_sum]
      rw [sum_comm]
    _ ≤ ∑ _q ∈ outsideSources f U x0, (d : ℝ) * α :=
      sum_le_sum fun q _ => LambertDigits.Arithmetic.Model.weighted_landing_le_atom T hd
        (shift f q) x weight hα hw0 hw1
    _ = (d : ℝ) * α * (outsideSources f U x0).card := by simp [mul_comm]

/-- Exact cell normalization, without loss of a window factor. -/
theorem weighted_outside_cell_test_le (f : ℕ → ℕ) (T : Finset ℕ)
    {d L x0 ell U : ℕ} (hd : 0 < d) (hmargin : x0 < ell) (hL : ell ≤ L)
    (hm : ∀ n ∈ T, coverIndex d n ≤ U) (weight : ℕ → ℝ) {α : ℝ}
    (hα : 0 ≤ α) (hw0 : ∀ n ∈ T, 0 ≤ weight n)
    (hw1 : ∀ n ∈ T, weight n ≤ α) :
    (∑ n ∈ T, weight n * outsideCellTest f (coverIndex d n) L x0 ell) ≤
      (d : ℝ) * α * (outsideSources f U x0).card := by
  have hk : (0 : ℝ) < (ell - x0 : ℕ) := by exact_mod_cast Nat.sub_pos_of_lt hmargin
  have heq : (∑ n ∈ T, weight n * outsideCellTest f (coverIndex d n) L x0 ell) =
      (∑ x ∈ Ioc x0 ell, ∑ n ∈ T,
        weight n * if outsideHits f (coverIndex d n) L x then (1 : ℝ) else 0) /
          (ell - x0 : ℕ) := by
    unfold outsideCellTest
    simp_rw [← mul_div_assoc, mul_sum, ← sum_div]
    rw [sum_comm]
  rw [heq]
  apply (div_le_iff₀ hk).mpr
  calc
    _ ≤ ∑ _x ∈ Ioc x0 ell, (d : ℝ) * α * (outsideSources f U x0).card :=
      sum_le_sum fun x hx =>
        weighted_outside_hits_le f T hd hx hL hm weight hα hw0 hw1
    _ = _ := by simp [mul_comm]

/-- Real exceptional threshold; no loss from natural-number division. -/
theorem outside_sources_card_le {f : ℕ → ℕ} (hf : additive f) (C : ℕ)
    (hCpos : 1 ≤ C)
    (hC : ∀ p v : ℕ, p.Prime → 1 ≤ v → f (p ^ v) ≤ C * v)
    (U x0 : ℕ) {z : ℝ} (hz1 : 1 < z) (hz2 : z < 2) :
    ((outsideSources f U x0).card : ℝ) ≤
      z ^ (-((x0 : ℝ) / C)) * (U : ℝ) *
        Real.exp ((z - 1) * ∑ p ∈ U.primesLE, (p : ℝ)⁻¹ + momentError z) := by
  have hz0 : 0 < z := by linarith
  have hCr : (0 : ℝ) < C := by exact_mod_cast (show 0 < C by omega)
  have hpoint (q : ℕ) (hq : q ∈ outsideSources f U x0) :
      (1 : ℝ) ≤ z ^ (-((x0 : ℝ) / C)) * z ^ OmegaIn Set.univ q := by
    obtain ⟨hqU, hqf⟩ := mem_filter.mp hq
    have hq0 : q ≠ 0 := by have := (mem_Icc.mp hqU).1; omega
    have hΩ := additive.le_mul_cardFactors hf hC hq0
    rw [← OmegaIn_univ_eq_cardFactors] at hΩ
    have hqΩ : (x0 : ℝ) / C < (OmegaIn Set.univ q : ℝ) := by
      apply (div_lt_iff₀ hCr).mpr
      have hh : (x0 : ℝ) < (C : ℝ) * OmegaIn Set.univ q := by
        exact_mod_cast hqf.trans_le hΩ
      nlinarith
    have h := omega_deletion_le (b := 1) (B := (x0 : ℝ) / C)
      (k := OmegaIn Set.univ q) (by norm_num) hz1
    simpa only [if_pos hqΩ, mul_one] using h
  have hm := moment_prefix_nat_le Set.univ hz1.le hz2 U
  simp only [Set.mem_univ, filter_true] at hm
  calc
    ((outsideSources f U x0).card : ℝ) =
        ∑ _q ∈ outsideSources f U x0, (1 : ℝ) := by simp
    _ ≤ ∑ q ∈ outsideSources f U x0,
        z ^ (-((x0 : ℝ) / C)) * z ^ OmegaIn Set.univ q := sum_le_sum hpoint
    _ ≤ ∑ q ∈ Icc 1 U, z ^ (-((x0 : ℝ) / C)) * z ^ OmegaIn Set.univ q :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    _ = z ^ (-((x0 : ℝ) / C)) * ∑ q ∈ Icc 1 U, z ^ OmegaIn Set.univ q := by
      rw [mul_sum]
    _ ≤ z ^ (-((x0 : ℝ) / C)) * ((U : ℝ) *
        Real.exp ((z - 1) * ∑ p ∈ U.primesLE, (p : ℝ)⁻¹ + momentError z)) :=
      mul_le_mul_of_nonneg_left hm (by positivity)
    _ = _ := by ring

open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray

def outsideMean (f : ℕ → ℕ) (C : ℕ) (Y η : ℝ) : ℝ :=
  (∑ d ∈ words Y η, ∑ n ∈ probe Y,
    totalWeight Y n * outsideCellTest f (coverIndex d n)
      (TameParameters.LPrime C Y) (TameParameters.x0 C Y) (ell Y)) / M Y η

def outsideError (C : ℕ) (Y : ℝ) : ℝ :=
  6 * (3 / 2 : ℝ) ^ (-((TameParameters.x0 C Y : ℝ) / C)) *
    Real.exp ((1 / 2 : ℝ) * primeReciprocal (3 * Y) + momentError (3 / 2))

theorem word_outside_mean_le {f : ℕ → ℕ} (hf : additive f) (C : ℕ)
    (hCpos : 1 ≤ C)
    (hC : ∀ p v : ℕ, p.Prime → 1 ≤ v → f (p ^ v) ≤ C * v)
    {Y η : ℝ} (hY : 3 ≤ Y) (hη : η ≤ 1 / 4)
    (hN : 4 * (Q Y : ℝ) ≤ N Y) (hmargin : TameParameters.x0 C Y < ell Y)
    {d : ℕ} (hd : d ∈ words Y η) {z : ℝ} (hz1 : 1 < z) (hz2 : z < 2) :
    (∑ n ∈ probe Y, totalWeight Y n * outsideCellTest f (coverIndex d n)
      (TameParameters.LPrime C Y) (TameParameters.x0 C Y) (ell Y)) ≤
      6 * z ^ (-((TameParameters.x0 C Y : ℝ) / C)) *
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
  have hfin := weighted_outside_cell_test_le f (probe Y) (dilations_pos hd)
    hmargin (by simp only [TameParameters.LPrime]; omega : ell Y ≤ TameParameters.LPrime C Y)
    (fun n hn => cover_index_le_three_y hY hη hd hn) (totalWeight Y)
    (by positivity : 0 ≤ 2 / N Y) hw0 hw1
  have htail := outside_sources_card_le hf C hCpos hC ⌊3 * Y⌋₊
    (TameParameters.x0 C Y) hz1 hz2
  change ((outsideSources f ⌊3 * Y⌋₊ (TameParameters.x0 C Y)).card : ℝ) ≤
    z ^ (-((TameParameters.x0 C Y : ℝ) / C)) * (⌊3 * Y⌋₊ : ℝ) *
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
    _ ≤ (d : ℝ) * (2 / N Y) * (outsideSources f ⌊3 * Y⌋₊ (TameParameters.x0 C Y)).card :=
      hfin
    _ ≤ (2 / Y) * (outsideSources f ⌊3 * Y⌋₊ (TameParameters.x0 C Y)).card :=
      mul_le_mul_of_nonneg_right hfactor (Nat.cast_nonneg _)
    _ ≤ (2 / Y) * (z ^ (-((TameParameters.x0 C Y : ℝ) / C)) * (⌊3 * Y⌋₊ : ℝ) *
        Real.exp ((z - 1) * primeReciprocal (3 * Y) + momentError z)) :=
      mul_le_mul_of_nonneg_left htail (by positivity)
    _ = ((2 / Y) * (⌊3 * Y⌋₊ : ℝ)) * (z ^ (-((TameParameters.x0 C Y : ℝ) / C)) *
        Real.exp ((z - 1) * primeReciprocal (3 * Y) + momentError z)) := by ring
    _ ≤ 6 * (z ^ (-((TameParameters.x0 C Y : ℝ) / C)) *
        Real.exp ((z - 1) * primeReciprocal (3 * Y) + momentError z)) :=
      mul_le_mul_of_nonneg_right hUfactor (by positivity)
    _ = _ := by ring

theorem outside_mean_le {f : ℕ → ℕ} (hf : additive f) (C : ℕ) (hCpos : 1 ≤ C)
    (hC : ∀ p v : ℕ, p.Prime → 1 ≤ v → f (p ^ v) ≤ C * v)
    {Y η : ℝ} (hY : 3 ≤ Y) (hη0 : 0 < η) (hη1 : η ≤ 1 / 4)
    (hN : 4 * (Q Y : ℝ) ≤ N Y) (hmargin : TameParameters.x0 C Y < ell Y) :
    outsideMean f C Y η ≤ outsideError C Y := by
  have hM : (0 : ℝ) < M Y η := by exact_mod_cast M_pos Y hη0 (by linarith)
  unfold outsideMean
  apply (div_le_iff₀ hM).mpr
  calc
    _ ≤ ∑ _d ∈ words Y η, outsideError C Y := by
      apply sum_le_sum
      intro d hd
      have h := word_outside_mean_le hf C hCpos hC hY hη1 hN hmargin hd
        (by norm_num : (1 : ℝ) < 3 / 2) (by norm_num : (3 / 2 : ℝ) < 2)
      norm_num only [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num] at h
      exact h
    _ = outsideError C Y * (M Y η : ℝ) := by simp [M, mul_comm]

theorem outside_error_nonneg (C : ℕ) (Y : ℝ) : 0 ≤ outsideError C Y := by
  unfold outsideError
  positivity

theorem outside_mean_nonneg (f : ℕ → ℕ) (C : ℕ) (Y η : ℝ) :
    0 ≤ outsideMean f C Y η := by
  unfold outsideMean
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply sum_nonneg
  intro d hd
  apply sum_nonneg
  intro n hn
  apply mul_nonneg
  · rw [total_weight_eq_point_mass]
    exact point_mass_nonneg _ _ _
  · unfold outsideCellTest
    apply div_nonneg _ (Nat.cast_nonneg _)
    exact sum_nonneg fun _ _ => by split_ifs <;> norm_num

/-- The enlarged boundary gives a vanishing majorant for every fixed C. -/
theorem outside_error_tendsto (C : ℕ) (hCpos : 1 ≤ C) :
    Tendsto (outsideError C) atTop (𝓝 0) := by
  obtain ⟨B, hB⟩ := primeReciprocal_threeY_upper
  let A : ℝ := B / 2 + momentError (3 / 2)
  have hCr : (0 : ℝ) < C := by exact_mod_cast (show 0 < C by omega)
  have h2 : Tendsto (fun Y => 2 * lambda Y) atTop atTop :=
    lambda_tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
  have hbound : Tendsto (fun Y => (6 * Real.exp A) * Real.exp (-(2 * lambda Y)))
      atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp h2).const_mul (6 * Real.exp A)
  apply squeeze_zero' (Eventually.of_forall (outside_error_nonneg C)) ?_ hbound
  filter_upwards [hB, lambda_tendsto.eventually_ge_atTop 0] with Y hBY hlam
  have hx : (8 * (C : ℝ) + 8) * lambda Y ≤ (TameParameters.x0 C Y : ℝ) := by
    simpa only [TameParameters.x0, TameParameters.K, Nat.cast_add,
      Nat.cast_mul, Nat.cast_ofNat] using
      Nat.le_ceil ((TameParameters.K C : ℝ) * lambda Y)
  have hxdiv : 8 * lambda Y ≤ (TameParameters.x0 C Y : ℝ) / C := by
    apply (le_div_iff₀ hCr).mpr
    nlinarith
  have hlog : (1 / 3 : ℝ) ≤ Real.log (3 / 2) := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 3 / 2)
    norm_num at h
    exact h
  have hlog0 : 0 ≤ Real.log (3 / 2) := Real.log_nonneg (by norm_num)
  have hmul1 := mul_le_mul_of_nonneg_left hxdiv hlog0
  have hmul2 := mul_le_mul_of_nonneg_right hlog (show 0 ≤ 8 * lambda Y by positivity)
  have hexp : Real.log (3 / 2) * (-((TameParameters.x0 C Y : ℝ) / C)) +
      (1 / 2 : ℝ) * primeReciprocal (3 * Y) + momentError (3 / 2) ≤ A - 2 * lambda Y := by
    dsimp [A]
    nlinarith
  calc
    outsideError C Y = 6 * Real.exp
        (Real.log (3 / 2) * (-((TameParameters.x0 C Y : ℝ) / C)) +
          (1 / 2 : ℝ) * primeReciprocal (3 * Y) + momentError (3 / 2)) := by
      unfold outsideError
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    _ ≤ 6 * Real.exp (A - 2 * lambda Y) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by norm_num)
    _ = (6 * Real.exp A) * Real.exp (-(2 * lambda Y)) := by
      rw [sub_eq_add_neg, Real.exp_add]
      ring

theorem outside_mean_threshold {f : ℕ → ℕ} (hf : additive f) (C : ℕ)
    (hCpos : 1 ≤ C)
    (hC : ∀ p v : ℕ, p.Prime → 1 ≤ v → f (p ^ v) ≤ C * v)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ Y0 : ℝ, ∀ Y : ℝ, Y0 ≤ Y → ∀ η : ℝ, 0 < η → η ≤ 1 / 4 →
      outsideMean f C Y η ≤ ε := by
  apply eventually_atTop.mp
  filter_upwards [(outside_error_tendsto C hCpos).eventually (ge_mem_nhds hε),
    eventually_ge_atTop (3 : ℝ), eventually_four_Q_le_N,
    TameParameters.eventually_x0_lt_ell C] with Y hεY hY hN hmargin
  intro η hη0 hη1
  exact (outside_mean_le hf C hCpos hC hY hη0 hη1 hN hmargin).trans hεY

theorem outside_mean_tendsto {f : ℕ → ℕ} (hf : additive f) (C : ℕ)
    (hCpos : 1 ≤ C)
    (hC : ∀ p v : ℕ, p.Prime → 1 ≤ v → f (p ^ v) ≤ C * v)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 4) :
    Tendsto (fun Y => outsideMean f C Y η) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall fun Y => outside_mean_nonneg f C Y η)
    ?_ (outside_error_tendsto C hCpos)
  filter_upwards [eventually_ge_atTop (3 : ℝ), eventually_four_Q_le_N,
    TameParameters.eventually_x0_lt_ell C] with Y hY hN hmargin
  exact outside_mean_le hf C hCpos hC hY hη0 hη1 hN hmargin

#print axioms weighted_outside_cell_test_le
#print axioms outside_sources_card_le
#print axioms outside_mean_le
#print axioms outside_error_tendsto
#check @outside_mean_threshold
#print axioms outside_mean_threshold
#print axioms outside_mean_tendsto

end LambertDigits.Additive.Model.TameModel
