import LambertDigits.Digits.Laws.Assumptions

/-! # Removing the dilation average

The two sided half of paper Lemma (`lem:inc-descaling`).
All scales are real; interval endpoints are represented exactly
by natural floors. The endpoint constant is explicitly visible.
-/

open Finset Filter
open scoped Topology

namespace LambertDigits.Digits.Laws

noncomputable section

/-- A complex prefix with exactly the positive sources up to the real endpoint. -/
def complexScalePrefix (a : ℕ → ℂ) (x : ℝ) : ℂ :=
  ∑ n ∈ Icc 1 ⌊x⌋₊, a n

theorem complexScalePrefix_sub_eq (a : ℕ → ℂ) {u v : ℝ} (huv : u ≤ v) :
    complexScalePrefix a v - complexScalePrefix a u =
      ∑ n ∈ Ioc ⌊u⌋₊ ⌊v⌋₊, a n := by
  have hsum := sum_Ioc_consecutive a (Nat.zero_le ⌊u⌋₊) (Nat.floor_mono huv)
  have hIoc (N : ℕ) : Ioc 0 N = Icc 1 N := by ext n; simp; omega
  rw [hIoc, hIoc] at hsum
  unfold complexScalePrefix
  exact sub_eq_iff_eq_add.mpr (hsum.symm.trans (add_comm _ _))

theorem norm_complexScalePrefix_le (a : ℕ → ℂ) (ha : ∀ n, ‖a n‖ ≤ 1)
    {x : ℝ} (hx : 0 ≤ x) : ‖complexScalePrefix a x‖ ≤ x := by
  calc
    _ ≤ ∑ n ∈ Icc 1 ⌊x⌋₊, ‖a n‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ Icc 1 ⌊x⌋₊, (1 : ℝ) := sum_le_sum (fun n _ => ha n)
    _ = (⌊x⌋₊ : ℝ) := by simp
    _ ≤ x := Nat.floor_le hx

/-- One endpoint costs at most one, with no integrality assumption on u or v. -/
theorem norm_complexScalePrefix_sub_le (a : ℕ → ℂ) (ha : ∀ n, ‖a n‖ ≤ 1)
    {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    ‖complexScalePrefix a v - complexScalePrefix a u‖ ≤ v-u+1 := by
  rw [complexScalePrefix_sub_eq a huv]
  calc
    _ ≤ ∑ n ∈ Ioc ⌊u⌋₊ ⌊v⌋₊, ‖a n‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ Ioc ⌊u⌋₊ ⌊v⌋₊, (1 : ℝ) := sum_le_sum (fun n _ => ha n)
    _ = (⌊v⌋₊ : ℝ) - (⌊u⌋₊ : ℝ) := by
      simp only [sum_const, nsmul_eq_mul, mul_one, Nat.card_Ioc]
      exact Nat.cast_sub (Nat.floor_mono huv)
    _ ≤ v-u+1 := by
      have h1 := Nat.floor_le (hu.trans huv)
      have h2 := Nat.lt_floor_add_one u
      linarith

theorem scaleMean_eq_complexPrefix (a : ℕ → ℂ) {x : ℝ} (hx : 0 ≤ x) :
    scaleMean a x = (complexScalePrefix a (2*x) - complexScalePrefix a x)/(x : ℂ) := by
  rw [complexScalePrefix_sub_eq a (by linarith : x ≤ 2*x)]
  rfl

/-- The unnormalized dyadic interval has norm at most `2*x`. -/
theorem norm_complexScaleInterval_le (a : ℕ → ℂ) (ha : ∀ n, ‖a n‖ ≤ 1)
    {x : ℝ} (hx : 0 ≤ x) :
    ‖complexScalePrefix a (2*x) - complexScalePrefix a x‖ ≤ 2*x := by
  rw [complexScalePrefix_sub_eq a (by linarith : x ≤ 2*x)]
  calc
    _ ≤ ∑ n ∈ Ioc ⌊x⌋₊ ⌊2*x⌋₊, ‖a n‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ Ioc ⌊x⌋₊ ⌊2*x⌋₊, (1 : ℝ) := sum_le_sum (fun n _ => ha n)
    _ = ((⌊2*x⌋₊ - ⌊x⌋₊ : ℕ) : ℝ) := by simp
    _ ≤ (⌊2*x⌋₊ : ℝ) := by exact_mod_cast Nat.sub_le ⌊2*x⌋₊ ⌊x⌋₊
    _ ≤ 2*x := Nat.floor_le (by positivity)

/-- Explicit endpoint and normalization comparison for arbitrary real scales. -/
theorem norm_scaleMean_sub_le (a : ℕ → ℂ) (ha : ∀ n, ‖a n‖ ≤ 1)
    {Y U : ℝ} (hY : 0 < Y) (hYU : Y ≤ U) :
    ‖scaleMean a U - scaleMean a Y‖ ≤ (5*(U-Y)+2)/U := by
  have hU : 0 < U := hY.trans_le hYU
  let A : ℂ := complexScalePrefix a (2*U) - complexScalePrefix a U
  let B : ℂ := complexScalePrefix a (2*Y) - complexScalePrefix a Y
  have hAB : ‖A-B‖ ≤ 3*(U-Y)+2 := by
    have heq : A-B = (complexScalePrefix a (2*U) - complexScalePrefix a (2*Y)) -
        (complexScalePrefix a U - complexScalePrefix a Y) := by dsimp [A, B]; abel
    rw [heq]
    have h1 := norm_complexScalePrefix_sub_le a ha
      (by positivity : 0 ≤ 2*Y) (by linarith : 2*Y ≤ 2*U)
    have h2 := norm_complexScalePrefix_sub_le a ha hY.le hYU
    exact (norm_sub_le _ _).trans (by linarith)
  have hB : ‖B‖ ≤ 2*Y := norm_complexScaleInterval_le a ha hY.le
  have heq : scaleMean a U - scaleMean a Y =
      (A-B)/(U : ℂ) + B * (((1/U : ℝ) - 1/Y : ℝ) : ℂ) := by
    rw [scaleMean_eq_complexPrefix a hU.le, scaleMean_eq_complexPrefix a hY.le]
    dsimp [A, B]
    push_cast
    ring
  have hnorm : ‖(((1/U : ℝ) - 1/Y : ℝ) : ℂ)‖ = (U-Y)/(U*Y) := by
    rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonpos (by exact sub_nonpos.mpr (one_div_le_one_div_of_le hY hYU))]
    field_simp
    ring
  rw [heq]
  calc
    _ ≤ ‖(A-B)/(U : ℂ)‖ + ‖B * (((1/U : ℝ) - 1/Y : ℝ) : ℂ)‖ := norm_add_le _ _
    _ = ‖A-B‖/U + ‖B‖*((U-Y)/(U*Y)) := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hU, norm_mul, hnorm]
    _ ≤ (3*(U-Y)+2)/U + (2*Y)*((U-Y)/(U*Y)) := by
      exact add_le_add (div_le_div_of_nonneg_right hAB hU.le)
        (mul_le_mul_of_nonneg_right hB (by positivity))
    _ = (5*(U-Y)+2)/U := by field_simp; ring

/-- Exactly the integer dilations `D/2 < d ≤ D` of Lemma.
-/
def halfDilations (D : ℕ) : Finset ℕ := Ioc (D/2) D

/-- The dilation interval is restricted before its average is taken. -/
def nearDilations (η : ℝ) (D : ℕ) : Finset ℕ := Ioc ⌊(1-η)*(D : ℝ)⌋₊ D

theorem mem_halfDilations {D d : ℕ} :
    d ∈ halfDilations D ↔ (D : ℝ)/2 < (d : ℝ) ∧ d ≤ D := by
  rw [halfDilations, mem_Ioc, Nat.div_lt_iff_lt_mul (by decide : 0 < 2),
    div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by exact_mod_cast h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by exact_mod_cast h1, h2⟩

theorem mem_nearDilations {η : ℝ} (hη : η ≤ 1) {D d : ℕ} :
    d ∈ nearDilations η D ↔ (1-η)*(D : ℝ) < (d : ℝ) ∧ d ≤ D := by
  rw [nearDilations, mem_Ioc, Nat.floor_lt (by positivity : 0 ≤ (1-η)*(D : ℝ))]

theorem nearDilations_subset_half {η : ℝ} (hη : η ≤ 1/2) (D : ℕ) :
    nearDilations η D ⊆ halfDilations D := by
  intro d hd
  have h := (mem_nearDilations (by linarith : η ≤ 1)).mp hd
  apply mem_halfDilations.mpr
  refine ⟨?_, h.2⟩
  have hD : 0 ≤ (D : ℝ) := Nat.cast_nonneg D
  have hh : (D : ℝ)/2 ≤ (1-η)*(D : ℝ) := by nlinarith
  exact hh.trans_lt h.1

theorem card_nearDilations_ge {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (D : ℕ) :
    η*(D : ℝ) ≤ ((nearDilations η D).card : ℝ) := by
  have ht : 0 ≤ (1-η)*(D : ℝ) := by positivity
  have hle : (1-η)*(D : ℝ) ≤ (D : ℝ) := by nlinarith [show (0 : ℝ) ≤ D from Nat.cast_nonneg D]
  have hf : ⌊(1-η)*(D : ℝ)⌋₊ ≤ D := Nat.floor_le_of_le hle
  rw [nearDilations, Nat.card_Ioc, Nat.cast_sub hf]
  have hfloor := Nat.floor_le ht
  nlinarith

theorem card_halfDilations_le (D : ℕ) : (halfDilations D).card ≤ D := by
  simp only [halfDilations, Nat.card_Ioc]
  exact Nat.sub_le _ _

theorem card_halfDilations_pos {D : ℕ} (hD : 0 < D) : 0 < (halfDilations D).card := by
  simp only [halfDilations, Nat.card_Ioc]
  have h := Nat.div_lt_self hD (by decide : 1 < 2)
  omega

/-- The paper's exact mean absolute dilation error, normalized by its cardinality. -/
def dilationDistance (a : ℕ → ℂ) (b : ℂ) (D : ℕ) (Y : ℝ) : ℝ :=
  (∑ d ∈ halfDilations D, ‖scaleMean a ((D : ℝ)*Y/(d : ℝ)) - b‖) /
    ((halfDilations D).card : ℝ)

theorem dilationDistance_nonneg (a : ℕ → ℂ) (b : ℂ) (D : ℕ) (Y : ℝ) :
    0 ≤ dilationDistance a b D Y := by
  exact div_nonneg (sum_nonneg (fun _ _ => norm_nonneg _)) (Nat.cast_nonneg _)

/-- Every dilation in the restricted interval has the same explicit endpoint error. -/
theorem norm_scaleMean_dilated_sub_le (a : ℕ → ℂ) (ha : ∀ n, ‖a n‖ ≤ 1)
    {η Y : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (hY : 0 < Y)
    {D d : ℕ} (hD : 0 < D) (hd : d ∈ nearDilations η D) :
    ‖scaleMean a ((D : ℝ)*Y/(d : ℝ)) - scaleMean a Y‖ ≤ 5*η+2/Y := by
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have hd' := (mem_nearDilations hη1.le).mp hd
  have hdr : (0 : ℝ) < d := lt_trans (mul_pos (by linarith) hDr) hd'.1
  have hdD : (d : ℝ) ≤ D := by exact_mod_cast hd'.2
  let U : ℝ := (D : ℝ)*Y/(d : ℝ)
  have hYU : Y ≤ U := by
    apply (le_div_iff₀ hdr).mpr
    nlinarith
  have hU : 0 < U := hY.trans_le hYU
  have hnear : (1-η)*U ≤ Y := by
    apply (mul_le_mul_iff_right₀ hDr).mp
    calc
      (D : ℝ)*((1-η)*U) = ((1-η)*(D : ℝ))*U := by ring
      _ ≤ (d : ℝ)*U := mul_le_mul_of_nonneg_right hd'.1.le hU.le
      _ = (D : ℝ)*Y := by dsimp [U]; field_simp
  calc
    _ ≤ (5*(U-Y)+2)/U := norm_scaleMean_sub_le a ha hY hYU
    _ ≤ (5*(η*U)+2)/U := div_le_div_of_nonneg_right (by linarith) hU.le
    _ = 5*η+2/U := by field_simp
    _ ≤ 5*η+2/Y := add_le_add le_rfl
      (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) hY hYU)

/-- Finite form of removing a dilation mean. The scale limit can be taken with η fixed. -/
theorem scaleMean_dilationDistance_bound (a : ℕ → ℂ) (ha : ∀ n, ‖a n‖ ≤ 1)
    (b : ℂ) {η Y : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1/2) (hY : 0 < Y)
    {D : ℕ} (hD : 0 < D) :
    ‖scaleMean a Y-b‖ ≤ 5*η+2/Y+dilationDistance a b D Y/η := by
  let E : ℝ := 5*η+2/Y
  let F : ℕ → ℝ := fun d => ‖scaleMean a ((D : ℝ)*Y/(d : ℝ))-b‖
  have hA := dilationDistance_nonneg a b D Y
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have hcard := card_nearDilations_ge hη0.le (by linarith : η ≤ 1) D
  have hM : (0 : ℝ) < (halfDilations D).card := by
    exact_mod_cast card_halfDilations_pos hD
  have htotal : (∑ d ∈ halfDilations D, F d) =
      ((halfDilations D).card : ℝ)*dilationDistance a b D Y := by
    dsimp [F, dilationDistance]
    field_simp
  have htotal_le : (∑ d ∈ halfDilations D, F d) ≤ (D : ℝ)*dilationDistance a b D Y := by
    rw [htotal]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_halfDilations_le D) hA
  have hpoint (d : ℕ) (hd : d ∈ nearDilations η D) :
      ‖scaleMean a Y-b‖ ≤ F d+E := by
    have hb := norm_scaleMean_dilated_sub_le a ha hη0 (by linarith : η < 1) hY hD hd
    rw [norm_sub_rev] at hb
    calc
      _ = ‖(scaleMean a Y-scaleMean a ((D : ℝ)*Y/(d : ℝ))) +
          (scaleMean a ((D : ℝ)*Y/(d : ℝ))-b)‖ := by congr 1; abel
      _ ≤ ‖scaleMean a Y-scaleMean a ((D : ℝ)*Y/(d : ℝ))‖ + F d := norm_add_le _ _
      _ ≤ E+F d := add_le_add hb le_rfl
      _ = F d+E := add_comm _ _
  have hsum := sum_le_sum hpoint
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul] at hsum
  have hsubsum : (∑ d ∈ nearDilations η D, F d) ≤ ∑ d ∈ halfDilations D, F d :=
    sum_le_sum_of_subset_of_nonneg (nearDilations_subset_half hη1 D)
      (fun _ _ _ => norm_nonneg _)
  by_cases hsmall : ‖scaleMean a Y-b‖ ≤ E
  · exact hsmall.trans (le_add_of_nonneg_right (div_nonneg hA hη0.le))
  have hdelta : 0 ≤ ‖scaleMean a Y-b‖ - E := by linarith
  have hmul := mul_le_mul_of_nonneg_right hcard hdelta
  have hmain : η*(D : ℝ)*(‖scaleMean a Y-b‖-E) ≤
      (D : ℝ)*dilationDistance a b D Y := by nlinarith
  have hcancel : η*(‖scaleMean a Y-b‖-E) ≤ dilationDistance a b D Y := by
    apply (mul_le_mul_iff_right₀ hDr).mp
    nlinarith [hmain]
  have hlast : ‖scaleMean a Y-b‖-E ≤ dilationDistance a b D Y/η := by
    apply (le_div_iff₀ hη0).mpr
    nlinarith [hcancel]
  dsimp [E] at hlast
  linarith

/-- Paper Lemma, two-sided assertion, on exactly the specified real scale set.
No measurability or density of this set is needed for the conclusion.
-/
theorem scaleMean_tendsto_of_dilationDistance (a : ℕ → ℂ) (ha : ∀ n, ‖a n‖ ≤ 1)
    (D : ℝ → ℕ) (𝒵 : Set ℝ) (b : ℂ)
    (hD : Tendsto D (atTop ⊓ 𝓟 𝒵) atTop)
    (hmean : Tendsto (fun Y => dilationDistance a b (D Y) Y)
      (atTop ⊓ 𝓟 𝒵) (𝓝 0)) :
    Tendsto (scaleMean a) (atTop ⊓ 𝓟 𝒵) (𝓝 b) := by
  have hYlim : Tendsto (fun Y : ℝ => Y) (atTop ⊓ 𝓟 𝒵) atTop :=
    tendsto_id.mono_left inf_le_left
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let η : ℝ := min (1/4) (ε/20)
  have hη0 : 0 < η := lt_min (by norm_num) (by positivity)
  have hη1 : η ≤ 1/2 := (min_le_left _ _).trans (by norm_num)
  have hηε : 5*η ≤ ε/4 := by have := min_le_right (1/4 : ℝ) (ε/20); dsimp [η]; linarith
  have htail : Tendsto (fun Y : ℝ => 2/Y+dilationDistance a b (D Y) Y/η)
      (atTop ⊓ 𝓟 𝒵) (𝓝 0) := by
    simpa only [Pi.inv_apply, ← div_eq_mul_inv, mul_zero, zero_div, add_zero] using
      (hYlim.inv_tendsto_atTop.const_mul (2 : ℝ)).add (hmean.div_const η)
  filter_upwards [hD.eventually (eventually_ge_atTop (1 : ℕ)),
    hYlim.eventually (eventually_gt_atTop (0 : ℝ)),
    htail.eventually_lt_const (by positivity : (0 : ℝ) < ε/2)] with Y hDY hY htailY
  rw [dist_eq_norm]
  have hb := scaleMean_dilationDistance_bound a ha b hη0 hη1 hY (by omega : 0 < D Y)
  linarith

end
end LambertDigits.Digits.Laws
