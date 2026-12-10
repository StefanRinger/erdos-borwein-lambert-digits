import LambertDigits.Applications.Classical.Averaging

/-! # Proposition: from the joint mean to short intervals

The passage from initial means to multiplicative intervals is proved
explicitly. Mere positive density of good times would not suffice for the
claimed bound at every sufficiently large position.
-/

noncomputable section
open Filter Finset
open scoped BigOperators Topology Classical

namespace LambertDigits.Applications.Classical

/-- A Cesàro limit controls every fixed positive dilation of the prefix. -/
theorem tendsto_scaled_prefix {f : ℕ → ℝ} {L a : ℝ}
    (hf : Tendsto (fun n : ℕ => (∑ t ∈ range n, f t) / (n : ℝ)) atTop (𝓝 L))
    (ha : 0 < a) :
    Tendsto (fun h : ℕ => (∑ t ∈ range ⌊a * (h : ℝ)⌋₊, f t) / (h : ℝ))
      atTop (𝓝 (L * a)) := by
  have hfloor := tendsto_nat_floor_mul_atTop a ha
  have hratio := (tendsto_nat_floor_mul_div_atTop ha.le).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hprod := (hf.comp hfloor).mul hratio
  apply hprod.congr'
  filter_upwards [hfloor.eventually (eventually_ge_atTop (1 : ℕ))] with h hh
  have hn : (⌊a * (h : ℝ)⌋₊ : ℝ) ≠ 0 := by exact_mod_cast (by omega : ⌊a * (h : ℝ)⌋₊ ≠ 0)
  exact div_mul_div_cancel₀ hn

/-- Differences of prefix limits force a small term in each sufficiently
large fixed multiplicative interval. No positivity of f is needed. -/
theorem eventually_exists_small_in_scaled_interval {f : ℕ → ℝ} {L C a b : ℝ}
    (hf : Tendsto (fun n : ℕ => (∑ t ∈ range n, f t) / (n : ℝ)) atTop (𝓝 L))
    (hLC : L < C) (ha : 0 < a) (hab : a < b) :
    ∀ᶠ h : ℕ in atTop, ∃ t ∈ Ico ⌊a * (h : ℝ)⌋₊ ⌊b * (h : ℝ)⌋₊, f t < C := by
  have hb : 0 < b := ha.trans hab
  have hpa := tendsto_scaled_prefix hf ha
  have hpb := tendsto_scaled_prefix hf hb
  have hra := (tendsto_nat_floor_mul_div_atTop ha.le).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hrb := (tendsto_nat_floor_mul_div_atTop hb.le).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hlim := (hpb.sub hpa).sub ((hrb.sub hra).const_mul C)
  have hneg : L * b - L * a - C * (b - a) < 0 := by
    nlinarith [mul_pos (sub_pos.mpr hLC) (sub_pos.mpr hab)]
  have hsmall := hlim.eventually (gt_mem_nhds hneg)
  filter_upwards [hsmall, eventually_ge_atTop (1 : ℕ)] with h hh hhpos
  have hhr : (0 : ℝ) < h := by exact_mod_cast hhpos
  let lo := ⌊a * (h : ℝ)⌋₊
  let hi := ⌊b * (h : ℝ)⌋₊
  have hlohi : lo ≤ hi := Nat.floor_mono
    (mul_le_mul_of_nonneg_right hab.le (Nat.cast_nonneg h))
  have hid :
      ((∑ t ∈ range hi, f t) / (h : ℝ) - (∑ t ∈ range lo, f t) / (h : ℝ)) -
          C * ((hi : ℝ) / h - (lo : ℝ) / h) =
        ((∑ t ∈ range hi, f t) - (∑ t ∈ range lo, f t) -
          C * ((hi : ℝ) - lo)) / h := by ring
  change ((∑ t ∈ range hi, f t) / (h : ℝ) - (∑ t ∈ range lo, f t) / (h : ℝ)) -
      C * ((hi : ℝ) / h - (lo : ℝ) / h) < 0 at hh
  rw [hid] at hh
  have hnum := (div_lt_iff₀ hhr).mp hh
  have hsum : (∑ t ∈ Ico lo hi, f t) < ∑ _t ∈ Ico lo hi, C := by
    rw [sum_Ico_eq_sub f hlohi]
    simp only [sum_const, nsmul_eq_mul, Nat.card_Ico]
    rw [Nat.cast_sub hlohi]
    nlinarith
  obtain ⟨t, ht, htf⟩ := exists_lt_of_sum_lt hsum
  exact ⟨t, ht, htf⟩

/-- The paper's interval h ≤ N ≤ (1+δ)h, with N a multiple of Q. -/
theorem eventually_small_majorant_multiple {B Q : ℕ} (hQ : 1 ≤ Q)
    (c : ℕ → ℤ) {L C δ : ℝ} (hδ : 0 < δ) (hLC : L < C)
    (hf : Tendsto (fun T : ℕ =>
      (∑ t ∈ range T, thinMajorant B c (Q * (t + 1))) / (T : ℝ)) atTop (𝓝 L)) :
    ∀ᶠ h : ℕ in atTop, ∃ N : ℕ, h ≤ N ∧
      (N : ℝ) ≤ (1 + δ) * (h : ℝ) ∧ thinMajorant B c N < C := by
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  let a : ℝ := 1 / Q
  let b : ℝ := (1 + δ) / Q
  have ha : 0 < a := by dsimp [a]; positivity
  have hab : a < b := by
    dsimp [a, b]
    exact (div_lt_div_iff_of_pos_right hQr).mpr (by linarith)
  have h := eventually_exists_small_in_scaled_interval hf hLC ha hab
  filter_upwards [h] with h ht
  obtain ⟨t, ht, hsmall⟩ := ht
  have htl := (mem_Ico.mp ht).1
  have htu := (mem_Ico.mp ht).2
  refine ⟨Q * (t + 1), ?_, ?_, hsmall⟩
  · have hfloor := Nat.lt_floor_add_one (a * (h : ℝ))
    have htlr : (⌊a * (h : ℝ)⌋₊ : ℝ) ≤ t := by exact_mod_cast htl
    have hdiv : (h : ℝ) / Q < (t : ℝ) + 1 := by
      dsimp [a] at hfloor htlr
      rw [one_div_mul_eq_div] at hfloor htlr
      linarith
    have hh := (div_lt_iff₀ hQr).mp hdiv
    have hh' : (h : ℝ) < (Q * (t + 1) : ℕ) := by push_cast; nlinarith
    exact (by exact_mod_cast hh' : h < Q * (t + 1)).le
  · have htNat : t + 1 ≤ ⌊b * (h : ℝ)⌋₊ := by omega
    have htR : ((t + 1 : ℕ) : ℝ) ≤ b * (h : ℝ) :=
      (by exact_mod_cast htNat : ((t + 1 : ℕ) : ℝ) ≤ (⌊b * (h : ℝ)⌋₊ : ℝ)).trans
        (Nat.floor_le (mul_nonneg (ha.trans hab).le (Nat.cast_nonneg h)))
    calc
      ((Q * (t + 1) : ℕ) : ℝ) = (Q : ℝ) * (t + 1 : ℕ) := by push_cast; rfl
      _ ≤ (Q : ℝ) * (b * (h : ℝ)) := mul_le_mul_of_nonneg_left htR hQr.le
      _ = (1 + δ) * (h : ℝ) := by dsimp [b]; field_simp

/-- Subtracting the same integer displacement exposes a positive
distance from every B-adic approximation of shorter denominator. -/
theorem badic_scaled_error_lower {B h N : ℕ} (hB : 2 ≤ B) (hhN : h ≤ N)
    {c : ℕ → ℤ} (hc : IsThin c) (p : ℤ)
    (hsmall : thinMajorant B c N <
      LambertDigits.Averages.circDist (lambertSeries B c) 0 / 2) :
    LambertDigits.Averages.circDist (lambertSeries B c) 0 / 2 <
      (B : ℝ) ^ N * |lambertSeries B c - (p : ℝ) / (B : ℝ) ^ h| := by
  let x := lambertSeries B c
  obtain ⟨z, hz⟩ := thin_displacement_integer hB hc N
  let k : ℤ := (B : ℤ) ^ (N - h) * p
  have hB0 : (0 : ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  have hscale : (B : ℝ) ^ N * ((p : ℝ) / (B : ℝ) ^ h) = (k : ℝ) := by
    have hN : N = (N - h) + h := (Nat.sub_add_cancel hhN).symm
    rw [hN, pow_add]
    dsimp [k]
    push_cast
    field_simp
  have hid : x - ((k - z : ℤ) : ℝ) =
      (B : ℝ) ^ N * (x - (p : ℝ) / (B : ℝ) ^ h) - thinDisplacement B c N := by
    dsimp [x] at *
    push_cast
    nlinarith [hscale]
  have hdist : LambertDigits.Averages.circDist x 0 ≤
      (B : ℝ) ^ N * |x - (p : ℝ) / (B : ℝ) ^ h| + |thinDisplacement B c N| := by
    calc
      _ ≤ |x - ((k - z : ℤ) : ℝ)| := by
        simpa only [sub_zero] using LambertDigits.Averages.circDist_le_abs_sub_int x 0 (k - z)
      _ = |(B : ℝ) ^ N * (x - (p : ℝ) / (B : ℝ) ^ h) - thinDisplacement B c N| := by rw [hid]
      _ ≤ |(B : ℝ) ^ N * (x - (p : ℝ) / (B : ℝ) ^ h)| + |thinDisplacement B c N| := abs_sub _ _
      _ = _ := by rw [abs_mul, abs_of_pos (pow_pos hB0 N)]
  have hD := abs_thinDisplacement_le hB hc N
  dsimp [x] at hdist
  linarith

/-- Proposition, the strict estimate for every sufficiently large h.
-/
theorem proposition_9_7_i {B : ℕ} (hB : 2 ≤ B) (c : ℕ → ℤ) (hc : IsThin c)
    (hx : ∀ z : ℤ, lambertSeries B c ≠ (z : ℝ)) :
    BadicApproximationBound B (lambertSeries B c) := by
  intro η hη
  let d := LambertDigits.Averages.circDist (lambertSeries B c) 0
  have hd : 0 < d := by
    dsimp [d, LambertDigits.Averages.circDist]
    simp only [sub_zero]
    exact abs_pos.mpr (sub_ne_zero.mpr (hx (round (lambertSeries B c))))
  have hsmall : ∀ᶠ k : ℕ in atTop,
      thinTailMass c k < d / 4 :=
    (thinTailMass_tendsto hc).eventually
      (gt_mem_nhds (by positivity : (0 : ℝ) < d / 4))
  obtain ⟨k, hk⟩ := hsmall.exists
  let Q := k.factorial
  have hQ : 1 ≤ Q := Nat.factorial_pos k
  have hdiv : ∀ a : ℕ, 1 ≤ a → a ≤ k → a ∣ Q :=
    fun a ha hak => Nat.dvd_factorial ha hak
  obtain ⟨L, hL0, hL, hlim⟩ := thin_majorant_tail_cesaro hB hQ hc hdiv
  have hLC : L < d / 2 := by linarith
  have hgood := eventually_small_majorant_multiple hQ c
    (by positivity : 0 < η / 2) hLC hlim
  have hBr : (1 : ℝ) < B := by exact_mod_cast (show 1 < B by omega)
  have hB0 : (0 : ℝ) < B := zero_lt_one.trans hBr
  have harg : Tendsto (fun h : ℕ => -(η / 2) * (h : ℝ)) atTop atBot :=
    (tendsto_const_mul_atBot_of_neg (by linarith : -(η / 2) < 0)).mpr
      tendsto_natCast_atTop_atTop
  have hdecay := (tendsto_rpow_atBot_of_base_gt_one (B : ℝ) hBr).comp harg
  have hdecaySmall : ∀ᶠ h : ℕ in atTop,
      (B : ℝ) ^ (-(η / 2) * (h : ℝ)) < d / 2 :=
    hdecay.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < d / 2))
  obtain ⟨h₀, hh₀⟩ := eventually_atTop.mp (hgood.and hdecaySmall)
  refine ⟨max h₀ 1, le_max_right _ _, ?_⟩
  intro h hh p
  obtain ⟨⟨N, hhN, hNupper, hNsmall⟩, hdec⟩ := hh₀ h ((le_max_left _ _).trans hh)
  have hlower := badic_scaled_error_lower hB hhN hc p hNsmall
  have hpN : (B : ℝ) ^ N ≤ (B : ℝ) ^ ((1 + η / 2) * (h : ℝ)) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hBr.le hNupper
  have hproduct : (B : ℝ) ^ (-(1 + η) * (h : ℝ)) * (B : ℝ) ^ N < d / 2 := by
    calc
      _ ≤ (B : ℝ) ^ (-(1 + η) * (h : ℝ)) *
          (B : ℝ) ^ ((1 + η / 2) * (h : ℝ)) :=
        mul_le_mul_of_nonneg_left hpN (Real.rpow_nonneg hB0.le _)
      _ = (B : ℝ) ^ (-(η / 2) * (h : ℝ)) := by
        rw [← Real.rpow_add hB0]
        congr 1
        ring
      _ < _ := hdec
  apply (mul_lt_mul_iff_right₀ (pow_pos hB0 N)).mp
  simpa only [mul_comm] using hproduct.trans hlower

#check @proposition_9_7_i
#print axioms proposition_9_7_i
#print axioms eventually_exists_small_in_scaled_interval

end LambertDigits.Applications.Classical
