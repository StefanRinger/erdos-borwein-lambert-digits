import LambertDigits.Applications.Classical.RemainderQuotient
import LambertDigits.Arithmetic.Model.DivisorDensityPeriodic

/-! # The exact periodic mean of the shift remainders

For fixed positive Q and a, multiplication by Q/g permutes the residue
classes modulo a/g, where g = gcd Q a. The finite geometric sum therefore
gives a limiting mean at most 1/a, independently of Q. This is the joint
mean in both parts of Proposition.
-/

noncomputable section
open Filter Finset
open scoped Topology BigOperators

namespace LambertDigits.Applications.Classical

/-- Multiplication coprime to the modulus permutes the complete finite
sum over residue classes. -/
theorem sum_range_mul_mod_of_coprime {q L : ℕ} (hL : 0 < L)
    (hq : q.Coprime L) (F : ℕ → ℝ) :
    (∑ t ∈ range L, F ((q * t) % L)) = ∑ t ∈ range L, F t := by
  let e : Fin L → Fin L := fun t => ⟨(q * t.val) % L, Nat.mod_lt _ hL⟩
  have he : Function.Injective e := by
    intro s t h
    apply Fin.ext
    have hm : Nat.ModEq L (q * s.val) (q * t.val) := congrArg Fin.val h
    have hc : Nat.ModEq L s.val t.val :=
      Nat.ModEq.cancel_left_of_coprime hq.symm.gcd_eq_one hm
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt s.isLt, Nat.mod_eq_of_lt t.isLt] using hc
  have hb : Function.Bijective e := ⟨he, Finite.surjective_of_injective he⟩
  have hs := hb.sum_comp (fun t : Fin L => F t.val)
  calc
    _ = ∑ t : Fin L, F ((q * t.val) % L) := Finset.sum_range _
    _ = ∑ t : Fin L, F t.val := hs
    _ = _ := (Finset.sum_range F).symm

/-- The smaller actual period a/gcd(Q,a). -/
theorem displacementKernel_reduced_periodic (B Q a : ℕ) :
    Function.Periodic (fun t => displacementKernel B (Q * t) a)
      (a / Nat.gcd Q a) := by
  intro t
  have hd : a ∣ Q * (a / Nat.gcd Q a) := by
    have hm := Nat.mul_dvd_mul_right (Nat.gcd_dvd_left Q a) (a / Nat.gcd Q a)
    simpa only [Nat.mul_div_cancel' (Nat.gcd_dvd_right Q a)] using hm
  simp only [displacementKernel, Nat.mul_add]
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, Nat.add_zero, Nat.mod_mod]

/-- The finite periodic mean mass, including the zero residue class. -/
def displacementMean (B Q a : ℕ) : ℝ :=
  (∑ t ∈ range (a / Nat.gcd Q a), displacementKernel B (Q * t) a) /
    (a / Nat.gcd Q a : ℕ)

@[simp] theorem displacementMean_index_zero (B Q : ℕ) :
    displacementMean B Q 0 = 0 := by
  simp [displacementMean]

theorem displacementMean_nonneg {B : ℕ} (hB : 2 ≤ B) (Q a : ℕ) :
    0 ≤ displacementMean B Q a := by
  apply div_nonneg _ (Nat.cast_nonneg _)
  exact sum_nonneg (fun t _ => displacementKernel_nonneg hB _ _)

/-- The period sum is bounded by the reciprocal geometric gap B^g-1. -/
theorem displacement_period_sum_le {B Q a : ℕ} (hB : 2 ≤ B)
    (hQ : 1 ≤ Q) (ha : 1 ≤ a) :
    (∑ t ∈ range (a / Nat.gcd Q a), displacementKernel B (Q * t) a) ≤
      1 / ((B : ℝ) ^ Nat.gcd Q a - 1) := by
  let g := Nat.gcd Q a
  let L := a / g
  let q := Q / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left a hQ
  have hgA : g ∣ a := Nat.gcd_dvd_right Q a
  have hgQ : g ∣ Q := Nat.gcd_dvd_left Q a
  have hAg : a = g * L := (Nat.mul_div_cancel' hgA).symm
  have hQg : Q = g * q := (Nat.mul_div_cancel' hgQ).symm
  have hL : 0 < L := Nat.div_pos (Nat.le_of_dvd ha hgA) hg
  have hcop : q.Coprime L := Nat.coprime_div_gcd_div_gcd hg
  have hmod (t : ℕ) : (Q * t) % a = g * ((q * t) % L) := by
    rw [hQg, hAg, Nat.mul_assoc, Nat.mul_mod_mul_left]
  have hrewrite :
      (∑ t ∈ range L, displacementKernel B (Q * t) a) =
        ∑ t ∈ range L, (((B : ℝ) ^ g) ^ t - 1) / ((B : ℝ) ^ a - 1) := by
    simp only [displacementKernel, hmod, pow_mul]
    exact sum_range_mul_mod_of_coprime hL hcop
      (fun t => (((B : ℝ) ^ g) ^ t - 1) / ((B : ℝ) ^ a - 1))
  have hD : 0 < (B : ℝ) ^ a - 1 := lambert_denominator_pos hB ha
  have hG : 0 < (B : ℝ) ^ g - 1 := lambert_denominator_pos hB hg
  have hgeom : (∑ t ∈ range L, ((B : ℝ) ^ g) ^ t) *
      ((B : ℝ) ^ g - 1) = (B : ℝ) ^ a - 1 := by
    rw [geom_sum_mul, ← pow_mul, ← hAg]
  change (∑ t ∈ range L, displacementKernel B (Q * t) a) ≤ _
  rw [hrewrite]
  calc
    _ ≤ (∑ t ∈ range L, ((B : ℝ) ^ g) ^ t) / ((B : ℝ) ^ a - 1) := by
      rw [sum_div]
      exact sum_le_sum (fun t _ => div_le_div_of_nonneg_right (by linarith) hD.le)
    _ = 1 / ((B : ℝ) ^ g - 1) := by
      apply (div_eq_div_iff hD.ne' hG.ne').mpr
      simpa only [one_mul] using hgeom

/-- The bound 1/a is independent of the sampled progression Q. -/
theorem displacementMean_le_reciprocal {B Q a : ℕ} (hB : 2 ≤ B)
    (hQ : 1 ≤ Q) (ha : 1 ≤ a) :
    displacementMean B Q a ≤ 1 / (a : ℝ) := by
  let g := Nat.gcd Q a
  let L := a / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left a hQ
  have hL : 0 < L := Nat.div_pos (Nat.le_of_dvd ha (Nat.gcd_dvd_right Q a)) hg
  have hAg : a = g * L := (Nat.mul_div_cancel' (Nat.gcd_dvd_right Q a)).symm
  have hgR : (0 : ℝ) < g := by exact_mod_cast hg
  have hLR : (0 : ℝ) < L := by exact_mod_cast hL
  have hpow : (g : ℝ) ≤ (B : ℝ) ^ g - 1 :=
    LambertDigits.Averages.natCast_le_pow_sub_one hB g
  have hsum := displacement_period_sum_le hB hQ ha
  change (∑ t ∈ range L, displacementKernel B (Q * t) a) / (L : ℝ) ≤ _
  calc
    _ ≤ (1 / ((B : ℝ) ^ g - 1)) / (L : ℝ) :=
      div_le_div_of_nonneg_right hsum hLR.le
    _ ≤ (1 / (g : ℝ)) / (L : ℝ) := by
      apply div_le_div_of_nonneg_right _ hLR.le
      exact one_div_le_one_div_of_le hgR hpow
    _ = 1 / (a : ℝ) := by rw [div_div, hAg, Nat.cast_mul]

/-- Existing periodic-prefix control gives the actual Cesàro limit. -/
theorem periodic_cesaro_succ_tendsto {L : ℕ} (hL : 0 < L)
    (f : ℕ → ℝ) (hp : Function.Periodic f L)
    (hf0 : ∀ n, 0 ≤ f n) (hf1 : ∀ n, f n ≤ 1) :
    Tendsto (fun T : ℕ => (∑ t ∈ range T, f (t + 1)) / (T : ℝ))
      atTop (𝓝 ((∑ t ∈ range L, f t) / (L : ℝ))) := by
  let μ := (∑ t ∈ range L, f t) / (L : ℝ)
  have hbound : Tendsto (fun T : ℕ => (L : ℝ) / T) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul
        (L : ℝ)
  have hdom : ∀ᶠ T : ℕ in atTop,
      |(∑ t ∈ range T, f (t + 1)) / (T : ℝ) - μ| ≤ (L : ℝ) / T := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with T hT
    have hTr : (0 : ℝ) < T := by exact_mod_cast hT
    have he := LambertDigits.Arithmetic.Model.periodic_prefix_error hL f hp hf0 hf1 T
    rw [LambertDigits.Arithmetic.Model.sum_Icc_one_eq_range_add_one] at he
    change |(∑ t ∈ range T, f (t + 1)) - (T : ℝ) * μ| ≤ (L : ℝ) at he
    have hid : (∑ t ∈ range T, f (t + 1)) / (T : ℝ) - μ =
        ((∑ t ∈ range T, f (t + 1)) - (T : ℝ) * μ) / T := by
      field_simp [hTr.ne']
    rw [hid, abs_div, abs_of_pos hTr]
    exact div_le_div_of_nonneg_right he hTr.le
  have hz := squeeze_zero'
    (Eventually.of_forall (fun T => abs_nonneg
      ((∑ t ∈ range T, f (t + 1)) / (T : ℝ) - μ))) hdom hbound
  apply tendsto_iff_dist_tendsto_zero.mpr
  simpa only [Real.dist_eq] using hz

theorem displacementKernel_cesaro_succ {B Q a : ℕ} (hB : 2 ≤ B)
    (hQ : 1 ≤ Q) (ha : 1 ≤ a) :
    Tendsto (fun T : ℕ =>
      (∑ t ∈ range T, displacementKernel B (Q * (t + 1)) a) / (T : ℝ))
      atTop (𝓝 (displacementMean B Q a)) := by
  have hg : 0 < Nat.gcd Q a := Nat.gcd_pos_of_pos_left a hQ
  have hL : 0 < a / Nat.gcd Q a :=
    Nat.div_pos (Nat.le_of_dvd ha (Nat.gcd_dvd_right Q a)) hg
  exact periodic_cesaro_succ_tendsto hL _
    (displacementKernel_reduced_periodic B Q a)
    (fun t => displacementKernel_nonneg hB _ _)
    (fun t => displacementKernel_le_one hB _ _)

/-- The unused index zero is included for dominated summation in a. -/
theorem displacementMean_le_reciprocal_all {B Q : ℕ} (hB : 2 ≤ B)
    (hQ : 1 ≤ Q) (a : ℕ) :
    displacementMean B Q a ≤ 1 / (a : ℝ) := by
  by_cases ha : a = 0
  · simp [ha]
  · exact displacementMean_le_reciprocal hB hQ (Nat.one_le_iff_ne_zero.mpr ha)

theorem displacementKernel_cesaro_succ_all {B Q : ℕ} (hB : 2 ≤ B)
    (hQ : 1 ≤ Q) (a : ℕ) :
    Tendsto (fun T : ℕ =>
      (∑ t ∈ range T, displacementKernel B (Q * (t + 1)) a) / (T : ℝ))
      atTop (𝓝 (displacementMean B Q a)) := by
  by_cases ha : a = 0
  · simpa only [ha, displacementKernel_index_zero, sum_const_zero, zero_div,
      displacementMean_index_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  · exact displacementKernel_cesaro_succ hB hQ (Nat.one_le_iff_ne_zero.mpr ha)

end LambertDigits.Applications.Classical
