import LambertDigits.Applications.Classical.Averaging
import Mathlib.Data.Fintype.Pigeonhole

/-! # The thin perturbation step in Corollary

The existing Lambert orbit error is used unchanged. Its constant four
produces the universal limiting constant sixteen here; this does not change
the corollary's irrationality statement. The full coefficient at one is
explicitly separated out.
-/

noncomputable section
open Filter Finset
open scoped BigOperators Topology Classical

namespace LambertDigits.Applications.Classical

/-- Exact adapter from the full Lambert series to the existing convention. -/
theorem lambertSeries_eq_one_add_lambert {B : ℕ} (hB : 2 ≤ B)
    {c : ℕ → ℤ} (hc : IsThin c) :
    lambertSeries B c = (c 1 : ℝ) / ((B : ℝ) - 1) + LambertDigits.Averages.lambert B c := by
  rw [lambertSeries, (summable_lambertSeries hB hc).tsum_eq_add_tsum_ite 1]
  simp only [pow_one]
  congr 1
  unfold LambertDigits.Averages.lambert
  apply tsum_congr
  intro a
  by_cases ha0 : a = 0
  · simp [ha0, LambertDigits.Averages.lambertTerm]
  · by_cases ha1 : a = 1
    · simp [ha1, LambertDigits.Averages.lambertTerm]
    · simp [LambertDigits.Averages.lambertTerm, ha1, show 2 ≤ a by omega]

theorem lambertSeries_two_eq_one_add_lambert {c : ℕ → ℤ} (hc : IsThin c) :
    lambertSeries 2 c = (c 1 : ℝ) + LambertDigits.Averages.lambert 2 c := by
  have h := lambertSeries_eq_one_add_lambert (by decide : 2 ≤ 2) hc
  norm_num at h
  exact h

/-- The existing finite Lambert prefix has an actual rational value. -/
theorem exists_rat_lambertTrunc {B : ℕ} (hB : 2 ≤ B) (c : ℕ → ℤ) (H : ℕ) :
    ∃ r : ℚ, (r : ℝ) = LambertDigits.Averages.lambertTrunc B c H := by
  obtain ⟨z, hz⟩ := LambertDigits.Averages.truncDen_mul_lambertTrunc hB c H
  have hD : (LambertDigits.Averages.truncDen B H : ℝ) ≠ 0 := by
    exact_mod_cast (LambertDigits.Averages.truncDen_pos hB H).ne'
  refine ⟨(z : ℚ) / (LambertDigits.Averages.truncDen B H : ℚ), ?_⟩
  push_cast
  apply (div_eq_iff hD).mpr
  simpa only [mul_comm] using hz.symm

/-- Pigeonhole on the actual finite residue orbit proves eventual periodicity.
No coprimality of the rational denominator and the base is assumed. -/
theorem rational_powerOrbit_return_period (B : ℕ) (r : ℚ) :
    ∃ q : ℕ, 0 < q ∧ ∃ m₀ : ℕ,
      ∀ s : ℕ, q ∣ s → ∀ m : ℕ, m₀ ≤ m →
        ∃ z : ℤ, (B : ℝ) ^ (m + s) * (r : ℝ) - (B : ℝ) ^ m * (r : ℝ) = z := by
  let : NeZero r.den := ⟨r.den_ne_zero⟩
  obtain ⟨i, j, hij, hpow⟩ : ∃ i j : ℕ, i < j ∧
      (B : ZMod r.den) ^ i = (B : ZMod r.den) ^ j := by
    obtain ⟨i, j, hij, hpow⟩ := Finite.exists_ne_map_eq_of_infinite
      (fun n : ℕ => (B : ZMod r.den) ^ n)
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact ⟨i, j, hlt, hpow⟩
    · exact ⟨j, i, hgt, hpow.symm⟩
  let q := j - i
  have hq : 0 < q := Nat.sub_pos_of_lt hij
  have hiq : i + q = j := by dsimp [q]; omega
  have hper : Function.Periodic (fun n : ℕ => (B : ZMod r.den) ^ (i + n)) q := by
    intro n
    calc
      (B : ZMod r.den) ^ (i + (n + q)) =
          (B : ZMod r.den) ^ (i + q) * (B : ZMod r.den) ^ n := by
            rw [← pow_add]
            congr 1
            omega
      _ = (B : ZMod r.den) ^ i * (B : ZMod r.den) ^ n := by rw [hiq, ← hpow]
      _ = (B : ZMod r.den) ^ (i + n) := (pow_add _ _ _).symm
  refine ⟨q, hq, i, ?_⟩
  intro s hs m hm
  obtain ⟨t, rfl⟩ := hs
  have hp : (B : ZMod r.den) ^ (m + q * t) = (B : ZMod r.den) ^ m := by
    have hh := hper.nat_mul t (m - i)
    have hmi : i + (m - i) = m := by omega
    simpa only [Nat.cast_id, Nat.mul_comm t q, ← Nat.add_assoc, hmi] using hh
  have hzero : (((B : ℤ) ^ (m + q * t) - (B : ℤ) ^ m : ℤ) : ZMod r.den) = 0 := by
    simp only [Int.cast_sub, Int.cast_pow, Int.cast_natCast, hp, sub_self]
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd
    ((B : ℤ) ^ (m + q * t) - (B : ℤ) ^ m) r.den).mp hzero
  have hkR : (B : ℝ) ^ (m + q * t) - (B : ℝ) ^ m = (r.den : ℝ) * (k : ℝ) := by
    exact_mod_cast hk
  have hd : (r.den : ℝ) ≠ 0 := by exact_mod_cast r.den_ne_zero
  refine ⟨k * r.num, ?_⟩
  rw [Rat.cast_def, Int.cast_mul]
  calc
    (B : ℝ) ^ (m + q * t) * ((r.num : ℝ) / r.den) -
        (B : ℝ) ^ m * ((r.num : ℝ) / r.den) =
      ((B : ℝ) ^ (m + q * t) - (B : ℝ) ^ m) * (r.num : ℝ) / r.den := by ring
    _ = _ := by rw [hkR]; field_simp

/-- Two rounding errors bound an orbit displacement whose comparison
displacement is integral. This uses the same nearest-integer metric as the paper. -/
theorem circDist_le_two_errors {x₁ x₀ a₁ b₁ a₀ b₀ : ℝ} (z : ℤ)
    (h : x₁ - x₀ = (z : ℝ) - (a₁ - b₁) + (a₀ - b₀)) :
    LambertDigits.Averages.circDist x₁ x₀ ≤
      LambertDigits.Averages.circDist a₁ b₁ + LambertDigits.Averages.circDist a₀ b₀ := by
  let k : ℤ := z - round (a₁ - b₁) + round (a₀ - b₀)
  have hid : x₁ - x₀ - (k : ℝ) =
      (a₀ - b₀ - round (a₀ - b₀)) - (a₁ - b₁ - round (a₁ - b₁)) := by
    dsimp [k]
    push_cast
    rw [h]
    ring
  calc
    LambertDigits.Averages.circDist x₁ x₀ ≤ |x₁ - x₀ - k| :=
      LambertDigits.Averages.circDist_le_abs_sub_int _ _ k
    _ = _ := congrArg abs hid
    _ ≤ |a₀ - b₀ - round (a₀ - b₀)| + |a₁ - b₁ - round (a₁ - b₁)| := abs_sub _ _
    _ = _ := by rw [LambertDigits.Averages.circDist, LambertDigits.Averages.circDist]; ring

def lambertOrbitError (B : ℕ) (c : ℕ → ℤ) (H n : ℕ) : ℝ :=
  LambertDigits.Averages.circDist ((B : ℝ) ^ n * LambertDigits.Averages.lambert B c)
    ((B : ℝ) ^ n * LambertDigits.Averages.lambertTrunc B c H)

theorem lambertOrbitError_nonneg (B : ℕ) (c : ℕ → ℤ) (H n : ℕ) :
    0 ≤ lambertOrbitError B c H n := LambertDigits.Averages.circDist_nonneg _ _

/-- The already proved orbit estimate, including the empty prefix. -/
theorem sum_lambertOrbitError_le {B : ℕ} (hB : 2 ≤ B) {c : ℕ → ℤ} (hc : IsThin c)
    {H : ℕ} (hH : 2 ≤ H) (N : ℕ) :
    ∑ n ∈ Icc 1 N, lambertOrbitError B c H n ≤ LambertDigits.Averages.lambertDelta c H * N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · exact LambertDigits.Averages.sum_circDist_lambert_le hB hc hH hN

theorem sum_lambertOrbitError_shifted_window_le {B : ℕ} (hB : 2 ≤ B)
    {c : ℕ → ℤ} (hc : IsThin c) {H : ℕ} (hH : 2 ≤ H) (l u s : ℕ) :
    ∑ m ∈ Ioc l u, lambertOrbitError B c H (m + s) ≤
      LambertDigits.Averages.lambertDelta c H * (u + s : ℕ) := by
  let w := (Ioc l u).image (fun m => m + s)
  have hi : ∀ m ∈ Ioc l u, ∀ n ∈ Ioc l u, m + s = n + s → m = n := by
    intro m _ n _ h
    omega
  have hw : w ⊆ Icc 1 (u + s) := by
    intro n hn
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hn
    have hh := mem_Ioc.mp hm
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  calc
    _ = ∑ n ∈ w, lambertOrbitError B c H n := (sum_image hi).symm
    _ ≤ ∑ n ∈ Icc 1 (u + s), lambertOrbitError B c H n :=
      sum_le_sum_of_subset_of_nonneg hw (fun n _ _ => lambertOrbitError_nonneg B c H n)
    _ ≤ _ := sum_lambertOrbitError_le hB hc hH _

/-- Under the contradictory rationality hypothesis, one period works for
all its multiples and all sufficiently late orbit positions. -/
theorem rational_add_lambert_periodic_error {c : ℕ → ℤ} (hc : IsThin c)
    {α : ℝ} (hrat : ∃ r : ℚ, α + lambertSeries 2 c = (r : ℝ)) (H : ℕ) :
    ∃ q : ℕ, 0 < q ∧ ∃ m₀ : ℕ,
      ∀ s : ℕ, q ∣ s → ∀ m : ℕ, m₀ ≤ m →
        LambertDigits.Averages.circDist ((2 : ℝ) ^ (m + s) * α) ((2 : ℝ) ^ m * α) ≤
          lambertOrbitError 2 c H (m + s) + lambertOrbitError 2 c H m := by
  obtain ⟨r, hr⟩ := hrat
  obtain ⟨t, ht⟩ := exists_rat_lambertTrunc (by decide : 2 ≤ 2) c H
  let ρ : ℚ := r - (c 1 : ℚ) - t
  have hα : α = (ρ : ℝ) - (LambertDigits.Averages.lambert 2 c -
      LambertDigits.Averages.lambertTrunc 2 c H) := by
    dsimp [ρ]
    push_cast
    rw [ht]
    rw [lambertSeries_two_eq_one_add_lambert hc] at hr
    linarith
  obtain ⟨q, hq, m₀, hper⟩ := rational_powerOrbit_return_period 2 ρ
  refine ⟨q, hq, m₀, ?_⟩
  intro s hs m hm
  obtain ⟨z, hz⟩ := hper s hs m hm
  apply circDist_le_two_errors z
  calc
    (2 : ℝ) ^ (m + s) * α - (2 : ℝ) ^ m * α =
        ((2 : ℝ) ^ (m + s) * (ρ : ℝ) - (2 : ℝ) ^ m * (ρ : ℝ)) -
          ((2 : ℝ) ^ (m + s) * LambertDigits.Averages.lambert 2 c -
            (2 : ℝ) ^ (m + s) * LambertDigits.Averages.lambertTrunc 2 c H) +
          ((2 : ℝ) ^ m * LambertDigits.Averages.lambert 2 c -
            (2 : ℝ) ^ m * LambertDigits.Averages.lambertTrunc 2 c H) := by rw [hα]; ring
    _ = _ := by
      norm_num only [Nat.cast_ofNat] at hz ⊢
      rw [hz]

/-- The genuine real-scale dyadic average needed in Corollary.
The constant sixteen is independent of the cutoff and of the chosen shift.
-/
theorem rational_add_lambert_dyadic_bound {c : ℕ → ℤ} (hc : IsThin c)
    {α : ℝ} (hrat : ∃ r : ℚ, α + lambertSeries 2 c = (r : ℝ))
    {H : ℕ} (hH : 2 ≤ H) :
    ∃ q : ℕ, 0 < q ∧ ∃ m₀ : ℕ,
      ∀ s : ℕ, q ∣ s → ∀ Y : ℝ, 1 ≤ Y → (m₀ : ℝ) ≤ Y →
        (∑ m ∈ Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊,
          LambertDigits.Averages.circDist ((2 : ℝ) ^ (m + s) * α) ((2 : ℝ) ^ m * α)) / Y ≤
            (16 + 4 * (s : ℝ) / Y) * thinTailMass c H := by
  obtain ⟨q, hq, m₀, hper⟩ := rational_add_lambert_periodic_error hc hrat H
  refine ⟨q, hq, m₀, ?_⟩
  intro s hs Y hY hm₀
  have hYpos : 0 < Y := by linarith
  have hm (m : ℕ) (hm : m ∈ Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) : m₀ ≤ m := by
    have hmfloor : m₀ ≤ ⌊Y⌋₊ := Nat.le_floor hm₀
    exact hmfloor.trans (mem_Ioc.mp hm).1.le
  have hsum := sum_le_sum (fun m hmem => hper s hs m (hm m hmem))
  have hshift := sum_lambertOrbitError_shifted_window_le (by decide : 2 ≤ 2) hc hH
    ⌊Y⌋₊ ⌊2 * Y⌋₊ s
  have hbase := sum_lambertOrbitError_shifted_window_le (by decide : 2 ≤ 2) hc hH
    ⌊Y⌋₊ ⌊2 * Y⌋₊ 0
  have hfloor : (⌊2 * Y⌋₊ : ℝ) ≤ 2 * Y := Nat.floor_le (by positivity)
  have hδ := LambertDigits.Averages.lambertDelta_nonneg c H
  have hnum : (∑ m ∈ Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊,
      LambertDigits.Averages.circDist ((2 : ℝ) ^ (m + s) * α) ((2 : ℝ) ^ m * α)) ≤
        LambertDigits.Averages.lambertDelta c H * (4 * Y + (s : ℝ)) := by
    rw [sum_add_distrib] at hsum
    simp only [Nat.add_zero] at hbase
    push_cast at hshift
    nlinarith
  apply (div_le_iff₀ hYpos).mpr
  calc
    _ ≤ LambertDigits.Averages.lambertDelta c H * (4 * Y + (s : ℝ)) := hnum
    _ = ((16 + 4 * (s : ℝ) / Y) * thinTailMass c H) * Y := by
      unfold thinTailMass
      field_simp
      ring

end LambertDigits.Applications.Classical

#print axioms LambertDigits.Applications.Classical.lambertSeries_eq_one_add_lambert
#print axioms LambertDigits.Applications.Classical.rational_powerOrbit_return_period
#print axioms LambertDigits.Applications.Classical.rational_add_lambert_periodic_error
#print axioms LambertDigits.Applications.Classical.rational_add_lambert_dyadic_bound
