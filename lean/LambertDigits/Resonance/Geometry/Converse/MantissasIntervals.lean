import LambertDigits.Resonance.Geometry.Converse.Mantissas

/-!
# From the actual mantissas to intervals of power coefficients

The integer exponent remainder may depend arbitrarily on the site.
The proof counts the true sites and splits into at most two intervals
of the original mantissas. No injectivity or counting hypothesis is used.
-/

noncomputable section
open Filter Finset
open scoped Topology Classical

set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Resonance.Geometry.Converse

def powerMantissaValue (a α : ℝ) (e : ℤ → ℤ) (j : ℤ) : ℝ :=
  a ^ ((e j : ℝ) + xi α j)

def powerMantissaCount (a α : ℝ) (e : ℤ → ℤ) (j₀ : ℤ)
    (Δ : ℕ) (u v : ℝ) : ℝ :=
  (((range Δ).filter (fun h : ℕ =>
    u ≤ powerMantissaValue a α e (j₀ + (h : ℤ)) ∧
      powerMantissaValue a α e (j₀ + (h : ℤ)) ≤ v)).card : ℝ)

def logIntervalLength (a u v : ℝ) : ℝ :=
  (Real.log v - Real.log u) / Real.log a

theorem xi_nonneg (α : ℝ) (j : ℤ) : 0 ≤ xi α j := by
  rw [xi_eq_fract]
  exact Int.fract_nonneg _

theorem xi_lt_one (α : ℝ) (j : ℤ) : xi α j < 1 := by
  rw [xi_eq_fract]
  exact Int.fract_lt_one _

/-- An interval of length at most one meets at most two integer translates
of the half-open unit interval. Both resulting intervals keep its length. -/
theorem integer_shift_interval_cover {l η z : ℝ} {e : ℤ}
    (hz₀ : 0 ≤ z) (hz₁ : z < 1) (hη : η ≤ 1)
    (hlo : l ≤ (e : ℝ) + z) (hhi : (e : ℝ) + z ≤ l + η) :
    (l - (⌊l⌋ : ℝ) ≤ z ∧ z ≤ l - (⌊l⌋ : ℝ) + η) ∨
    (l - (⌊l⌋ : ℝ) - 1 ≤ z ∧ z ≤ l - (⌊l⌋ : ℝ) - 1 + η) := by
  have helo : ⌊l⌋ ≤ e := by
    by_contra h
    have he : e + 1 ≤ ⌊l⌋ := by omega
    have heR : (e : ℝ) + 1 ≤ (⌊l⌋ : ℝ) := by exact_mod_cast he
    linarith [Int.floor_le l]
  have hehiR : (e : ℝ) < (⌊l⌋ : ℝ) + 2 := by
    linarith [Int.lt_floor_add_one l]
  have hehi : e < ⌊l⌋ + 2 := by exact_mod_cast hehiR
  have he : e = ⌊l⌋ ∨ e = ⌊l⌋ + 1 := by omega
  rcases he with he | he
  · left
    rw [he] at hlo hhi
    constructor <;> linarith
  · right
    rw [he, Int.cast_add, Int.cast_one] at hlo hhi
    constructor <;> linarith

theorem logIntervalLength_nonneg {a u v : ℝ}
    (ha : 1 < a) (hu : 0 < u) (huv : u ≤ v) : 0 ≤ logIntervalLength a u v := by
  unfold logIntervalLength
  exact div_nonneg (sub_nonneg.mpr (Real.log_le_log hu huv)) (Real.log_pos ha).le

/-- Taking the actual logarithm yields the two actual mantissa intervals. -/
theorem power_interval_implies_xi_cover {a α u v : ℝ} (ha : 1 < a)
    (hu : 0 < u) (e : ℤ → ℤ) (j : ℤ)
    (hlen : logIntervalLength a u v ≤ 1)
    (hlo : u ≤ powerMantissaValue a α e j)
    (hhi : powerMantissaValue a α e j ≤ v) :
    let l := Real.log u / Real.log a
    (l - (⌊l⌋ : ℝ) ≤ xi α j ∧ xi α j ≤ l - (⌊l⌋ : ℝ) + logIntervalLength a u v) ∨
    (l - (⌊l⌋ : ℝ) - 1 ≤ xi α j ∧
      xi α j ≤ l - (⌊l⌋ : ℝ) - 1 + logIntervalLength a u v) := by
  have ha₀ : 0 < a := by linarith
  have hlog : 0 < Real.log a := Real.log_pos ha
  have hp : 0 < powerMantissaValue a α e j := Real.rpow_pos_of_pos ha₀ _
  have hloglo := Real.log_le_log hu hlo
  have hloghi := Real.log_le_log hp hhi
  rw [powerMantissaValue, Real.log_rpow ha₀] at hloglo hloghi
  apply integer_shift_interval_cover (xi_nonneg α j) (xi_lt_one α j) hlen
  · exact (div_le_iff₀ hlog).mpr hloglo
  · have hupper := (le_div_iff₀ hlog).mpr hloghi
    have heq : Real.log v / Real.log a =
        Real.log u / Real.log a + logIntervalLength a u v := by
      unfold logIntervalLength
      ring
    simpa only [heq] using hupper

/-- Cardinality is transferred to two intervals of the unchanged xi_j. -/
theorem powerMantissaCount_le_two_counts {a α u v : ℝ}
    (ha : 1 < a) (hu : 0 < u) (e : ℤ → ℤ) (j₀ : ℤ) (Δ : ℕ)
    (hlen : logIntervalLength a u v ≤ 1) :
    let l := Real.log u / Real.log a
    powerMantissaCount a α e j₀ Δ u v ≤
      mantissaCount α j₀ Δ (l - (⌊l⌋ : ℝ)) (logIntervalLength a u v) +
      mantissaCount α j₀ Δ (l - (⌊l⌋ : ℝ) - 1) (logIntervalLength a u v) := by
  let l := Real.log u / Real.log a
  let A := (range Δ).filter (fun h : ℕ =>
    l - (⌊l⌋ : ℝ) ≤ xi α (j₀ + (h : ℤ)) ∧
      xi α (j₀ + (h : ℤ)) ≤ l - (⌊l⌋ : ℝ) + logIntervalLength a u v)
  let B := (range Δ).filter (fun h : ℕ =>
    l - (⌊l⌋ : ℝ) - 1 ≤ xi α (j₀ + (h : ℤ)) ∧
      xi α (j₀ + (h : ℤ)) ≤ l - (⌊l⌋ : ℝ) - 1 + logIntervalLength a u v)
  have hsub : (range Δ).filter (fun h : ℕ =>
      u ≤ powerMantissaValue a α e (j₀ + (h : ℤ)) ∧
        powerMantissaValue a α e (j₀ + (h : ℤ)) ≤ v) ⊆ A ∪ B := by
    intro h hh
    obtain ⟨hh, hlo, hhi⟩ := mem_filter.mp hh
    have hc := power_interval_implies_xi_cover ha hu e (j₀ + (h : ℤ)) hlen hlo hhi
    rcases hc with hc | hc
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hh, hc⟩))
    · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hh, hc⟩))
  have hc := (card_le_card hsub).trans (card_union_le A B)
  unfold powerMantissaCount mantissaCount
  exact_mod_cast hc

theorem powerMantissaCount_le_of_log_length {a α δ u v : ℝ}
    (ha : 1 < a) (hu : 0 < u) (huv : u ≤ v) (hδ : δ ≤ 1)
    (e : ℤ → ℤ) (j₀ : ℤ) (Δ : ℕ)
    (hcells : ∀ x η : ℝ, 0 ≤ η → η ≤ δ →
      mantissaCount α j₀ Δ x η ≤ 2 * (Δ : ℝ) * δ)
    (hlen : logIntervalLength a u v ≤ δ) :
    powerMantissaCount a α e j₀ Δ u v ≤ 4 * (Δ : ℝ) * δ := by
  have hnonneg := logIntervalLength_nonneg ha hu huv
  have hcount := powerMantissaCount_le_two_counts (α := α) ha hu e j₀ Δ (hlen.trans hδ)
  let l := Real.log u / Real.log a
  have hfirst := hcells (l - (⌊l⌋ : ℝ)) _ hnonneg hlen
  have hlast := hcells (l - (⌊l⌋ : ℝ) - 1) _ hnonneg hlen
  dsimp only at hcount
  linarith

/-- Logarithmic Lipschitz bound on the actual positive range. -/
theorem logIntervalLength_le_of_width {a ρmin u v δ : ℝ}
    (ha : 1 < a) (hρ : 0 < ρmin) (hρu : ρmin ≤ u) (huv : u ≤ v)
    (hwidth : v - u ≤ ρmin * Real.log a * δ) :
    logIntervalLength a u v ≤ δ := by
  have hu : 0 < u := hρ.trans_le hρu
  have hv : 0 < v := hu.trans_le huv
  have hlog : 0 < Real.log a := Real.log_pos ha
  have hl := Real.log_le_sub_one_of_pos (div_pos hv hu)
  rw [Real.log_div hv.ne' hu.ne'] at hl
  have heq : v / u - 1 = (v - u) / u := by field_simp
  rw [heq] at hl
  have hratio : (v - u) / u ≤ (v - u) / ρmin :=
    div_le_div_of_nonneg_left (sub_nonneg.mpr huv) hρ hρu
  have hlast : (v - u) / ρmin ≤ Real.log a * δ := by
    apply (div_le_iff₀ hρ).mpr
    nlinarith [hwidth]
  unfold logIntervalLength
  apply (div_le_iff₀ hlog).mpr
  nlinarith [hl.trans (hratio.trans hlast)]

/-- The literal cell width is at most one on every positive window. -/
theorem cellWidth_le_one {κ : ℝ} (hκ : 2 ≤ κ) {Δ : ℕ} (hΔ : 1 ≤ Δ) :
    cellWidth κ Δ ≤ 1 := by
  unfold cellWidth
  apply Real.rpow_le_one_of_one_le_of_nonpos
  · exact_mod_cast hΔ
  · have hk : 0 < κ := by linarith
    exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)

/-- The same interval count for power coefficients with arbitrary integer
site exponents, at the literal delta-star scale. -/
theorem power_intervals_of_log_length {a α κ c₀ : ℝ}
    (ha : 1 < a) (hκ : 2 ≤ κ) (hc₀ : 0 < c₀)
    (htype : ∀ p : ℤ, ∀ q : ℕ, 1 ≤ q →
      c₀ * (q : ℝ) ^ (-κ) ≤ |α - (p : ℝ) / q|) :
    ∀ᶠ Δ : ℕ in atTop, ∀ j₀ : ℤ, ∀ e : ℤ → ℤ, ∀ u v : ℝ,
      0 < u → u ≤ v → logIntervalLength a u v ≤ cellWidth κ Δ →
      powerMantissaCount a α e j₀ Δ u v ≤ 4 * (Δ : ℝ) * cellWidth κ Δ := by
  filter_upwards [cells hκ hc₀ htype, eventually_ge_atTop (1 : ℕ)] with Δ hcells hΔ
  intro j₀ e u v hu huv hlen
  exact powerMantissaCount_le_of_log_length ha hu huv (cellWidth_le_one hκ hΔ)
    e j₀ Δ (hcells j₀) hlen

/-- Clipping an interval to a known lower range bound preserves all its
actual sites, including when its original left endpoint is nonpositive. -/
theorem powerMantissaCount_clip_left (a α : ℝ) (e : ℤ → ℤ) (j₀ : ℤ)
    (Δ : ℕ) (ρmin u v : ℝ)
    (hρ : ∀ h ∈ range Δ, ρmin ≤ powerMantissaValue a α e (j₀ + (h : ℤ))) :
    powerMantissaCount a α e j₀ Δ u v =
      powerMantissaCount a α e j₀ Δ (max ρmin u) v := by
  unfold powerMantissaCount
  apply congrArg (fun T : Finset ℕ => (T.card : ℝ))
  ext h
  simp only [mem_filter, max_le_iff]
  constructor
  · rintro ⟨hh, hlo, hhi⟩
    exact ⟨hh, ⟨hρ h hh, hlo⟩, hhi⟩
  · rintro ⟨hh, hlo, hhi⟩
    exact ⟨hh, hlo.2, hhi⟩

theorem powerMantissaCount_eq_zero_of_right_lt_left (a α : ℝ) (e : ℤ → ℤ)
    (j₀ : ℤ) (Δ : ℕ) {u v : ℝ} (hvu : v < u) :
    powerMantissaCount a α e j₀ Δ u v = 0 := by
  unfold powerMantissaCount
  have he : (range Δ).filter (fun h : ℕ =>
      u ≤ powerMantissaValue a α e (j₀ + (h : ℤ)) ∧
        powerMantissaValue a α e (j₀ + (h : ℤ)) ≤ v) = ∅ := by
    apply filter_eq_empty_iff.mpr
    intro h hh hmem
    exact (not_le.mpr hvu) (hmem.1.trans hmem.2)
  rw [he, card_empty, Nat.cast_zero]

/-- The quantitative interval width condition for the true positive
coefficients. The arbitrary interval is clipped to their actual lower
range bound before taking logarithms; no positivity of its endpoint is
silently assumed. -/
theorem power_intervals_of_width {a α κ c₀ : ℝ}
    (ha : 1 < a) (hκ : 2 ≤ κ) (hc₀ : 0 < c₀)
    (htype : ∀ p : ℤ, ∀ q : ℕ, 1 ≤ q →
      c₀ * (q : ℝ) ^ (-κ) ≤ |α - (p : ℝ) / q|) :
    ∀ᶠ Δ : ℕ in atTop, ∀ j₀ : ℤ, ∀ e : ℤ → ℤ, ∀ ρmin u v : ℝ,
      0 < ρmin →
      (∀ h ∈ range Δ, ρmin ≤ powerMantissaValue a α e (j₀ + (h : ℤ))) →
      v - u ≤ ρmin * Real.log a * cellWidth κ Δ →
      powerMantissaCount a α e j₀ Δ u v ≤ 4 * (Δ : ℝ) * cellWidth κ Δ := by
  filter_upwards [power_intervals_of_log_length ha hκ hc₀ htype] with Δ hΔ
  intro j₀ e ρmin u v hρ hρrange hwidth
  rw [powerMantissaCount_clip_left a α e j₀ Δ ρmin u v hρrange]
  by_cases huv : max ρmin u ≤ v
  · apply hΔ j₀ e (max ρmin u) v (hρ.trans_le (le_max_left _ _)) huv
    apply logIntervalLength_le_of_width ha hρ (le_max_left _ _) huv
    linarith [le_max_right ρmin u]
  · rw [powerMantissaCount_eq_zero_of_right_lt_left a α e j₀ Δ (lt_of_not_ge huv)]
    have hw : 0 ≤ cellWidth κ Δ := Real.rpow_nonneg (Nat.cast_nonneg Δ) _
    positivity

#print axioms integer_shift_interval_cover
#print axioms powerMantissaCount_le_two_counts
#print axioms logIntervalLength_le_of_width
#print axioms power_intervals_of_log_length
#print axioms power_intervals_of_width

end LambertDigits.Resonance.Geometry.Converse
