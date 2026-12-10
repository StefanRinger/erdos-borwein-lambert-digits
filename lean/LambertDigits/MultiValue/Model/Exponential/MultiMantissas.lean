import LambertDigits.MultiValue.Model.Exponential.CardSizeIdentity

/-! # The finite nonpivot-shift cost in mantissa interval counts

The construction allows all outside class exponents to depend on the
site. The pivot exponent is an arbitrary integer; the remaining bounded
integer vector has exactly `(2 L0 + 1)^(rank - 1)` possibilities. On each
such value the scalar interval estimate applies to a fixed rescaling
of the same mantissa orbit. This proves the full finite-shift cost.
-/

noncomputable section

namespace LambertDigits.MultiValue.Model.Exponential

open Finset Filter LambertDigits.Resonance.Geometry.Converse
open scoped BigOperators Classical Topology

variable {rank : ℕ}

/-- the site mantissa in terms of its integer
deviation vector, with arbitrary site dependence.
-/
def multiPowerMantissaValue (a alpha : ℝ) (theta : Fin rank → ℝ)
    (epsilon : ℤ → Fin rank → ℤ) (j : ℤ) : ℝ :=
  a ^ (xi alpha j + ∑ b : Fin rank, theta b * (epsilon j b : ℝ))

/-- The literal number of sites in an interval of multi-class mantissas. -/
def multiPowerMantissaCount (a alpha : ℝ) (theta : Fin rank → ℝ)
    (epsilon : ℤ → Fin rank → ℤ) (j₀ : ℤ) (Δ : ℕ) (u v : ℝ) : ℝ :=
  (((range Δ).filter (fun h : ℕ =>
    u ≤ multiPowerMantissaValue a alpha theta epsilon (j₀ + (h : ℤ)) ∧
      multiPowerMantissaValue a alpha theta epsilon (j₀ + (h : ℤ)) ≤ v)).card : ℝ)

/-- The same count restricted to actual member sites. No bound on a
nonmember site's outside-count vector is imposed. -/
def multiPowerMantissaCountOn (a alpha : ℝ) (theta : Fin rank → ℝ)
    (epsilon : ℤ → Fin rank → ℤ) (j₀ : ℤ) (sites : Finset ℕ) (u v : ℝ) : ℝ :=
  ((sites.filter (fun h : ℕ =>
    u ≤ multiPowerMantissaValue a alpha theta epsilon (j₀ + (h : ℤ)) ∧
      multiPowerMantissaValue a alpha theta epsilon (j₀ + (h : ℤ)) ≤ v)).card : ℝ)

/-- The full mantissa agrees with the coefficient-term site factor. -/
theorem multiSiteMantissa_eq_multiPower (a alpha : ℝ) (theta : Fin rank → ℝ)
    (outside center : Fin rank → ℤ) (j : ℕ) :
    multiSiteMantissa a alpha theta outside center j =
      multiPowerMantissaValue a alpha theta (fun _ b => outside b - center b) (j : ℤ) := by
  simp only [multiSiteMantissa, multiPowerMantissaValue, Int.cast_sub]

/-- The finite box of nonpivot integer deviations. -/
abbrev BoundedOtherDeviation (pivot : Fin rank) (L0 : ℕ) :=
  NonPivot pivot → ↥(Finset.Icc (-(L0 : ℤ)) (L0 : ℤ))

/-- There are exactly `rank - 1` nonpivot coordinates. -/
theorem nonPivot_card (pivot : Fin rank) : Fintype.card (NonPivot pivot) = rank - 1 := by
  change Fintype.card {b : Fin rank // ¬ b = pivot} = rank - 1
  rw [Fintype.card_subtype_compl]
  simp

/-- the exact number of possible nonpivot shifts.
-/
theorem boundedOtherDeviation_card (pivot : Fin rank) (L0 : ℕ) :
    Fintype.card (BoundedOtherDeviation pivot L0) = (2 * L0 + 1) ^ (rank - 1) := by
  have hinterval : Fintype.card ↥(Finset.Icc (-(L0 : ℤ)) (L0 : ℤ)) = 2 * L0 + 1 := by
    rw [Fintype.card_coe, Int.card_Icc]
    omega
  simp only [BoundedOtherDeviation, Fintype.card_fun, hinterval, nonPivot_card]

/-- The real logarithmic shift attached to one bounded nonpivot vector. -/
def otherDeviationShift {pivot : Fin rank} {L0 : ℕ} (theta : Fin rank → ℝ)
    (vector : BoundedOtherDeviation pivot L0) : ℝ :=
  ∑ b : NonPivot pivot, theta b * ((vector b : ℤ) : ℝ)

/-- On one nonpivot-vector fiber, the full mantissa is a fixed positive
rescaling of the original scalar mantissa orbit. -/
theorem multiPowerMantissaValue_eq_scaled {a alpha : ℝ} (ha : 0 < a)
    {theta : Fin rank → ℝ} (pivot : Fin rank) (htheta : theta pivot = 1)
    (epsilon : ℤ → Fin rank → ℤ) (j : ℤ) {L0 : ℕ}
    (vector : BoundedOtherDeviation pivot L0)
    (hvector : ∀ b : NonPivot pivot, epsilon j b = (vector b : ℤ)) :
    multiPowerMantissaValue a alpha theta epsilon j =
      a ^ otherDeviationShift theta vector * powerMantissaValue a alpha (fun t => epsilon t pivot) j := by
  unfold multiPowerMantissaValue otherDeviationShift powerMantissaValue
  rw [sum_eq_pivot_add_other pivot, htheta, one_mul]
  simp_rw [hvector]
  rw [← Real.rpow_add ha]
  congr 1
  ring

/-- A fixed positive rescaling leaves logarithmic interval length unchanged. -/
theorem logIntervalLength_div_scale {a u v scale : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hscale : 0 < scale) :
    logIntervalLength a (u / scale) (v / scale) = logIntervalLength a u v := by
  unfold logIntervalLength
  rw [Real.log_div hv.ne' hscale.ne', Real.log_div hu.ne' hscale.ne']
  congr 1
  ring

/-- a finite union of the unchanged scalar
mantissa estimates proves the exact nonpivot-vector multiplicity factor.
-/
theorem multiPowerMantissaCountOn_le_of_scalar
    {a alpha delta u v : ℝ} (ha : 1 < a)
    {theta : Fin rank → ℝ} (pivot : Fin rank) (htheta : theta pivot = 1)
    (epsilon : ℤ → Fin rank → ℤ) (j₀ : ℤ) (Δ L0 : ℕ)
    (sites : Finset ℕ) (hsite : sites ⊆ range Δ)
    (hbound : ∀ h ∈ sites, ∀ b : NonPivot pivot,
      -(L0 : ℤ) ≤ epsilon (j₀ + (h : ℤ)) b ∧ epsilon (j₀ + (h : ℤ)) b ≤ L0)
    (hu : 0 < u) (huv : u ≤ v) (hlen : logIntervalLength a u v ≤ delta)
    (hscalar : ∀ l r : ℝ, 0 < l → l ≤ r → logIntervalLength a l r ≤ delta →
      powerMantissaCount a alpha (fun j => epsilon j pivot) j₀ Δ l r ≤ 4 * (Δ : ℝ) * delta) :
    multiPowerMantissaCountOn a alpha theta epsilon j₀ sites u v ≤
      4 * (Δ : ℝ) * delta * ((2 * L0 + 1) ^ (rank - 1) : ℕ) := by
  let candidates := BoundedOtherDeviation pivot L0
  let shifts : candidates → ℝ := fun vector => a ^ otherDeviationShift theta vector
  let events : candidates → Finset ℕ := fun vector =>
    (range Δ).filter (fun h : ℕ =>
      u / shifts vector ≤ powerMantissaValue a alpha (fun j => epsilon j pivot) (j₀ + (h : ℤ)) ∧
        powerMantissaValue a alpha (fun j => epsilon j pivot) (j₀ + (h : ℤ)) ≤ v / shifts vector)
  have hscale (vector : candidates) : 0 < shifts vector := Real.rpow_pos_of_pos (by linarith) _
  have hsub : sites.filter (fun h : ℕ =>
      u ≤ multiPowerMantissaValue a alpha theta epsilon (j₀ + (h : ℤ)) ∧
        multiPowerMantissaValue a alpha theta epsilon (j₀ + (h : ℤ)) ≤ v) ⊆
      univ.biUnion events := by
    intro h hh
    obtain ⟨hh, hlo, hhi⟩ := mem_filter.mp hh
    let vector : candidates := fun b => ⟨epsilon (j₀ + (h : ℤ)) b, mem_Icc.mpr (hbound h hh b)⟩
    have hid := multiPowerMantissaValue_eq_scaled (alpha := alpha) (by linarith : 0 < a)
      pivot htheta epsilon (j₀ + (h : ℤ)) vector (fun _ => rfl)
    change multiPowerMantissaValue a alpha theta epsilon (j₀ + (h : ℤ)) =
      shifts vector * powerMantissaValue a alpha (fun j => epsilon j pivot) (j₀ + (h : ℤ)) at hid
    rw [hid] at hlo hhi
    refine mem_biUnion.mpr ⟨vector, mem_univ _, mem_filter.mpr ⟨hsite hh, ?_, ?_⟩⟩
    · exact (div_le_iff₀ (hscale vector)).mpr (by simpa only [mul_comm] using hlo)
    · exact (le_div_iff₀ (hscale vector)).mpr (by simpa only [mul_comm] using hhi)
  have hcard := (card_le_card hsub).trans card_biUnion_le
  have hcardR : multiPowerMantissaCountOn a alpha theta epsilon j₀ sites u v ≤
      ∑ vector : candidates, ((events vector).card : ℝ) := by
    unfold multiPowerMantissaCountOn
    exact_mod_cast hcard
  calc
    _ ≤ ∑ vector : candidates, ((events vector).card : ℝ) := hcardR
    _ ≤ ∑ _vector : candidates, 4 * (Δ : ℝ) * delta := by
      apply sum_le_sum
      intro vector _
      exact hscalar _ _ (div_pos hu (hscale vector))
        (div_le_div_of_nonneg_right huv (hscale vector).le)
        ((logIntervalLength_div_scale hu (hu.trans_le huv) (hscale vector)).trans_le hlen)
    _ = _ := by
      simp only [sum_const, card_univ, nsmul_eq_mul, candidates, boundedOtherDeviation_card]
      ring

/-- The full-window specialization of the member-site counting theorem. -/
theorem multiPowerMantissaCount_le_of_scalar
    {a alpha delta u v : ℝ} (ha : 1 < a)
    {theta : Fin rank → ℝ} (pivot : Fin rank) (htheta : theta pivot = 1)
    (epsilon : ℤ → Fin rank → ℤ) (j₀ : ℤ) (Δ L0 : ℕ)
    (hbound : ∀ h ∈ range Δ, ∀ b : NonPivot pivot,
      -(L0 : ℤ) ≤ epsilon (j₀ + (h : ℤ)) b ∧ epsilon (j₀ + (h : ℤ)) b ≤ L0)
    (hu : 0 < u) (huv : u ≤ v) (hlen : logIntervalLength a u v ≤ delta)
    (hscalar : ∀ l r : ℝ, 0 < l → l ≤ r → logIntervalLength a l r ≤ delta →
      powerMantissaCount a alpha (fun j => epsilon j pivot) j₀ Δ l r ≤ 4 * (Δ : ℝ) * delta) :
    multiPowerMantissaCount a alpha theta epsilon j₀ Δ u v ≤
      4 * (Δ : ℝ) * delta * ((2 * L0 + 1) ^ (rank - 1) : ℕ) :=
  multiPowerMantissaCountOn_le_of_scalar ha pivot htheta epsilon j₀ Δ L0
    (range Δ) (fun _ h => h) hbound hu huv hlen hscalar

/-- the actual finite-type mantissa estimate with
its full several-value multiplicity, uniform over the deviation vectors.
-/
theorem multi_power_intervals_of_log_length {a alpha kappa c₀ : ℝ}
    (ha : 1 < a) (hkappa : 2 ≤ kappa) (hc₀ : 0 < c₀)
    (htype : ∀ p : ℤ, ∀ q : ℕ, 1 ≤ q →
      c₀ * (q : ℝ) ^ (-kappa) ≤ |alpha - (p : ℝ) / q|)
    {theta : Fin rank → ℝ} (pivot : Fin rank) (htheta : theta pivot = 1) :
    ∀ᶠ Δ : ℕ in atTop, ∀ j₀ : ℤ, ∀ epsilon : ℤ → Fin rank → ℤ, ∀ L0 : ℕ,
      (∀ h ∈ range Δ, ∀ b : NonPivot pivot,
        -(L0 : ℤ) ≤ epsilon (j₀ + (h : ℤ)) b ∧ epsilon (j₀ + (h : ℤ)) b ≤ L0) →
      ∀ u v : ℝ, 0 < u → u ≤ v → logIntervalLength a u v ≤ cellWidth kappa Δ →
      multiPowerMantissaCount a alpha theta epsilon j₀ Δ u v ≤
        4 * (Δ : ℝ) * cellWidth kappa Δ * ((2 * L0 + 1) ^ (rank - 1) : ℕ) := by
  filter_upwards [power_intervals_of_log_length ha hkappa hc₀ htype] with Δ hΔ
  intro j₀ epsilon L0 hbound u v hu huv hlen
  exact multiPowerMantissaCount_le_of_scalar ha pivot htheta epsilon j₀ Δ L0
    hbound hu huv hlen (hΔ j₀ (fun j => epsilon j pivot))

/-- Clipping to the known positive mantissa range preserves the actual
count, even for an interval whose original left endpoint is negative. -/
theorem multiPowerMantissaCount_clip_left (a alpha : ℝ) (theta : Fin rank → ℝ)
    (epsilon : ℤ → Fin rank → ℤ) (j₀ : ℤ) (Δ : ℕ) (rhoMin u v : ℝ)
    (hrange : ∀ h ∈ range Δ, rhoMin ≤ multiPowerMantissaValue a alpha theta epsilon (j₀ + (h : ℤ))) :
    multiPowerMantissaCount a alpha theta epsilon j₀ Δ u v =
      multiPowerMantissaCount a alpha theta epsilon j₀ Δ (max rhoMin u) v := by
  unfold multiPowerMantissaCount
  apply congrArg (fun T : Finset ℕ => (T.card : ℝ))
  ext h
  simp only [mem_filter, max_le_iff]
  constructor
  · rintro ⟨hh, hlo, hhi⟩
    exact ⟨hh, ⟨hrange h hh, hlo⟩, hhi⟩
  · rintro ⟨hh, hlo, hhi⟩
    exact ⟨hh, hlo.2, hhi⟩

/-- A reversed interval contains no actual sites. -/
theorem multiPowerMantissaCount_eq_zero_of_right_lt_left (a alpha : ℝ) (theta : Fin rank → ℝ)
    (epsilon : ℤ → Fin rank → ℤ) (j₀ : ℤ) (Δ : ℕ) {u v : ℝ} (hvu : v < u) :
    multiPowerMantissaCount a alpha theta epsilon j₀ Δ u v = 0 := by
  unfold multiPowerMantissaCount
  have he : (range Δ).filter (fun h : ℕ =>
      u ≤ multiPowerMantissaValue a alpha theta epsilon (j₀ + (h : ℤ)) ∧
        multiPowerMantissaValue a alpha theta epsilon (j₀ + (h : ℤ)) ≤ v) = ∅ := by
    apply filter_eq_empty_iff.mpr
    intro h hh hmem
    exact (not_le.mpr hvu) (hmem.1.trans hmem.2)
  rw [he, card_empty, Nat.cast_zero]

/-- literal interval-width form of the multi-class
mantissa estimate, with the exact finite-shift multiplicity.
-/
theorem multi_power_intervals_of_width {a alpha kappa c₀ : ℝ}
    (ha : 1 < a) (hkappa : 2 ≤ kappa) (hc₀ : 0 < c₀)
    (htype : ∀ p : ℤ, ∀ q : ℕ, 1 ≤ q →
      c₀ * (q : ℝ) ^ (-kappa) ≤ |alpha - (p : ℝ) / q|)
    {theta : Fin rank → ℝ} (pivot : Fin rank) (htheta : theta pivot = 1) :
    ∀ᶠ Δ : ℕ in atTop, ∀ j₀ : ℤ, ∀ epsilon : ℤ → Fin rank → ℤ, ∀ L0 : ℕ,
      (∀ h ∈ range Δ, ∀ b : NonPivot pivot,
        -(L0 : ℤ) ≤ epsilon (j₀ + (h : ℤ)) b ∧ epsilon (j₀ + (h : ℤ)) b ≤ L0) →
      ∀ rhoMin u v : ℝ, 0 < rhoMin →
      (∀ h ∈ range Δ, rhoMin ≤ multiPowerMantissaValue a alpha theta epsilon (j₀ + (h : ℤ))) →
      v - u ≤ rhoMin * Real.log a * cellWidth kappa Δ →
      multiPowerMantissaCount a alpha theta epsilon j₀ Δ u v ≤
        4 * (Δ : ℝ) * cellWidth kappa Δ * ((2 * L0 + 1) ^ (rank - 1) : ℕ) := by
  filter_upwards [multi_power_intervals_of_log_length ha hkappa hc₀ htype pivot htheta] with Δ hΔ
  intro j₀ epsilon L0 hbound rhoMin u v hrho hrange hwidth
  rw [multiPowerMantissaCount_clip_left a alpha theta epsilon j₀ Δ rhoMin u v hrange]
  by_cases huv : max rhoMin u ≤ v
  · apply hΔ j₀ epsilon L0 hbound (max rhoMin u) v (hrho.trans_le (le_max_left _ _)) huv
    apply logIntervalLength_le_of_width ha hrho (le_max_left _ _) huv
    linarith [le_max_right rhoMin u]
  · rw [multiPowerMantissaCount_eq_zero_of_right_lt_left a alpha theta epsilon j₀ Δ (lt_of_not_ge huv)]
    have hw : 0 ≤ cellWidth kappa Δ := Real.rpow_nonneg (Nat.cast_nonneg Δ) _
    positivity

/-- the width estimate on actual members only.
The nonpivot deviation bounds and positive range bound are required
solely at the displayed finite member set, exactly as in the paper.
-/
theorem multi_power_member_intervals_of_width {a alpha kappa c₀ : ℝ}
    (ha : 1 < a) (hkappa : 2 ≤ kappa) (hc₀ : 0 < c₀)
    (htype : ∀ p : ℤ, ∀ q : ℕ, 1 ≤ q →
      c₀ * (q : ℝ) ^ (-kappa) ≤ |alpha - (p : ℝ) / q|)
    {theta : Fin rank → ℝ} (pivot : Fin rank) (htheta : theta pivot = 1) :
    ∀ᶠ Δ : ℕ in atTop, ∀ j₀ : ℤ, ∀ epsilon : ℤ → Fin rank → ℤ, ∀ L0 : ℕ,
      ∀ sites : Finset ℕ, sites ⊆ range Δ →
      (∀ h ∈ sites, ∀ b : NonPivot pivot,
        -(L0 : ℤ) ≤ epsilon (j₀ + (h : ℤ)) b ∧ epsilon (j₀ + (h : ℤ)) b ≤ L0) →
      ∀ rhoMin u v : ℝ, 0 < rhoMin →
      (∀ h ∈ sites, rhoMin ≤ multiPowerMantissaValue a alpha theta epsilon (j₀ + (h : ℤ))) →
      v - u ≤ rhoMin * Real.log a * cellWidth kappa Δ →
      multiPowerMantissaCountOn a alpha theta epsilon j₀ sites u v ≤
        4 * (Δ : ℝ) * cellWidth kappa Δ * ((2 * L0 + 1) ^ (rank - 1) : ℕ) := by
  filter_upwards [power_intervals_of_log_length ha hkappa hc₀ htype] with Δ hΔ
  intro j₀ epsilon L0 sites hsites hbound rhoMin u v hrho hrange hwidth
  have hclip : multiPowerMantissaCountOn a alpha theta epsilon j₀ sites u v =
      multiPowerMantissaCountOn a alpha theta epsilon j₀ sites (max rhoMin u) v := by
    unfold multiPowerMantissaCountOn
    apply congrArg (fun T : Finset ℕ => (T.card : ℝ))
    ext h
    simp only [mem_filter, max_le_iff]
    constructor
    · rintro ⟨hh, hlo, hhi⟩
      exact ⟨hh, ⟨hrange h hh, hlo⟩, hhi⟩
    · rintro ⟨hh, hlo, hhi⟩
      exact ⟨hh, hlo.2, hhi⟩
  rw [hclip]
  by_cases huv : max rhoMin u ≤ v
  · apply multiPowerMantissaCountOn_le_of_scalar ha pivot htheta epsilon j₀ Δ L0 sites hsites
      hbound (hrho.trans_le (le_max_left _ _)) huv
    · apply logIntervalLength_le_of_width ha hrho (le_max_left _ _) huv
      linarith [le_max_right rhoMin u]
    · exact hΔ j₀ (fun j => epsilon j pivot)
  · have he : sites.filter (fun h : ℕ =>
        max rhoMin u ≤ multiPowerMantissaValue a alpha theta epsilon (j₀ + (h : ℤ)) ∧
          multiPowerMantissaValue a alpha theta epsilon (j₀ + (h : ℤ)) ≤ v) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro h hh hmem
      exact huv (hmem.1.trans hmem.2)
    unfold multiPowerMantissaCountOn
    rw [he, card_empty, Nat.cast_zero]
    have hw : 0 ≤ cellWidth kappa Δ := Real.rpow_nonneg (Nat.cast_nonneg Δ) _
    positivity

#print axioms boundedOtherDeviation_card
#print axioms multiPowerMantissaCount_le_of_scalar
#print axioms multi_power_intervals_of_width
#print axioms multi_power_member_intervals_of_width

end LambertDigits.MultiValue.Model.Exponential
