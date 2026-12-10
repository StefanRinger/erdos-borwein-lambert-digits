import LambertDigits.Probability.Foundations

/-!
# Finite relative entropy

Weights are real; every KL statement requires absolute continuity in
the direction p≪q. Natural logarithms are used. The elementary Gibbs
calculation follows `LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Entropy.Basic`,
but works directly in nats and allows zero reference masses.
-/

noncomputable section
open scoped BigOperators
open Finset Real

namespace LambertDigits.Probability

/-- Factoring a constant denominator out of a finite sum. -/
theorem sum_div_const {α : Type*} (T : Finset α) (f : α → ℝ) (c : ℝ) :
    (∑ a ∈ T, f a) / c = ∑ a ∈ T, f a / c := by
  simp only [div_eq_mul_inv, sum_mul]

/-- The pointwise Gibbs inequality, including the zero summand. -/
theorem mul_log_div_lower {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpq : p ≠ 0 → q ≠ 0) : p - q ≤ p * log (p / q) := by
  by_cases hp0 : p = 0
  · simp [hp0, hq]
  · have hpp : 0 < p := lt_of_le_of_ne hp (Ne.symm hp0)
    have hqp : 0 < q := lt_of_le_of_ne hq (Ne.symm (hpq hp0))
    have h := log_le_sub_one_of_pos (div_pos hqp hpp)
    rw [log_div hqp.ne' hpp.ne'] at h
    have hh := mul_le_mul_of_nonneg_left h hpp.le
    have he : p * (q / p - 1) = q - p := by field_simp
    rw [he] at hh
    rw [log_div hpp.ne' hqp.ne']
    linarith

/-- The Gibbs inequality for two finite probability laws. -/
theorem kl_nonneg {α : Type*} [Fintype α] {p q : α → ℝ}
    (hp : ∀ a, 0 ≤ p a) (hq : ∀ a, 0 ≤ q a)
    (hp1 : ∑ a, p a = 1) (hq1 : ∑ a, q a = 1)
    (hpq : absoluteContinuous p q) : 0 ≤ kl p q := by
  have h := sum_le_sum (s := (univ : Finset α))
    (fun a _ => mul_log_div_lower (hp a) (hq a) (hpq a))
  simpa only [sum_sub_distrib, hp1, hq1, sub_self, kl] using h

/-- The natural-log entropy summand as a difference of two logarithms. -/
theorem kl_eq_sum_log_sub {α : Type*} [Fintype α] {p q : α → ℝ}
    (hpq : absoluteContinuous p q) :
    kl p q = ∑ a, p a * (log (p a) - log (q a)) := by
  unfold kl
  apply sum_congr rfl
  intro a _
  by_cases hp0 : p a = 0
  · simp [hp0]
  · rw [log_div hp0 (hpq a hp0)]

/-- Entropic variation: Gibbs against the exponentially tilted reference.
This is the conditional one-step input to Propositions.
-/
theorem kl_variation {α : Type*} [Fintype α] {p q : α → ℝ}
    (hp : ∀ a, 0 ≤ p a) (hq : ∀ a, 0 ≤ q a)
    (hp1 : ∑ a, p a = 1) (hq1 : ∑ a, q a = 1)
    (hpq : absoluteContinuous p q) (f : α → ℝ) :
    expectation p f ≤ kl p q + log (∑ a, q a * exp (f a)) := by
  let Z := ∑ a, q a * exp (f a)
  have hqpos : ∃ a, 0 < q a := by
    by_contra! h
    have hz : ∑ a, q a = 0 := sum_eq_zero (fun a _ => le_antisymm (h a) (hq a))
    linarith
  have hZ : 0 < Z := by
    obtain ⟨a, ha⟩ := hqpos
    exact lt_of_lt_of_le (mul_pos ha (exp_pos _))
      (single_le_sum (fun b _ => mul_nonneg (hq b) (exp_pos _).le) (mem_univ a))
  let r : α → ℝ := fun a => q a * exp (f a) / Z
  have hr : ∀ a, 0 ≤ r a := fun a => div_nonneg (mul_nonneg (hq a) (exp_pos _).le) hZ.le
  have hr1 : ∑ a, r a = 1 := by
    dsimp [r]
    rw [← sum_div_const]
    exact div_self hZ.ne'
  have hpr : absoluteContinuous p r := by
    intro a ha
    exact div_ne_zero (mul_ne_zero (hpq a ha) (exp_ne_zero _)) hZ.ne'
  have hk := kl_nonneg hp hr hp1 hr1 hpr
  have he : kl p r = kl p q - expectation p f + log Z := by
    rw [kl_eq_sum_log_sub hpr, kl_eq_sum_log_sub hpq]
    have hlog : ∀ a, p a * (log (p a) - log (r a)) =
        p a * (log (p a) - log (q a)) - p a * f a + p a * log Z := by
      intro a
      by_cases ha : p a = 0
      · simp [ha]
      · dsimp [r]
        rw [log_div (mul_ne_zero (hpq a ha) (exp_ne_zero _)) hZ.ne',
          log_mul (hpq a ha) (exp_ne_zero _), log_exp]
        ring
    simp_rw [hlog]
    rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, hp1, one_mul]
    rfl
  rw [he] at hk
  dsimp [Z] at hk
  linarith

/-- The log-sum inequality on an arbitrary finite subset. Zero fibers
are handled without a logarithm comparing positive mass against zero. -/
theorem log_sum {α : Type*} (T : Finset α) (p q : α → ℝ)
    (hp : ∀ a ∈ T, 0 ≤ p a) (hq : ∀ a ∈ T, 0 ≤ q a)
    (hpq : ∀ a ∈ T, p a ≠ 0 → q a ≠ 0) :
    (∑ a ∈ T, p a) * log ((∑ a ∈ T, p a) / (∑ a ∈ T, q a)) ≤
      ∑ a ∈ T, p a * log (p a / q a) := by
  classical
  let P := ∑ a ∈ T, p a
  let Q := ∑ a ∈ T, q a
  have hPnn : 0 ≤ P := sum_nonneg hp
  by_cases hP0 : P = 0
  · have hp0 : ∀ a ∈ T, p a = 0 := (sum_eq_zero_iff_of_nonneg hp).1 hP0
    have hterm : ∑ a ∈ T, p a * log (p a / q a) = 0 := by
      apply sum_eq_zero
      intro a ha
      simp [hp0 a ha]
    change P * log (P / Q) ≤ _
    rw [hP0, zero_mul, hterm]
  · have hP : 0 < P := lt_of_le_of_ne hPnn (Ne.symm hP0)
    have hQ : 0 < Q := by
      obtain ⟨a, ha, hpa⟩ := (sum_pos_iff_of_nonneg hp).1 hP
      have hqa : 0 < q a := lt_of_le_of_ne (hq a ha) (Ne.symm (hpq a ha hpa.ne'))
      exact hqa.trans_le (single_le_sum hq ha)
    let r : α → ℝ := fun a => q a * P / Q
    have hr : ∀ a ∈ T, 0 ≤ r a := fun a ha =>
      div_nonneg (mul_nonneg (hq a ha) hP.le) hQ.le
    have hpr : ∀ a ∈ T, p a ≠ 0 → r a ≠ 0 := fun a ha hpa =>
      div_ne_zero (mul_ne_zero (hpq a ha hpa) hP.ne') hQ.ne'
    have hrSum : ∑ a ∈ T, r a = P := by
      dsimp [r]
      rw [← sum_div_const, ← sum_mul]
      change Q * P / Q = P
      field_simp
    have hg := sum_le_sum (fun a ha => mul_log_div_lower (hp a ha) (hr a ha) (hpr a ha))
    have hterm : ∀ a ∈ T, p a * log (p a / r a) =
        p a * log (p a / q a) - p a * log (P / Q) := by
      intro a ha
      by_cases hpa : p a = 0
      · simp [hpa]
      · dsimp [r]
        rw [log_div hpa (hpr a ha hpa),
          log_div (mul_ne_zero (hpq a ha hpa) hP.ne') hQ.ne',
          log_mul (hpq a ha hpa) hP.ne',
          log_div hpa (hpq a ha hpa), log_div hP.ne' hQ.ne']
        ring
    rw [sum_sub_distrib, hrSum] at hg
    have he : (∑ a ∈ T, p a * log (p a / r a)) =
        (∑ a ∈ T, p a * log (p a / q a)) - P * log (P / Q) := by
      rw [sum_congr rfl hterm, sum_sub_distrib, ← sum_mul]
    rw [he] at hg
    change P * log (P / Q) ≤ _
    dsimp only [P] at hg
    linarith

/-- Finite data processing for a deterministic map. -/
theorem kl_data_processing {α β : Type*} [Fintype α] [Fintype β]
    {p q : α → ℝ} (hp : ∀ a, 0 ≤ p a) (hq : ∀ a, 0 ≤ q a)
    (hpq : absoluteContinuous p q) (f : α → β) :
    kl (imageWeight p f) (imageWeight q f) ≤ kl p q := by
  classical
  unfold kl
  calc
    ∑ b, imageWeight p f b * log (imageWeight p f b / imageWeight q f b) ≤
        ∑ b, ∑ a ∈ univ.filter (fun a => f a = b), p a * log (p a / q a) := by
      apply sum_le_sum
      intro b _
      simpa only [imageWeight, ← sum_filter] using
        log_sum (univ.filter (fun a => f a = b)) p q
          (fun a _ => hp a) (fun a _ => hq a) (fun a _ => hpq a)
    _ = ∑ a, p a * log (p a / q a) := by
      simp only [sum_filter]
      rw [sum_comm]
      simp [eq_comm]

/-- Under a probability law, an event mass lies in `[0,1]`. -/
theorem event_mass_mem_icc {α : Type*} [Fintype α] {p : α → ℝ}
    (hp : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1) (B : Finset α) :
    0 ≤ (∑ a ∈ B, p a) ∧ (∑ a ∈ B, p a) ≤ 1 := by
  constructor
  · exact sum_nonneg (fun a _ => hp a)
  · rw [← hp1]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ B) (fun a _ _ => hp a)

/-- Absolute continuity transfers positivity of an event mass. -/
theorem event_mass_pos_of_ac {α : Type*} {p q : α → ℝ}
    (hp : ∀ a, 0 ≤ p a) (hq : ∀ a, 0 ≤ q a)
    (hpq : absoluteContinuous p q) (B : Finset α) (hB : 0 < ∑ a ∈ B, p a) :
    0 < ∑ a ∈ B, q a := by
  obtain ⟨a, ha, hpa⟩ := (sum_pos_iff_of_nonneg (fun a _ => hp a)).1 hB
  have hqa : 0 < q a := lt_of_le_of_ne (hq a) (Ne.symm (hpq a hpa.ne'))
  exact hqa.trans_le (single_le_sum (fun a _ => hq a) ha)

/-- Binary data processing for event `B`. -/
theorem kl_binary {α : Type*} [Fintype α] {p q : α → ℝ}
    (hp : ∀ a, 0 ≤ p a) (hq : ∀ a, 0 ≤ q a)
    (hp1 : ∑ a, p a = 1) (hq1 : ∑ a, q a = 1)
    (hpq : absoluteContinuous p q) (B : Finset α) :
    let u := ∑ a ∈ B, p a
    let v := ∑ a ∈ B, q a
    u * log (u / v) + (1 - u) * log ((1 - u) / (1 - v)) ≤ kl p q := by
  classical
  dsimp only
  let C := univ.filter (fun a => a ∉ B)
  have hfilter : univ.filter (fun a => a ∈ B) = B := by ext a; simp
  have hsplit (g : α → ℝ) : (∑ a ∈ B, g a) + (∑ a ∈ C, g a) = ∑ a, g a := by
    simpa only [hfilter] using sum_filter_add_sum_filter_not univ (fun a => a ∈ B) g
  have hpC : (∑ a ∈ C, p a) = 1 - ∑ a ∈ B, p a := by
    have h := hsplit p
    rw [hp1] at h
    linarith
  have hqC : (∑ a ∈ C, q a) = 1 - ∑ a ∈ B, q a := by
    have h := hsplit q
    rw [hq1] at h
    linarith
  have hB := log_sum B p q (fun a _ => hp a) (fun a _ => hq a) (fun a _ => hpq a)
  have hC := log_sum C p q (fun a _ => hp a) (fun a _ => hq a) (fun a _ => hpq a)
  rw [hpC, hqC] at hC
  have hs := hsplit (fun a => p a * log (p a / q a))
  unfold kl
  linarith

/-- The event term with linear control of the complementary term.
This is the first line of the proof of Lemma.
-/
theorem kl_event_lower_bound {α : Type*} [Fintype α] {p q : α → ℝ}
    (hp : ∀ a, 0 ≤ p a) (hq : ∀ a, 0 ≤ q a)
    (hp1 : ∑ a, p a = 1) (hq1 : ∑ a, q a = 1)
    (hpq : absoluteContinuous p q) (B : Finset α) :
    let u := ∑ a ∈ B, p a
    let v := ∑ a ∈ B, q a
    u * log (u / v) + v - u ≤ kl p q := by
  classical
  dsimp only
  let C := univ.filter (fun a => a ∉ B)
  have hfilter : univ.filter (fun a => a ∈ B) = B := by ext a; simp
  have hsplit (g : α → ℝ) : (∑ a ∈ B, g a) + (∑ a ∈ C, g a) = ∑ a, g a := by
    simpa only [hfilter] using sum_filter_add_sum_filter_not univ (fun a => a ∈ B) g
  have hB := log_sum B p q (fun a _ => hp a) (fun a _ => hq a) (fun a _ => hpq a)
  have hC := sum_le_sum (s := C) (fun a _ => mul_log_div_lower (hp a) (hq a) (hpq a))
  rw [sum_sub_distrib] at hC
  have hsp := hsplit p
  have hsq := hsplit q
  rw [hp1] at hsp
  rw [hq1] at hsq
  have hs := hsplit (fun a => p a * log (p a / q a))
  unfold kl
  linarith

/-- The analytic antipinning bound for an event.
The bound concerns event masses, not individual alphabet atoms.
-/
theorem antipinning_event {α : Type*} [Fintype α] {p q : α → ℝ}
    (hp : ∀ a, 0 ≤ p a) (hq : ∀ a, 0 ≤ q a)
    (hp1 : ∑ a, p a = 1) (hq1 : ∑ a, q a = 1)
    (hpq : absoluteContinuous p q) (B : Finset α) {η : ℝ}
    (hη : 0 < η) (hηsmall : η ≤ exp (-6))
    (hqB : (∑ a ∈ B, q a) ≤ η) (hpB : sqrt η ≤ ∑ a ∈ B, p a) :
    (∑ a ∈ B, p a) * log (1 / η) / 3 ≤ kl p q := by
  let u := ∑ a ∈ B, p a
  let v := ∑ a ∈ B, q a
  have hu : 0 < u := (sqrt_pos.2 hη).trans_le hpB
  have hv : 0 < v := event_mass_pos_of_ac hp hq hpq B hu
  have hlogη : log η ≤ -6 := by
    simpa only [log_exp] using log_le_log hη hηsmall
  have hlogu : log η / 2 ≤ log u := by
    have h := log_le_log (sqrt_pos.2 hη) hpB
    rwa [log_sqrt hη.le] at h
  have hlogv : log v ≤ log η := log_le_log hv hqB
  have hmain := kl_event_lower_bound hp hq hp1 hq1 hpq B
  change u * log (u / v) + v - u ≤ kl p q at hmain
  rw [log_div hu.ne' hv.ne'] at hmain
  have han : log (1 / η) / 3 ≤ log u - log v - 1 := by
    rw [one_div, log_inv]
    linarith
  have hmul := mul_le_mul_of_nonneg_left han hu.le
  change u * log (1 / η) / 3 ≤ kl p q
  nlinarith

/-- Every event satisfies the pointwise bound suited to the square sum. -/
theorem antipinning_event_upper {α : Type*} [Fintype α] {p q : α → ℝ}
    (hp : ∀ a, 0 ≤ p a) (hq : ∀ a, 0 ≤ q a)
    (hp1 : ∑ a, p a = 1) (hq1 : ∑ a, q a = 1)
    (hpq : absoluteContinuous p q) (B : Finset α) {η : ℝ}
    (hη : 0 < η) (hηsmall : η ≤ exp (-6)) (hqB : (∑ a ∈ B, q a) ≤ η) :
    (∑ a ∈ B, p a) ≤ sqrt η + 3 * kl p q / log (1 / η) := by
  have hlogη : log η ≤ -6 := by
    simpa only [log_exp] using log_le_log hη hηsmall
  have hlog : 0 < log (1 / η) := by rw [one_div, log_inv]; linarith
  have hk : 0 ≤ kl p q := kl_nonneg hp hq hp1 hq1 hpq
  by_cases h : sqrt η ≤ ∑ a ∈ B, p a
  · have ha := antipinning_event hp hq hp1 hq1 hpq B hη hηsmall hqB h
    have hh : (∑ a ∈ B, p a) ≤ 3 * kl p q / log (1 / η) := by
      apply (le_div_iff₀ hlog).2
      linarith
    exact hh.trans (le_add_of_nonneg_left (sqrt_nonneg η))
  · have he : 0 ≤ 3 * kl p q / log (1 / η) := by positivity
    linarith

/-- Jensen for the logarithm under a finite actual past. -/
theorem expectation_log_le_log_expectation {α : Type*} [Fintype α]
    {p f : α → ℝ} (hp : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1)
    (hf : ∀ a, 0 < f a) :
    expectation p (fun a => log (f a)) ≤ log (expectation p f) := by
  have hpp : ∃ a, 0 < p a := by
    by_contra! h
    have hz : ∑ a, p a = 0 := sum_eq_zero (fun a _ => le_antisymm (h a) (hp a))
    linarith
  have hE : 0 < expectation p f := by
    obtain ⟨a, ha⟩ := hpp
    exact (mul_pos ha (hf a)).trans_le
      (single_le_sum (fun b _ => mul_nonneg (hp b) (hf b).le) (mem_univ a))
  have hterm : ∀ a, p a * (log (f a) - log (expectation p f)) ≤
      p a * (f a / expectation p f - 1) := by
    intro a
    have h := log_le_sub_one_of_pos (div_pos (hf a) hE)
    rw [log_div (hf a).ne' hE.ne'] at h
    exact mul_le_mul_of_nonneg_left h (hp a)
  have h := sum_le_sum (s := (univ : Finset α)) (fun a _ => hterm a)
  simp only [mul_sub, mul_one, ← mul_div_assoc, sum_sub_distrib,
    ← sum_div_const, ← sum_mul, hp1, one_mul] at h
  change expectation p (fun a => log (f a)) - log (expectation p f) ≤
    expectation p f / expectation p f - 1 at h
  rw [div_self hE.ne', sub_self] at h
  linarith

/-- The analytic cost bound for active void steps; the value `p = 1` is excluded. -/
theorem neg_log_one_sub_le {p : ℝ} (_hp : 0 ≤ p) (hpHalf : p ≤ 1 / 2) :
    -log (1 - p) ≤ p + 2 * p ^ 2 := by
  have hden : 0 < 1 - p := by linarith
  have h := log_le_sub_one_of_pos (inv_pos.2 hden)
  rw [log_inv] at h
  have hrat : (1 - p)⁻¹ - 1 ≤ p + 2 * p ^ 2 := by
    apply (sub_le_iff_le_add).2
    rw [inv_eq_one_div]
    apply (div_le_iff₀ hden).2
    have hpoly : 0 ≤ p ^ 2 * (1 - 2 * p) := mul_nonneg (sq_nonneg p) (by linarith)
    nlinarith
  exact h.trans hrat

/-- Antipinning for a finite event family once its total conditional
hit mass is bounded by `m`. This step is applied to each prefix row
and only then averaged under the actual path law. -/
theorem antipinning_square_sum {α β : Type*} [Fintype α] [Fintype β]
    {p q : α → ℝ} (hp : ∀ a, 0 ≤ p a) (hq : ∀ a, 0 ≤ q a)
    (hp1 : ∑ a, p a = 1) (hq1 : ∑ a, q a = 1)
    (hpq : absoluteContinuous p q) (B : β → Finset α) {η m : ℝ}
    (hη : 0 < η) (hηsmall : η ≤ exp (-6))
    (hqB : ∀ b, (∑ a ∈ B b, q a) ≤ η)
    (hm : (∑ b, ∑ a ∈ B b, p a) ≤ m) :
    (∑ b, (∑ a ∈ B b, p a) ^ 2) ≤
      m * sqrt η + 3 * m * kl p q / log (1 / η) := by
  let C := sqrt η + 3 * kl p q / log (1 / η)
  have hlogη : log η ≤ -6 := by
    simpa only [log_exp] using log_le_log hη hηsmall
  have hlog : 0 < log (1 / η) := by rw [one_div, log_inv]; linarith
  have hk : 0 ≤ kl p q := kl_nonneg hp hq hp1 hq1 hpq
  have hC : 0 ≤ C := by dsimp [C]; positivity
  calc
    (∑ b, (∑ a ∈ B b, p a) ^ 2) ≤ ∑ b, (∑ a ∈ B b, p a) * C := by
      apply sum_le_sum
      intro b _
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left
        (antipinning_event_upper hp hq hp1 hq1 hpq (B b) hη hηsmall (hqB b))
        (sum_nonneg (fun a _ => hp a))
    _ = (∑ b, ∑ a ∈ B b, p a) * C := (sum_mul _ _ _).symm
    _ ≤ m * C := mul_le_mul_of_nonneg_right hm hC
    _ = m * sqrt η + 3 * m * kl p q / log (1 / η) := by dsimp [C]; ring

/-- Image weights remain nonnegative. -/
theorem image_weight_nonneg {α β : Type*} [Fintype α] {p : α → ℝ}
    (hp : ∀ a, 0 ≤ p a) (f : α → β) (b : β) : 0 ≤ imageWeight p f b := by
  classical
  exact sum_nonneg (fun a _ => by split_ifs <;> simp [hp a])

/-- A deterministic map preserves total mass. -/
theorem image_weight_sum {α β : Type*} [Fintype α] [Fintype β]
    (p : α → ℝ) (f : α → β) : ∑ b, imageWeight p f b = ∑ a, p a := by
  classical
  unfold imageWeight
  rw [sum_comm]
  simp [eq_comm]

/-- Expectations can be computed in the finite image law. -/
theorem image_weight_expectation {α β : Type*} [Fintype α] [Fintype β]
    (p : α → ℝ) (f : α → β) (g : β → ℝ) :
    expectation (imageWeight p f) g = expectation p (fun a => g (f a)) := by
  classical
  unfold expectation imageWeight
  simp only [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  simp [ite_mul, eq_comm]

/-- Deterministic maps preserve the direction of absolute continuity. -/
theorem image_weight_absolute_continuous {α β : Type*} [Fintype α] {p q : α → ℝ}
    (hp : ∀ a, 0 ≤ p a) (hq : ∀ a, 0 ≤ q a)
    (hpq : absoluteContinuous p q) (f : α → β) :
    absoluteContinuous (imageWeight p f) (imageWeight q f) := by
  classical
  intro b hb
  have hbpos : 0 < imageWeight p f b :=
    lt_of_le_of_ne (image_weight_nonneg hp f b) (Ne.symm hb)
  have hpos : 0 < imageWeight q f b := by
    simp only [imageWeight, ← sum_filter] at hbpos ⊢
    exact event_mass_pos_of_ac hp hq hpq _ hbpos
  exact hpos.ne'

end LambertDigits.Probability
