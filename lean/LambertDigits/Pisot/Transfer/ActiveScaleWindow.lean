import LambertDigits.Pisot.Transfer.ActiveScale
import LambertDigits.Arithmetic.Model.Mertens
import LambertDigits.Foundations.Canonical.Pisot_Geometry.SequencesAssembly
import Mathlib.Tactic.FieldSimp

/-!
# Cutting out the active prime window

The loss is first bounded by two full prime sums. Only then is the scale
prescribed in the paper substituted. The arithmetic set of active primes
may be arbitrarily thin.
-/

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology

namespace LambertDigits.Pisot.Transfer

/-- The logarithmic active scale. -/
def activeNu (f : ℕ → ℤ) (Y : ℝ) : ℝ := Real.log (activeMass f Y)

/-- The literal dilation cutoff of the additive proof in the paper. -/
def activeD (f : ℕ → ℤ) (Y : ℝ) : ℕ :=
  ⌊Real.exp (Real.sqrt (activeNu f Y))⌋₊

def activeN (f : ℕ → ℤ) (Y : ℝ) : ℝ := (activeD f Y : ℝ) * Y

def activeEll (f : ℕ → ℤ) (Y : ℝ) : ℕ := ⌈activeNu f Y ^ 2⌉₊

def activeWindowLower (f : ℕ → ℤ) (Y : ℝ) : ℝ := activeMass f Y ^ (12 : ℕ)

def activeWindowUpper (f : ℕ → ℤ) (Y : ℝ) : ℝ :=
  activeN f Y ^ ((activeMass f Y ^ (4 : ℕ))⁻¹)

/-- Identification with the existing prime indicator. The upper bound
p ≤ Y is retained, so floor(Y) + 1 occurs in the range. -/
theorem active_mass_eq_sum_range (f : ℕ → ℤ) (Y : ℝ) :
    activeMass f Y = 2 + ∑ p ∈ Finset.range (⌊Y⌋₊ + 1),
      LambertDigits.Averages.activePrimeReciprocals f p := by
  simp only [activeMass, activePrimes, Nat.primesLE_eq_filter_range,
    Finset.filter_filter, Finset.sum_filter,
    LambertDigits.Averages.activePrimeReciprocals, Set.indicator_apply,
    Set.mem_setOf_eq, one_div]

/-- Divergence alone, with no lower density or growth assumption. -/
theorem active_mass_tendsto_at_top {f : ℕ → ℤ}
    (hdiv : LambertDigits.Pisot.Geometry.ActivePrimeDivergence f) :
    Tendsto (activeMass f) atTop atTop := by
  have hnonneg : ∀ p : ℕ, 0 ≤ LambertDigits.Averages.activePrimeReciprocals f p := by
    intro p
    exact Set.indicator_nonneg (fun p _ => div_nonneg zero_le_one (Nat.cast_nonneg p)) p
  have hn : ¬ Summable (LambertDigits.Averages.activePrimeReciprocals f) :=
    (LambertDigits.Pisot.Geometry.active_prime_divergence_iff_preparation f).mp hdiv
  have hsum := (not_summable_iff_tendsto_nat_atTop_of_nonneg hnonneg).mp hn
  have hidx : Tendsto (fun Y : ℝ => ⌊Y⌋₊ + 1) atTop atTop :=
    (tendsto_add_atTop_nat 1).comp tendsto_nat_floor_atTop
  have h := tendsto_atTop_add_const_left atTop (2 : ℝ) (hsum.comp hidx)
  exact h.congr (fun Y => (active_mass_eq_sum_range f Y).symm)

theorem active_nu_tendsto {f : ℕ → ℤ} (hdiv : LambertDigits.Pisot.Geometry.ActivePrimeDivergence f) :
    Tendsto (activeNu f) atTop atTop :=
  Real.tendsto_log_atTop.comp (active_mass_tendsto_at_top hdiv)

theorem active_d_pos (f : ℕ → ℤ) (Y : ℝ) : 0 < activeD f Y := by
  apply Nat.floor_pos.mpr
  exact Real.one_le_exp_iff.mpr (Real.sqrt_nonneg _)

theorem active_d_tendsto {f : ℕ → ℤ} (hdiv : LambertDigits.Pisot.Geometry.ActivePrimeDivergence f) :
    Tendsto (activeD f) atTop atTop :=
  tendsto_nat_floor_atTop.comp
    (Real.tendsto_exp_atTop.comp (Real.tendsto_sqrt_atTop.comp (active_nu_tendsto hdiv)))

theorem active_n_tendsto {f : ℕ → ℤ} (hdiv : LambertDigits.Pisot.Geometry.ActivePrimeDivergence f) :
    Tendsto (activeN f) atTop atTop :=
  (tendsto_natCast_atTop_atTop.comp (active_d_tendsto hdiv)).atTop_mul_atTop₀ tendsto_id

theorem active_ell_tendsto {f : ℕ → ℤ} (hdiv : LambertDigits.Pisot.Geometry.ActivePrimeDivergence f) :
    Tendsto (activeEll f) atTop atTop :=
  tendsto_nat_ceil_atTop.comp
    ((tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp (active_nu_tendsto hdiv))

/-- The number of possible nonzero prime values used in the paper. -/
theorem prime_value_alphabet_card {C : ℝ} (hC : 0 ≤ C) :
    (primeValueAlphabet C).card = 2 * ⌊C⌋₊ := by
  have hfloor : (0 : ℤ) ≤ ⌊C⌋ := Int.floor_nonneg.mpr hC
  have hz : (0 : ℤ) ∈ Finset.Icc (-⌊C⌋) ⌊C⌋ :=
    Finset.mem_Icc.mpr ⟨neg_nonpos.mpr hfloor, hfloor⟩
  rw [primeValueAlphabet, Finset.card_erase_of_mem hz, Int.card_Icc,
    ← Int.natCast_floor_eq_floor hC]
  omega

/-- The actual window primes split into precisely the admissible value
classes; the signs of the prime values are retained. -/
theorem sum_prime_value_mass_window {f : ℕ → ℤ} {C : ℝ}
    (hbound : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C) (L U : ℝ) :
    (∑ b ∈ primeValueAlphabet C,
      primeValueMass f (activeWindowPrimes f L U) b) =
        activeWindowMass f L U := by
  apply sum_prime_value_mass_eq
  · intro p hp
    have hp' := Finset.mem_filter.mp hp
    exact ⟨(Nat.mem_primesLE.mp hp'.1).2, hp'.2.2⟩
  · exact hbound

/-- An actually chosen maximizer. The choice is made anew on each
finite prime set and does not depend on model counters. -/
def maximalPrimeValueClass (f : ℕ → ℤ) (C : ℝ) (hC : 1 ≤ C)
    (P : Finset ℕ) : ℤ :=
  Classical.choose (Finset.exists_max_image (primeValueAlphabet C)
    (primeValueMass f P) (prime_value_alphabet_nonempty hC))

theorem maximal_prime_value_class_spec (f : ℕ → ℤ) (C : ℝ) (hC : 1 ≤ C)
    (P : Finset ℕ) :
    maximalPrimeValueClass f C hC P ∈ primeValueAlphabet C ∧
      ∀ b ∈ primeValueAlphabet C,
        primeValueMass f P b ≤ primeValueMass f P (maximalPrimeValueClass f C hC P) :=
  Classical.choose_spec (Finset.exists_max_image (primeValueAlphabet C)
    (primeValueMass f P) (prime_value_alphabet_nonempty hC))

theorem maximal_prime_value_class_ne_zero (f : ℕ → ℤ) (C : ℝ) (hC : 1 ≤ C)
    (P : Finset ℕ) : maximalPrimeValueClass f C hC P ≠ 0 :=
  ((mem_prime_value_alphabet C _).mp (maximal_prime_value_class_spec f C hC P).1).1

theorem maximal_prime_value_class_bound (f : ℕ → ℤ) (C : ℝ) (hC : 1 ≤ C)
    (P : Finset ℕ) : |(maximalPrimeValueClass f C hC P : ℝ)| ≤ C :=
  ((mem_prime_value_alphabet C _).mp (maximal_prime_value_class_spec f C hC P).1).2

theorem prime_value_mass_le_total (f : ℕ → ℤ) (P : Finset ℕ) (b : ℤ) :
    primeValueMass f P b ≤ ∑ p ∈ P, (p : ℝ)⁻¹ :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun p _ _ => inv_nonneg.mpr (Nat.cast_nonneg p))

/-- The actual choice satisfies the required bounds on both sides. -/
theorem maximal_prime_value_mass_bounds {f : ℕ → ℤ} {C : ℝ} (hC : 1 ≤ C)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ f p ≠ 0)
    (hbound : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C) :
    (∑ p ∈ P, (p : ℝ)⁻¹) / (primeValueAlphabet C).card ≤
        primeValueMass f P (maximalPrimeValueClass f C hC P) ∧
      primeValueMass f P (maximalPrimeValueClass f C hC P) ≤
        ∑ p ∈ P, (p : ℝ)⁻¹ := by
  have hcard : (0 : ℝ) < (primeValueAlphabet C).card := by
    exact_mod_cast Finset.card_pos.mpr (prime_value_alphabet_nonempty hC)
  refine ⟨(div_le_iff₀ hcard).mpr ?_, prime_value_mass_le_total _ _ _⟩
  rw [← sum_prime_value_mass_eq P hP hbound]
  calc
    (∑ b ∈ primeValueAlphabet C, primeValueMass f P b) ≤
        ∑ _b ∈ primeValueAlphabet C,
          primeValueMass f P (maximalPrimeValueClass f C hC P) :=
      Finset.sum_le_sum (maximal_prime_value_class_spec f C hC P).2
    _ = primeValueMass f P (maximalPrimeValueClass f C hC P) *
        (primeValueAlphabet C).card := by simp [mul_comm]

theorem mem_active_primes {f : ℕ → ℤ} {Y : ℝ} (hY : 0 ≤ Y) (p : ℕ) :
    p ∈ activePrimes f Y ↔ p.Prime ∧ (p : ℝ) ≤ Y ∧ f p ≠ 0 := by
  simp only [activePrimes, Finset.mem_filter, Nat.mem_primesLE,
    Nat.le_floor_iff hY]
  constructor
  · rintro ⟨⟨hpY, hpp⟩, hfp⟩
    exact ⟨hpp, hpY, hfp⟩
  · rintro ⟨hpp, hpY, hfp⟩
    exact ⟨⟨hpY, hpp⟩, hfp⟩

theorem mem_active_window_primes {f : ℕ → ℤ} {L U : ℝ} (hU : 0 ≤ U)
    (p : ℕ) : p ∈ activeWindowPrimes f L U ↔
      p.Prime ∧ (p : ℝ) ≤ U ∧ L < (p : ℝ) ∧ f p ≠ 0 := by
  simp only [activeWindowPrimes, Finset.mem_filter, Nat.mem_primesLE,
    Nat.le_floor_iff hU]
  constructor
  · rintro ⟨⟨hpU, hpp⟩, hpL, hfp⟩
    exact ⟨hpp, hpU, hpL, hfp⟩
  · rintro ⟨hpp, hpU, hpL, hfp⟩
    exact ⟨⟨hpU, hpp⟩, hpL, hfp⟩

theorem active_window_mass_nonneg (f : ℕ → ℤ) (L U : ℝ) :
    0 ≤ activeWindowMass f L U :=
  Finset.sum_nonneg (fun p _ => inv_nonneg.mpr (Nat.cast_nonneg p))

/-- The total active mass can be majorized by the full prime sum. -/
theorem active_mass_le_prime_reciprocal (f : ℕ → ℤ) (Y : ℝ) :
    activeMass f Y ≤ 2 + LambertDigits.Arithmetic.Model.primeReciprocal Y := by
  have h : (∑ p ∈ activePrimes f Y, (p : ℝ)⁻¹) ≤ LambertDigits.Arithmetic.Model.primeReciprocal Y :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun p _ _ => inv_nonneg.mpr (Nat.cast_nonneg p))
  dsimp only [activeMass]
  linarith

/-- The finite loss is exactly a sum over the excluded set; the two
full prime sums control it independently of f. -/
theorem active_window_loss (f : ℕ → ℤ) {L U Y : ℝ}
    (hL : 0 ≤ L) (hLU : L ≤ U) (hUY : U ≤ Y) :
    0 ≤ activeMass f Y - 2 - activeWindowMass f L U ∧
      activeMass f Y - 2 - activeWindowMass f L U ≤
        LambertDigits.Arithmetic.Model.primeReciprocal L + LambertDigits.Arithmetic.Model.primeWindow U Y := by
  have hU : 0 ≤ U := hL.trans hLU
  have hY : 0 ≤ Y := hU.trans hUY
  have hsub : activeWindowPrimes f L U ⊆ activePrimes f Y := by
    intro p hp
    obtain ⟨hpp, hpU, _, hfp⟩ := (mem_active_window_primes hU p).mp hp
    exact (mem_active_primes hY p).mpr ⟨hpp, hpU.trans hUY, hfp⟩
  have heq : activeMass f Y - 2 - activeWindowMass f L U =
      ∑ p ∈ activePrimes f Y \ activeWindowPrimes f L U, (p : ℝ)⁻¹ := by
    rw [Finset.sum_sdiff_eq_sub hsub]
    dsimp only [activeMass, activeWindowMass]
    ring
  rw [heq]
  constructor
  · exact Finset.sum_nonneg (fun p _ => inv_nonneg.mpr (Nat.cast_nonneg p))
  · let Q := (⌊Y⌋₊).primesLE.filter (fun p : ℕ => U < (p : ℝ))
    have hcover : activePrimes f Y \ activeWindowPrimes f L U ⊆
        (⌊L⌋₊).primesLE ∪ Q := by
      intro p hp
      obtain ⟨hpY, hpW⟩ := Finset.mem_sdiff.mp hp
      obtain ⟨hpp, hpY, hfp⟩ := (mem_active_primes hY p).mp hpY
      by_cases hpL : (p : ℝ) ≤ L
      · exact Finset.mem_union.mpr (Or.inl
          (Nat.mem_primesLE.mpr ⟨(Nat.le_floor_iff hL).mpr hpL, hpp⟩))
      · have hpU : U < (p : ℝ) := by
          by_contra hnot
          exact hpW ((mem_active_window_primes hU p).mpr
            ⟨hpp, le_of_not_gt hnot, lt_of_not_ge hpL, hfp⟩)
        exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr
          ⟨Nat.mem_primesLE.mpr ⟨(Nat.le_floor_iff hY).mpr hpY, hpp⟩, hpU⟩))
    have hdisj : Disjoint (⌊L⌋₊).primesLE Q := by
      apply Finset.disjoint_left.mpr
      intro p hpL hpQ
      have hpL' : (p : ℝ) ≤ L :=
        (Nat.le_floor_iff hL).mp (Nat.mem_primesLE.mp hpL).1
      have hpU := (Finset.mem_filter.mp hpQ).2
      exact (not_lt_of_ge (hpL'.trans hLU)) hpU
    calc
      (∑ p ∈ activePrimes f Y \ activeWindowPrimes f L U, (p : ℝ)⁻¹) ≤
          ∑ p ∈ (⌊L⌋₊).primesLE ∪ Q, (p : ℝ)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hcover
          (fun p _ _ => inv_nonneg.mpr (Nat.cast_nonneg p))
      _ = LambertDigits.Arithmetic.Model.primeReciprocal L + LambertDigits.Arithmetic.Model.primeWindow U Y := by
        rw [Finset.sum_union hdisj]
        rfl

/-- Mertens controls the truncation by O(log A), uniformly in the
active prime set. The explicit geometric conditions are checked separately
at the chosen scale. -/
theorem exists_active_window_loss_log_bound :
    ∃ C₀ X₀ : ℝ, 0 < C₀ ∧ 2 ≤ X₀ ∧
      ∀ (f : ℕ → ℤ) (A N Y : ℝ), 1 < A → 1 < Y → Y ≤ N →
        X₀ ≤ A ^ (12 : ℕ) → X₀ ≤ N ^ ((A ^ (4 : ℕ))⁻¹) →
        A ^ (12 : ℕ) ≤ N ^ ((A ^ (4 : ℕ))⁻¹) →
        N ^ ((A ^ (4 : ℕ))⁻¹) ≤ Y →
        activeMass f Y - 2 -
          activeWindowMass f (A ^ (12 : ℕ)) (N ^ ((A ^ (4 : ℕ))⁻¹)) ≤
            16 * Real.log A + C₀ := by
  obtain ⟨B, hB⟩ := LambertDigits.Arithmetic.Model.mertens_threshold
  obtain ⟨X₁, hX₁, hM₁⟩ := hB 1 (by norm_num)
  obtain ⟨X₂, hX₂, hM₂⟩ := LambertDigits.Arithmetic.Model.mertens_window_threshold 1 (by norm_num)
  refine ⟨|B| + 2, max X₁ X₂, by positivity,
    hX₁.trans (le_max_left _ _), ?_⟩
  intro f A N Y hA hY hYN hAL hNU hLU hUY
  have hA0 : 0 < A := lt_trans zero_lt_one hA
  have hN : 1 < N := hY.trans_le hYN
  have hN0 : 0 < N := lt_trans zero_lt_one hN
  have hlogA : 0 < Real.log A := Real.log_pos hA
  have hsmall := (abs_le.mp (hM₁ (A ^ (12 : ℕ))
    ((le_max_left _ _).trans hAL))).2
  have hlarge := (abs_le.mp (hM₂ (N ^ ((A ^ (4 : ℕ))⁻¹)) Y
    ((le_max_right _ _).trans hNU) hUY)).2
  have hlogU : Real.log (Real.log (N ^ ((A ^ (4 : ℕ))⁻¹))) =
      Real.log (Real.log N) - 4 * Real.log A := by
    rw [Real.log_rpow hN0, Real.log_mul
      (inv_ne_zero (pow_ne_zero _ hA0.ne')) (Real.log_pos hN).ne',
      Real.log_inv, Real.log_pow]
    norm_num
    ring
  have hlogY : Real.log (Real.log Y) ≤ Real.log (Real.log N) :=
    Real.log_le_log (Real.log_pos hY)
      (Real.log_le_log (lt_trans zero_lt_one hY) hYN)
  have hlogsmall : Real.log (Real.log (A ^ (12 : ℕ))) ≤ 12 * Real.log A := by
    rw [Real.log_pow]
    norm_num
    exact Real.log_le_self (by positivity)
  rw [hlogU] at hlarge
  have hloss := (active_window_loss f (by positivity) hLU hUY).2
  linarith [le_abs_self B]

/-- The logarithmic truncation loss is eventually small relative to A,
without any assumed lower growth rate for A(Y). -/
theorem eventually_log_loss_le_half (C : ℝ) :
    ∀ᶠ A : ℝ in atTop, 2 + 16 * Real.log A + C ≤ A / 2 := by
  have hlog : Tendsto (fun A : ℝ => Real.log A / A) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hc : Tendsto (fun A : ℝ => (2 + C) / A) atTop (𝓝 0) :=
    (tendsto_id : Tendsto (fun A : ℝ => A) atTop atTop).const_div_atTop (2 + C)
  have hsum : Tendsto (fun A : ℝ => (2 + C) / A + 16 * (Real.log A / A))
      atTop (𝓝 0) := by
    simpa using hc.add (hlog.const_mul 16)
  have herror : Tendsto (fun A : ℝ => (2 + 16 * Real.log A + C) / A)
      atTop (𝓝 0) := hsum.congr (fun A => by ring)
  filter_upwards [herror.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    eventually_gt_atTop (0 : ℝ)] with A he hA
  have h := (div_lt_iff₀ hA).mp he
  linarith

/-- Two fixed positive multiplicative constants suffice for the exact
logarithmic rate of the selected class. -/
theorem log_ratio_tendsto_one_of_mul_bounds
    {A μ : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hA : Tendsto A atTop atTop)
    (hbounds : ∀ᶠ Y in atTop, c * A Y ≤ μ Y ∧ μ Y ≤ A Y) :
    Tendsto (fun Y => Real.log (μ Y) / Real.log (A Y)) atTop (𝓝 1) := by
  have hlogA := Real.tendsto_log_atTop.comp hA
  have hlo : Tendsto (fun Y => 1 + Real.log c / Real.log (A Y))
      atTop (𝓝 1) := by
    simpa only [add_zero, Function.comp_apply] using tendsto_const_nhds.add
      (hlogA.const_div_atTop (Real.log c))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds
  · filter_upwards [hA.eventually_gt_atTop 1, hbounds] with Y hAY hb
    have hAY0 : 0 < A Y := lt_trans zero_lt_one hAY
    have hμ : 0 < μ Y := (mul_pos hc hAY0).trans_le hb.1
    have h := div_le_div_of_nonneg_right
      (Real.log_le_log (mul_pos hc hAY0) hb.1) (Real.log_pos hAY).le
    rw [Real.log_mul hc.ne' hAY0.ne'] at h
    convert h using 1 <;> field_simp [(Real.log_pos hAY).ne'] <;> ring
  · filter_upwards [hA.eventually_gt_atTop 1, hbounds] with Y hAY hb
    have hμ : 0 < μ Y :=
      (mul_pos hc (lt_trans zero_lt_one hAY)).trans_le hb.1
    exact (div_le_one (Real.log_pos hAY)).mpr (Real.log_le_log hμ hb.2)

#print axioms active_window_loss
#print axioms exists_active_window_loss_log_bound
#print axioms log_ratio_tendsto_one_of_mul_bounds

end LambertDigits.Pisot.Transfer
