/- Module paths and namespaces were relocated; see PROVENANCE.md. -/

import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.PrimeBlockGeometry

/-!
# Active prime windows and the Mertens imbalance

Paper: `as:half-cutoff` (Lemma E.13).

The Mertens hypothesis is used only through an exact difference of endpoint
sums. The resulting error is uniform in the active set once its stated
Mertens constant is fixed.

-/

noncomputable section

open scoped BigOperators Classical
open Filter
open scoped Topology

namespace LambertDigits.Correlation.Construction

/-- Paper: as:half-cutoff (Lemma E.13), active mass in the window `(a,b]`. -/
def activePrimeWindow (P₀ : Set ℕ) (a b : ℝ) : ℝ :=
  ∑ p ∈ ((⌊b⌋₊).primesLE.filter (fun p : ℕ => a < (p : ℝ))).filter
    (fun p : ℕ => p ∈ P₀), (p : ℝ)⁻¹

/-- Paper: as:half-cutoff (Lemma E.13), the interface sum in prime-set form. -/
theorem activePrimeReciprocalSum_eq (P₀ : Set ℕ) (y : ℝ) :
    LambertDigits.Correlation.Interface.activePrimeReciprocalSum P₀ y =
      ∑ p ∈ (⌊y⌋₊).primesLE.filter (fun p : ℕ => p ∈ P₀), (p : ℝ)⁻¹ := by
  simp only [LambertDigits.Correlation.Interface.activePrimeReciprocalSum, Nat.primesLE_eq_filter_range,
    Finset.filter_filter, one_div]

/-- Paper: as:half-cutoff (Lemma E.13), exact active-window subtraction. -/
theorem activePrimeWindow_eq_sub (P₀ : Set ℕ) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) :
    activePrimeWindow P₀ a b =
      LambertDigits.Correlation.Interface.activePrimeReciprocalSum P₀ b -
        LambertDigits.Correlation.Interface.activePrimeReciprocalSum P₀ a := by
  have hsub : (⌊a⌋₊).primesLE.filter (fun p : ℕ => p ∈ P₀) ⊆
      (⌊b⌋₊).primesLE.filter (fun p : ℕ => p ∈ P₀) := by
    intro p hp
    obtain ⟨hpa, hp₀⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr
      ⟨Nat.primesLE_mono (Nat.floor_mono hab) hpa, hp₀⟩
  have heq :
      ((⌊b⌋₊).primesLE.filter (fun p : ℕ => a < (p : ℝ))).filter
          (fun p : ℕ => p ∈ P₀) =
        (⌊b⌋₊).primesLE.filter (fun p : ℕ => p ∈ P₀) \
          (⌊a⌋₊).primesLE.filter (fun p : ℕ => p ∈ P₀) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_sdiff, Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨⟨hpb, hp⟩, hap⟩, hp₀⟩
      refine ⟨⟨⟨hpb, hp⟩, hp₀⟩, ?_⟩
      rintro ⟨⟨hpa, _⟩, _⟩
      exact (not_le_of_gt hap) ((Nat.le_floor_iff ha).mp hpa)
    · rintro ⟨⟨⟨hpb, hp⟩, hp₀⟩, hpa⟩
      refine ⟨⟨⟨hpb, hp⟩, lt_of_not_ge ?_⟩, hp₀⟩
      intro hap
      exact hpa ⟨⟨(Nat.le_floor_iff ha).mpr hap, hp⟩, hp₀⟩
  simp only [activePrimeWindow, heq, activePrimeReciprocalSum_eq]
  exact Finset.sum_sdiff_eq_sub hsub

/-- Paper: as:half-cutoff (Lemma E.13), the active Mertens error on a window. -/
theorem activePrimeWindow_mertens {P₀ : Set ℕ} {κ B a b : ℝ}
    (hM : LambertDigits.Correlation.Interface.MertensDensity P₀ κ B) (ha : 3 ≤ a) (hab : a ≤ b) :
    |activePrimeWindow P₀ a b -
      κ * (Real.log (Real.log b) - Real.log (Real.log a))| ≤ 2 * B := by
  rw [activePrimeWindow_eq_sub P₀ (by linarith) hab]
  have haa := (abs_le.mp (hM.2 a ha))
  have hbb := (abs_le.mp (hM.2 b (ha.trans hab)))
  apply abs_le.mpr
  constructor <;> nlinarith [haa.1, haa.2, hbb.1, hbb.2]

/-- Paper: as:half-cutoff (Lemma E.13), quantitative mass imbalance. -/
theorem massImbalance_lower {m m₀ μ κ ε E : ℝ} (hμ : 0 ≤ μ)
    (hm : |m - μ| ≤ ε) (hm₀ : |m₀ - κ * μ| ≤ E) :
    |1 - 2 * κ| * μ - (ε + 2 * E) ≤ |m - 2 * m₀| := by
  have herr : |(m - μ) - 2 * (m₀ - κ * μ)| ≤ ε + 2 * E := by
    calc
      |(m - μ) - 2 * (m₀ - κ * μ)| ≤
          |m - μ| + |2 * (m₀ - κ * μ)| := abs_sub _ _
      _ = |m - μ| + 2 * |m₀ - κ * μ| := by
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      _ ≤ ε + 2 * E :=
        add_le_add hm (mul_le_mul_of_nonneg_left hm₀ (by norm_num))
  have htriangle : |(1 - 2 * κ) * μ| ≤ |m - 2 * m₀| + (ε + 2 * E) := by
    calc
      |(1 - 2 * κ) * μ| =
          |(m - 2 * m₀) - ((m - μ) - 2 * (m₀ - κ * μ))| := by
        congr 1
        ring
      _ ≤ |m - 2 * m₀| + |(m - μ) - 2 * (m₀ - κ * μ)| := abs_sub _ _
      _ ≤ |m - 2 * m₀| + (ε + 2 * E) := add_le_add le_rfl herr
  rw [abs_mul, abs_of_nonneg hμ] at htriangle
  linarith

/-- Paper: as:half-cutoff (Lemma E.13), selecting a two-phase window from the
full distance. The value of the multiplicative function at zero is irrelevant. -/
theorem partialWindow_distance_lower {g : ℕ → ℂ}
    (hg : LambertDigits.Correlation.Interface.PositiveBoundedMultiplicative g) {q : ℕ}
    (χ : DirichletCharacter ℂ q) (t θ a b R : ℝ) (P₀ : Set ℕ)
    (hbR : b ≤ R)
    (hprime : ∀ p : ℕ, p.Prime → a < (p : ℝ) → (p : ℝ) ≤ b →
      g p = if p ∈ P₀ then LambertDigits.Correlation.Interface.ePhase θ else 1) :
    |LambertDigits.Arithmetic.Model.primeWindow a b - 2 * activePrimeWindow P₀ a b| -
        ‖LambertDigits.PrimeInputs.primeBlockSum χ t a b‖ ≤ LambertDigits.Correlation.Interface.distQ g χ t R := by
  let P := (⌊b⌋₊).primesLE.filter (fun p : ℕ => a < (p : ℝ))
  have hP : P ⊆ (⌊R⌋₊).primesLE := fun p hp =>
    Nat.primesLE_mono (Nat.floor_mono hbR) (Finset.mem_filter.mp hp).1
  have hnorm : ∀ n : ℕ, ‖zeroNormalize g n‖ ≤ 1 := by
    intro n
    by_cases hn : n = 0
    · simp [zeroNormalize, hn]
    · rw [zeroNormalize_positive g (Nat.pos_of_ne_zero hn)]
      exact hg.1 n (Nat.pos_of_ne_zero hn)
  have hconst : ∀ p ∈ P,
      zeroNormalize g p = if p ∈ P₀ then LambertDigits.Correlation.Interface.ePhase θ else 1 := by
    intro p hp
    obtain ⟨hp', hap⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpb, hprimep⟩ := Nat.mem_primesLE.mp hp'
    rw [zeroNormalize_positive g hprimep.pos]
    exact hprime p hprimep hap ((Nat.le_floor_iff' hprimep.ne_zero).mp hpb)
  have hfinite := twoPhase_primeDistance_lower χ t θ P P₀ hconst
  change LambertDigits.Arithmetic.Model.primeWindow a b - ‖LambertDigits.PrimeInputs.primeBlockSum χ t a b‖ -
    2 * min (activePrimeWindow P₀ a b)
      (LambertDigits.Arithmetic.Model.primeWindow a b - activePrimeWindow P₀ a b) ≤
        ∑ p ∈ P, LambertDigits.PrimeInputs.distanceSummand (zeroNormalize g) χ t p at hfinite
  have hfull := hfinite.trans
    (LambertDigits.PrimeInputs.sum_distance_summand_le_distance_square hnorm χ t R P hP)
  rw [← LambertDigits.Correlation.Natural.dist_q_eq_distance_square, distance_zeroNormalize] at hfull
  have hmass := mass_sub_twice_min (LambertDigits.Arithmetic.Model.primeWindow a b)
    (activePrimeWindow P₀ a b)
  linarith

/-- Paper: as:half-cutoff (Lemma E.13), the quantitative Mertens imbalance
combined with a bound on the complete twist block. -/
theorem partialWindow_distance_mertens_lower {g : ℕ → ℂ}
    (hg : LambertDigits.Correlation.Interface.PositiveBoundedMultiplicative g) {q : ℕ}
    (χ : DirichletCharacter ℂ q) (t θ : ℝ) {a b R κ B ε C : ℝ} {P₀ : Set ℕ}
    (hM : LambertDigits.Correlation.Interface.MertensDensity P₀ κ B) (ha : 3 ≤ a) (hab : a ≤ b)
    (hbR : b ≤ R)
    (hprime : ∀ p : ℕ, p.Prime → a < (p : ℝ) → (p : ℝ) ≤ b →
      g p = if p ∈ P₀ then LambertDigits.Correlation.Interface.ePhase θ else 1)
    (hmass : |LambertDigits.Arithmetic.Model.primeWindow a b -
      (Real.log (Real.log b) - Real.log (Real.log a))| ≤ ε)
    (htwist : ‖LambertDigits.PrimeInputs.primeBlockSum χ t a b‖ ≤ C) :
    |1 - 2 * κ| * (Real.log (Real.log b) - Real.log (Real.log a)) -
        (ε + 4 * B + C) ≤ LambertDigits.Correlation.Interface.distQ g χ t R := by
  have hμ : 0 ≤ Real.log (Real.log b) - Real.log (Real.log a) := by
    exact sub_nonneg.mpr (Real.log_le_log (Real.log_pos (by linarith))
      (Real.log_le_log (by linarith) hab))
  have himbalance := massImbalance_lower hμ hmass (activePrimeWindow_mertens hM ha hab)
  have hdistance := partialWindow_distance_lower hg χ t θ a b R P₀ hbR hprime
  linarith

/-- Paper: as:half-cutoff (Lemma E.13), active mass for the small principal
twist, with a threshold uniform in the active set. -/
theorem eventually_activeSmallWindow_lower {κ : ℝ} (hκ : 0 < κ) (B : ℝ) :
    ∀ᶠ X : ℝ in atTop, ∀ P₀ : Set ℕ,
      LambertDigits.Correlation.Interface.MertensDensity P₀ κ B →
        (κ / 8) * LambertDigits.Correlation.Interface.lam X ≤
          activePrimeWindow P₀ (LambertDigits.PrimeInputs.modulusBound X) (LambertDigits.PrimeInputs.smallUpperBound X) := by
  have hratio : Tendsto (fun X : ℝ =>
      Real.log (LambertDigits.Collision.lambda X) / LambertDigits.Collision.lambda X) atTop (𝓝 0) := by
    simpa only [LambertDigits.Arithmetic.Model.PaperParameter.nu, LambertDigits.Arithmetic.Model.PaperParameter.lambda,
      LambertDigits.Collision.lambda] using LambertDigits.Arithmetic.Model.PaperParameter.nu_div_lambda_tendsto
  filter_upwards [LambertDigits.PrimeInputs.modulus_bound_tendsto.eventually_ge_atTop 3,
    LambertDigits.PrimeInputs.lambda_tendsto.eventually_ge_atTop 1,
    LambertDigits.PrimeInputs.lambda_tendsto.eventually_ge_atTop (32 * B / κ),
    hratio.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 16)),
    eventually_gt_atTop (1 : ℝ)] with X hQ hl hlB hratioX hX
  intro P₀ hM
  have hlpos : 0 < LambertDigits.Collision.lambda X := by linarith
  have hord := LambertDigits.PrimeInputs.modulus_bound_le_small_upper_bound hX hlpos.le
  have h := (abs_le.mp (activePrimeWindow_mertens hM hQ hord)).1
  have heq : Real.log (Real.log (LambertDigits.PrimeInputs.smallUpperBound X)) -
      Real.log (Real.log (LambertDigits.PrimeInputs.modulusBound X)) =
      LambertDigits.Collision.lambda X / 4 - Real.log (LambertDigits.Collision.lambda X) -
        Real.log (1 / 125 : ℝ) := by
    rw [LambertDigits.PrimeInputs.smallUpperBound, LambertDigits.PrimeInputs.log_log_exp_log_rpow hX,
      LambertDigits.PrimeInputs.modulusBound, Real.log_rpow (Real.log_pos hX)]
    change (1 / 4 : ℝ) * LambertDigits.Collision.lambda X -
      Real.log ((1 / 125 : ℝ) * LambertDigits.Collision.lambda X) = _
    rw [Real.log_mul (by norm_num : (1 / 125 : ℝ) ≠ 0) hlpos.ne']
    ring
  rw [heq] at h
  have hratio' : Real.log (LambertDigits.Collision.lambda X) ≤ LambertDigits.Collision.lambda X / 16 := by
    have hh := (div_le_iff₀ hlpos).mp hratioX
    linarith
  have hlog : Real.log (1 / 125 : ℝ) ≤ 0 :=
    Real.log_nonpos (by norm_num) (by norm_num)
  have hκratio := mul_le_mul_of_nonneg_left hratio' hκ.le
  have hκlog := mul_nonpos_of_nonneg_of_nonpos hκ.le hlog
  have hB := (div_le_iff₀ hκ).mp hlB
  change (κ / 8) * LambertDigits.Collision.lambda X ≤ _
  nlinarith

#print axioms activePrimeReciprocalSum_eq
#print axioms activePrimeWindow_eq_sub
#print axioms activePrimeWindow_mertens
#print axioms massImbalance_lower
#print axioms partialWindow_distance_lower
#print axioms partialWindow_distance_mertens_lower
#print axioms eventually_activeSmallWindow_lower

end LambertDigits.Correlation.Construction
