import LambertDigits.NumberFields.Binary.Distance.Data

/-! # Relative class masses before the small-height phase estimate

Positive class masses are bounded
relatively first. Their nonnegative phase losses are then summed.
-/
noncomputable section
open Filter Finset
open scoped Classical BigOperators Topology
namespace LambertDigits.NumberFields.Binary.Distance
namespace ExponentPrimeData
variable {m : ℕ} (d : ExponentPrimeData m)

/-- The actual density polynomial in the fixed phase convention. -/
def phasePolynomial (θ : ℝ) : ℂ :=
  ∑ j : Fin (m + 1), (d.density j : ℂ) * LambertDigits.Collision.ePhase (θ * (j.val : ℝ))

/-- The corresponding nonnegative finite phase loss. -/
def phaseLoss (θ : ℝ) : ℝ :=
  ∑ j : Fin (m + 1), d.density j * (1 - Real.cos (2 * Real.pi * (j.val : ℝ) * θ))

/-- The additive Mertens errors stay outside the actual complex sum. -/
theorem window_phase_error {a b L C : ℝ}
    (herror : ∀ j, |d.windowMass a b j - d.density j * L| ≤ C) (θ : ℝ) :
    ‖(∑ j : Fin (m + 1), (d.windowMass a b j : ℂ) *
        LambertDigits.Collision.ePhase (θ * (j.val : ℝ))) - (L : ℂ) * d.phasePolynomial θ‖ ≤
      (m + 1 : ℕ) * C := by
  have hid : (∑ j : Fin (m + 1), (d.windowMass a b j : ℂ) *
        LambertDigits.Collision.ePhase (θ * (j.val : ℝ))) - (L : ℂ) * d.phasePolynomial θ =
      ∑ j : Fin (m + 1), ((d.windowMass a b j - d.density j * L : ℝ) : ℂ) *
        LambertDigits.Collision.ePhase (θ * (j.val : ℝ)) := by
    rw [phasePolynomial, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    push_cast
    ring
  rw [hid]
  calc
    _ ≤ ∑ j : Fin (m + 1), ‖((d.windowMass a b j - d.density j * L : ℝ) : ℂ) *
        LambertDigits.Collision.ePhase (θ * (j.val : ℝ))‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin (m + 1), C := by
      apply sum_le_sum
      intro j _
      simpa only [norm_mul, LambertDigits.Collision.norm_ePhase, mul_one, Complex.norm_real,
        Real.norm_eq_abs] using herror j
    _ = _ := by simp

/-- The finite list of Mertens laws gives simultaneous relative lower
bounds for all positive classes, a total upper bound, and a uniform
complex error. Zero-density classes use only nonnegativity. -/
theorem exists_window_bounds :
    ∃ E R Y : ℝ, 0 ≤ E ∧ 1 ≤ R ∧ 1 ≤ Y ∧
      ∀ a b : ℝ, Y ≤ a → a ≤ b →
        R ≤ Real.log (Real.log b) - Real.log (Real.log a) →
        (∀ j, (d.density j / 2) *
          (Real.log (Real.log b) - Real.log (Real.log a)) ≤ d.windowMass a b j) ∧
        LambertDigits.Arithmetic.Model.primeWindow a b ≤ 2 *
          (Real.log (Real.log b) - Real.log (Real.log a)) ∧
        (∀ θ, ‖(∑ j : Fin (m + 1), (d.windowMass a b j : ℂ) *
          LambertDigits.Collision.ePhase (θ * (j.val : ℝ))) -
          ((Real.log (Real.log b) - Real.log (Real.log a) : ℝ) : ℂ) *
            d.phasePolynomial θ‖ ≤ E) := by
  obtain ⟨C, Y, hC, hY, herror⟩ := d.exists_window_error
  let E : ℝ := (m + 1 : ℕ) * C
  let T (j : Fin (m + 1)) : ℝ := if 0 < d.density j then 2 * C / d.density j else 0
  let R : ℝ := max 1 (max E (∑ j, T j))
  have hT (j : Fin (m + 1)) : 0 ≤ T j := by
    dsimp [T]
    split_ifs with h
    · exact div_nonneg (mul_nonneg (by norm_num) hC) h.le
    · rfl
  refine ⟨E, R, Y, by positivity, le_max_left _ _, hY, ?_⟩
  intro a b ha hab hR
  let L : ℝ := Real.log (Real.log b) - Real.log (Real.log a)
  have hEL : E ≤ L := (le_max_left E (∑ j, T j)).trans ((le_max_right 1 _).trans hR)
  have hTL : (∑ j, T j) ≤ L :=
    (le_max_right E (∑ j, T j)).trans ((le_max_right 1 _).trans hR)
  have he (j : Fin (m + 1)) : |d.windowMass a b j - d.density j * L| ≤ C :=
    herror a b ha hab j
  refine ⟨?_, ?_, fun θ => d.window_phase_error he θ⟩
  · intro j
    by_cases hj : 0 < d.density j
    · have hTj : 2 * C / d.density j ≤ L := by
        have hs : T j ≤ ∑ j, T j := single_le_sum (fun k _ => hT k) (mem_univ j)
        simpa [T, hj] using hs.trans hTL
      have hc : 2 * C ≤ L * d.density j := (div_le_iff₀ hj).mp hTj
      have hm := (abs_le.mp (he j)).1
      dsimp only [L] at hc hm ⊢
      nlinarith
    · have hz : d.density j = 0 := le_antisymm (le_of_not_gt hj) (d.density_nonneg j)
      simpa [hz] using d.windowMass_nonneg a b j
  · have hs : (∑ j, d.windowMass a b j) ≤ ∑ j, (d.density j * L + C) := by
      apply sum_le_sum
      intro j _
      have h := (abs_le.mp (he j)).2
      linarith
    rw [d.sum_windowMass, sum_add_distrib, ← sum_mul, d.density_total, one_mul] at hs
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    change LambertDigits.Arithmetic.Model.primeWindow a b ≤ L + E at hs
    change LambertDigits.Arithmetic.Model.primeWindow a b ≤ 2 * L
    linarith

/-- Corrected relative-mass summation: every phase loss is nonnegative. -/
theorem relative_window_loss {a b L θ : ℝ}
    (hmass : ∀ j, (d.density j / 2) * L ≤ d.windowMass a b j) :
    (L / 2) * d.phaseLoss θ ≤
      ∑ j : Fin (m + 1), d.windowMass a b j *
        (1 - Real.cos (2 * Real.pi * (j.val : ℝ) * θ)) := by
  rw [phaseLoss, mul_sum]
  apply sum_le_sum
  intro j _
  have h := mul_le_mul_of_nonneg_right (hmass j)
    (sub_nonneg.mpr (Real.cos_le_one (2 * Real.pi * (j.val : ℝ) * θ)))
  nlinarith

end ExponentPrimeData
end LambertDigits.NumberFields.Binary.Distance
