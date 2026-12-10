import LambertDigits.NumberFields.Binary.Distance.PrimeWindows
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.HalfSquareWindow

/-! # Squaring the actual multivalue phase near one half

The existing unit-circle comparison is applied
to the true exponent at each prime, with the explicit degree factor.
-/
noncomputable section
open Filter Finset LambertDigits.Correlation.Construction LambertDigits.Correlation.Interface
open scoped Classical BigOperators Topology
namespace LambertDigits.NumberFields.Binary.Distance

/-- The genuine prime exponent contributes at most its squared maximum. -/
theorem multi_half_square_error (j m : ℕ) (hjm : j ≤ m) {δ θ : ℝ}
    (hnear : PhaseDistanceAtMost δ (θ - 1 / 2)) :
    1 - (LambertDigits.Collision.ePhase (θ * (j : ℝ)) ^ (2 : ℕ)).re ≤
      8 * Real.pi ^ (2 : ℕ) * (m : ℝ) ^ 2 * δ ^ 2 := by
  obtain ⟨k, hk⟩ := hnear
  let v : ℝ := θ - 1 / 2 - (k : ℝ)
  have hv : |v| ≤ δ := hk
  have hδ : 0 ≤ δ := (abs_nonneg v).trans hv
  have hphase : (LambertDigits.Collision.ePhase (θ * (j : ℝ)) ^ (2 : ℕ)).re =
      Real.cos (4 * Real.pi * (j : ℝ) * v) := by
    rw [← LambertDigits.Correlation.Natural.ePhase_nat_mul 2 (θ * (j : ℝ))]
    simp only [LambertDigits.Collision.ePhase, Complex.exp_ofReal_mul_I_re, Nat.cast_ofNat]
    rw [show 2 * Real.pi * (2 * (θ * (j : ℝ))) =
      4 * Real.pi * (j : ℝ) * v +
        ((((j : ℤ) * (2 * k + 1) : ℤ) : ℝ) * (2 * Real.pi)) by
          dsimp [v]; push_cast; ring,
      Real.cos_add_int_mul_two_pi]
  rw [hphase, show 4 * Real.pi * (j : ℝ) * v = 2 * (2 * Real.pi * (j : ℝ) * v) by ring,
    Real.cos_two_mul_eq_one_sub]
  have hsin := Real.abs_sin_le_abs (x := 2 * Real.pi * (j : ℝ) * v)
  have hsin2 := pow_le_pow_left₀ (abs_nonneg _) hsin 2
  have hv2 := pow_le_pow_left₀ (abs_nonneg v) hv 2
  have hjmR : (j : ℝ) ≤ m := by exact_mod_cast hjm
  have hjm2 := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) j) hjmR 2
  simp only [sq_abs] at hsin2 hv2
  have h₁ := mul_le_mul_of_nonneg_left hv2
    (show 0 ≤ Real.pi ^ 2 * (j : ℝ) ^ 2 by positivity)
  have h₂ := mul_le_mul_of_nonneg_right hjm2
    (show 0 ≤ Real.pi ^ 2 * δ ^ 2 by positivity)
  nlinarith

/-- The near-half square comparison on a full twist block.
-/
theorem half_square_window_lower {m : ℕ} (d : ExponentPrimeData m) {g : ℕ → ℂ}
    (hg : ∀ n : ℕ, ‖g n‖ ≤ 1) {q : ℕ}
    (χ : DirichletCharacter ℂ q) (t θ δ U V R : ℝ)
    (hq : 1 ≤ q) (hqU : (q : ℝ) ≤ U) (hVR : V ≤ R)
    (hnear : PhaseDistanceAtMost δ (θ - 1 / 2))
    (hprime : ∀ p : ℕ, p.Prime → U < (p : ℝ) → (p : ℝ) ≤ V →
      g p = LambertDigits.Collision.ePhase (θ * ((d.color p).val : ℝ))) :
    LambertDigits.Arithmetic.Model.primeWindow U V - ‖LambertDigits.PrimeInputs.primeBlockSum (χ ^ (2 : ℕ)) (2*t) U V‖ ≤
      8 * LambertDigits.PrimeInputs.distanceSquare g χ t R + 16 * Real.pi ^ (2 : ℕ) * (m : ℝ) ^ 2 * δ ^ (2 : ℕ) *
        LambertDigits.Arithmetic.Model.primeWindow U V := by
  let P := (⌊V⌋₊).primesLE.filter (fun p : ℕ => U < (p : ℝ))
  have hP : P ⊆ (⌊R⌋₊).primesLE := fun p hp =>
    Nat.primesLE_mono (Nat.floor_mono hVR) (Finset.mem_filter.mp hp).1
  have hpoint : ∀ p ∈ P,
      LambertDigits.PrimeInputs.distanceSummand (fun _ => 1) (χ ^ (2 : ℕ)) (2*t) p ≤
        8 * LambertDigits.PrimeInputs.distanceSummand g χ t p +
          (16 * Real.pi ^ (2 : ℕ) * (m : ℝ) ^ 2 * δ ^ (2 : ℕ)) * (p : ℝ)⁻¹ := by
    intro p hp
    obtain ⟨hpp, hpU⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpV, hprimep⟩ := Nat.mem_primesLE.mp hpp
    have hpV' : (p : ℝ) ≤ V := (Nat.le_floor_iff' hprimep.ne_zero).mp hpV
    have hpq : q < p := by exact_mod_cast hqU.trans_lt hpU
    have hgp := hprime p hprimep hpU hpV'
    have hgpNorm : ‖g p‖ = 1 := by
      rw [hgp]
      exact LambertDigits.Collision.norm_ePhase _
    have htwNorm : ‖χ (p : ZMod q) * LambertDigits.PrimeInputs.archPhase t p‖ = 1 := by
      rw [norm_mul, primeCharacter_norm_one χ hq hprimep hpq, LambertDigits.PrimeInputs.norm_archPhase, mul_one]
    have hcompare := unitPhase_square_comparison hgpNorm htwNorm
    have herror : 1 - (g p ^ (2 : ℕ)).re ≤ 8 * Real.pi ^ (2 : ℕ) * (m : ℝ) ^ 2 * δ ^ (2 : ℕ) := by
      rw [hgp]
      exact multi_half_square_error (d.color p).val m (by omega) hnear
    have hnum : 1 - ((χ ^ (2 : ℕ)) (p : ZMod q) * LambertDigits.PrimeInputs.archPhase (2*t) p).re ≤
        8 * (1 - (g p * star (χ (p : ZMod q) * LambertDigits.PrimeInputs.archPhase t p)).re) +
          16 * Real.pi ^ (2 : ℕ) * (m : ℝ) ^ 2 * δ ^ (2 : ℕ) := by
      rw [← characterTwist_square]
      linarith
    have hdiv := div_le_div_of_nonneg_right hnum (Nat.cast_nonneg p : (0 : ℝ) ≤ p)
    simpa only [LambertDigits.PrimeInputs.distanceSummand, one_mul, Complex.star_def, Complex.conj_re,
      add_div, mul_div_assoc, div_eq_mul_inv, add_mul, mul_assoc] using hdiv
  have hsum := Finset.sum_le_sum hpoint
  have hsum' : (∑ p ∈ P, LambertDigits.PrimeInputs.distanceSummand (fun _ => 1) (χ ^ (2 : ℕ)) (2*t) p) ≤
      8 * (∑ p ∈ P, LambertDigits.PrimeInputs.distanceSummand g χ t p) +
        16 * Real.pi ^ (2 : ℕ) * (m : ℝ) ^ 2 * δ ^ (2 : ℕ) * LambertDigits.Arithmetic.Model.primeWindow U V := by
    simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, LambertDigits.Arithmetic.Model.primeWindow, P] using hsum
  have hfull := LambertDigits.PrimeInputs.sum_distance_summand_le_distance_square hg χ t R P hP
  have hbase := LambertDigits.PrimeInputs.mass_sub_norm_le_sum_distance_summand
    (g := fun _ => 1) (χ ^ (2 : ℕ)) (2*t) 0 P (fun _ _ => by simp [LambertDigits.Collision.ePhase])
  change LambertDigits.Arithmetic.Model.primeWindow U V - ‖LambertDigits.PrimeInputs.primeBlockSum (χ ^ (2 : ℕ)) (2*t) U V‖ ≤
      ∑ p ∈ P, LambertDigits.PrimeInputs.distanceSummand (fun _ => 1) (χ ^ (2 : ℕ)) (2*t) p at hbase
  linarith

#print axioms half_square_window_lower
end LambertDigits.NumberFields.Binary.Distance
