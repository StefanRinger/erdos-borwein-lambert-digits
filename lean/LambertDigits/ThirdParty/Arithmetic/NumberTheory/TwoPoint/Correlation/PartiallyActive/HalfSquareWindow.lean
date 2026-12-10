/- Module paths and namespaces were relocated; see PROVENANCE.md. -/

import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.HalfSquareGeometry

noncomputable section
open Filter Finset
open scoped Classical BigOperators Topology
namespace LambertDigits.Correlation.Construction
open LambertDigits.Correlation.Interface

/-- Paper: lem:half-distance (Lemma E.15), selecting any finite prime set from the actual full distance. -/
theorem finitePrimeDistance_le_full {g : ℕ → ℂ}
    (hg : PositiveBoundedMultiplicative g) {q : ℕ}
    (χ : DirichletCharacter ℂ q) (t R : ℝ) (P : Finset ℕ)
    (hP : P ⊆ (⌊R⌋₊).primesLE) :
    (∑ p ∈ P, LambertDigits.PrimeInputs.distanceSummand g χ t p) ≤ distQ g χ t R := by
  have hnorm : ∀ n : ℕ, ‖zeroNormalize g n‖ ≤ 1 := by
    intro n
    by_cases hn : n = 0
    · simp [zeroNormalize, hn]
    · rw [zeroNormalize_positive g (Nat.pos_of_ne_zero hn)]
      exact hg.1 n (Nat.pos_of_ne_zero hn)
  have hfull := LambertDigits.PrimeInputs.sum_distance_summand_le_distance_square hnorm χ t R P hP
  rw [← LambertDigits.Correlation.Natural.dist_q_eq_distance_square, distance_zeroNormalize] at hfull
  convert hfull using 1
  apply Finset.sum_congr rfl
  intro p hp
  rw [LambertDigits.PrimeInputs.distanceSummand, LambertDigits.PrimeInputs.distanceSummand,
    zeroNormalize_positive g (Nat.mem_primesLE.mp (hP hp)).2.pos]

/-- Paper: lem:half-distance (Lemma E.15), the squared character has exactly doubled height. -/
theorem characterTwist_square {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) (p : ℕ) :
    (χ (p : ZMod q) * LambertDigits.PrimeInputs.archPhase t p) ^ (2 : ℕ) =
      (χ ^ (2 : ℕ)) (p : ZMod q) * LambertDigits.PrimeInputs.archPhase (2 * t) p := by
  rw [mul_pow, χ.pow_apply' (by decide : (2 : ℕ) ≠ 0)]
  congr 1
  unfold LambertDigits.PrimeInputs.archPhase
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- Paper: lem:half-distance (Lemma E.15), every character value above its modulus is a unit phase. -/
theorem primeCharacter_norm_one {q p : ℕ} (χ : DirichletCharacter ℂ q)
    (hq : 1 ≤ q) (hp : p.Prime) (hpq : q < p) : ‖χ (p : ZMod q)‖ = 1 := by
  have hu : IsUnit (p : ZMod q) := (ZMod.isUnit_iff_coprime p q).mpr
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hpq))
  simpa only [IsUnit.unit_spec] using χ.unit_norm_eq_one hu.unit

/-- Paper: lem:half-distance (Lemma E.15), the near-half square comparison on a full twist block. -/
theorem halfSquare_window_lower {P₀ : Set ℕ} {g : ℕ → ℂ}
    (hg : PositiveBoundedMultiplicative g) {q : ℕ}
    (χ : DirichletCharacter ℂ q) (t θ δ U V R : ℝ)
    (hq : 1 ≤ q) (hqU : (q : ℝ) ≤ U) (hVR : V ≤ R)
    (hnear : PhaseDistanceAtMost δ (θ - 1 / 2))
    (hprime : ∀ p : ℕ, p.Prime → U < (p : ℝ) → (p : ℝ) ≤ V →
      g p = if p ∈ P₀ then ePhase θ else 1) :
    LambertDigits.Arithmetic.Model.primeWindow U V - ‖LambertDigits.PrimeInputs.primeBlockSum (χ ^ (2 : ℕ)) (2*t) U V‖ ≤
      8 * distQ g χ t R + 16 * Real.pi ^ (2 : ℕ) * δ ^ (2 : ℕ) *
        LambertDigits.Arithmetic.Model.primeWindow U V := by
  let P := (⌊V⌋₊).primesLE.filter (fun p : ℕ => U < (p : ℝ))
  have hP : P ⊆ (⌊R⌋₊).primesLE := fun p hp =>
    Nat.primesLE_mono (Nat.floor_mono hVR) (Finset.mem_filter.mp hp).1
  have hpoint : ∀ p ∈ P,
      LambertDigits.PrimeInputs.distanceSummand (fun _ => 1) (χ ^ (2 : ℕ)) (2*t) p ≤
        8 * LambertDigits.PrimeInputs.distanceSummand g χ t p +
          (16 * Real.pi ^ (2 : ℕ) * δ ^ (2 : ℕ)) * (p : ℝ)⁻¹ := by
    intro p hp
    obtain ⟨hpp, hpU⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpV, hprimep⟩ := Nat.mem_primesLE.mp hpp
    have hpV' : (p : ℝ) ≤ V := (Nat.le_floor_iff' hprimep.ne_zero).mp hpV
    have hpq : q < p := by exact_mod_cast hqU.trans_lt hpU
    have hgp := hprime p hprimep hpU hpV'
    have hgpNorm : ‖g p‖ = 1 := by
      rw [hgp]
      split_ifs <;> simp only [LambertDigits.Correlation.Natural.ePhase_eq_ePhase, LambertDigits.PrimeInputs.norm_ePhase, norm_one]
    have htwNorm : ‖χ (p : ZMod q) * LambertDigits.PrimeInputs.archPhase t p‖ = 1 := by
      rw [norm_mul, primeCharacter_norm_one χ hq hprimep hpq, LambertDigits.PrimeInputs.norm_archPhase, mul_one]
    have hcompare := unitPhase_square_comparison hgpNorm htwNorm
    have herror : 1 - (g p ^ (2 : ℕ)).re ≤ 8 * Real.pi ^ (2 : ℕ) * δ ^ (2 : ℕ) := by
      rw [hgp]
      split_ifs
      · exact halfPhase_square_error hnear
      · norm_num
        positivity
    have hnum : 1 - ((χ ^ (2 : ℕ)) (p : ZMod q) * LambertDigits.PrimeInputs.archPhase (2*t) p).re ≤
        8 * (1 - (g p * star (χ (p : ZMod q) * LambertDigits.PrimeInputs.archPhase t p)).re) +
          16 * Real.pi ^ (2 : ℕ) * δ ^ (2 : ℕ) := by
      rw [← characterTwist_square]
      linarith
    have hdiv := div_le_div_of_nonneg_right hnum (Nat.cast_nonneg p : (0 : ℝ) ≤ p)
    simpa only [LambertDigits.PrimeInputs.distanceSummand, one_mul, Complex.star_def, Complex.conj_re,
      add_div, mul_div_assoc, div_eq_mul_inv, add_mul, mul_assoc] using hdiv
  have hsum := Finset.sum_le_sum hpoint
  have hsum' : (∑ p ∈ P, LambertDigits.PrimeInputs.distanceSummand (fun _ => 1) (χ ^ (2 : ℕ)) (2*t) p) ≤
      8 * (∑ p ∈ P, LambertDigits.PrimeInputs.distanceSummand g χ t p) +
        16 * Real.pi ^ (2 : ℕ) * δ ^ (2 : ℕ) * LambertDigits.Arithmetic.Model.primeWindow U V := by
    simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, LambertDigits.Arithmetic.Model.primeWindow, P] using hsum
  have hfull := finitePrimeDistance_le_full hg χ t R P hP
  have hbase := LambertDigits.PrimeInputs.mass_sub_norm_le_sum_distance_summand
    (g := fun _ => 1) (χ ^ (2 : ℕ)) (2*t) 0 P (fun _ _ => by simp [LambertDigits.Collision.ePhase])
  change LambertDigits.Arithmetic.Model.primeWindow U V - ‖LambertDigits.PrimeInputs.primeBlockSum (χ ^ (2 : ℕ)) (2*t) U V‖ ≤
      ∑ p ∈ P, LambertDigits.PrimeInputs.distanceSummand (fun _ => 1) (χ ^ (2 : ℕ)) (2*t) p at hbase
  linarith

#print axioms characterTwist_square
#print axioms halfSquare_window_lower
end LambertDigits.Correlation.Construction
