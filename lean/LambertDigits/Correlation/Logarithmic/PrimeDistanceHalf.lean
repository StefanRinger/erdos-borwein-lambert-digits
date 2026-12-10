import LambertDigits.Correlation.Logarithmic.Assumptions
import LambertDigits.Foundations.Canonical.PrimeInputs.PrimeDistance

/-! # Prime distance with arbitrary prefactor `ρ > 0` and transfer by monotonicity

Proves:
1. `prime_distance_factor_of_blocks`: for every `ρ > 0`, `primeDistanceFactor`
   follows directly from the three prime-number blocks (`PrimeBlockSmallHeight`,
   `primeBlockLargeHeight`, `primeBlockMeanHeight`), already proved
   unconditionally in the existing project (`LambertDigits.Primes.SiegelWalfisz` + `LambertDigits.Primes.ShortSums`).
2. `prime_distance_factor_implies_prime_distance`: specialization to `ρ = 1`.
3. `M_antitone_Q`: for `1 ≤ Q₁ ≤ Q₂` and 1-bounded `g`, one has
   `M g Z Q₂ ≤ M g Z Q₁`.
-/

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology

namespace LambertDigits.Correlation.Logarithmic

/-- Phase-perturbation bound for an arbitrary frequency prefactor `ρ > 0`. -/
theorem eventually_small_phase_error_factor {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ X : ℝ in atTop,
      (Real.log X) ^ (-1 / 4 : ℝ) ≤
        4 * (ρ * (LambertDigits.Collision.lambda X) ^ (-1 / 4 : ℝ)) ^ (2 : ℕ) := by
  have hlim : Tendsto (fun X : ℝ =>
      (LambertDigits.Collision.lambda X) ^ (1 / 2 : ℝ) *
        Real.exp (-(1 / 4 : ℝ) * LambertDigits.Collision.lambda X)) atTop (𝓝 0) :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 / 2) (1 / 4)
      (by norm_num)).comp LambertDigits.PrimeInputs.lambda_tendsto
  have h4ρ : 0 < 4 * ρ ^ (2 : ℕ) := by positivity
  filter_upwards [hlim.eventually (ge_mem_nhds h4ρ),
    LambertDigits.PrimeInputs.lambda_tendsto.eventually_gt_atTop 0, eventually_gt_atTop (1 : ℝ)]
    with X hh hl hX
  have heq : (Real.log X) ^ (-1 / 4 : ℝ) =
      Real.exp (-(1 / 4 : ℝ) * LambertDigits.Collision.lambda X) := by
    rw [LambertDigits.PrimeInputs.log_rpow_eq_exp_lambda hX]
    norm_num
  rw [← Real.sqrt_eq_rpow] at hh
  have hpow := LambertDigits.PrimeInputs.quarter_power_sq_mul_sqrt hl
  have hδ : 0 ≤ ((LambertDigits.Collision.lambda X) ^ (-1 / 4 : ℝ)) ^ (2 : ℕ) := sq_nonneg _
  have hmul := mul_le_mul_of_nonneg_right hh hδ
  have h4 : 4 * (ρ * (LambertDigits.Collision.lambda X) ^ (-1 / 4 : ℝ)) ^ (2 : ℕ) =
      (4 * ρ ^ (2 : ℕ)) * ((LambertDigits.Collision.lambda X) ^ (-1 / 4 : ℝ)) ^ (2 : ℕ) := by ring
  rw [heq, h4]
  have heqmul : Real.sqrt (LambertDigits.Collision.lambda X) *
      Real.exp (-(1 / 4 : ℝ) * LambertDigits.Collision.lambda X) *
      ((LambertDigits.Collision.lambda X) ^ (-1 / 4 : ℝ)) ^ (2 : ℕ) =
      Real.exp (-(1 / 4 : ℝ) * LambertDigits.Collision.lambda X) := by
    calc
      _ = Real.exp (-(1 / 4 : ℝ) * LambertDigits.Collision.lambda X) *
          (((LambertDigits.Collision.lambda X) ^ (-1 / 4 : ℝ)) ^ (2 : ℕ) *
            Real.sqrt (LambertDigits.Collision.lambda X)) := by ring
      _ = _ := by rw [hpow, mul_one]
  rw [heqmul] at hmul
  exact hmul

/-- Elementary principal-character case at small height for an arbitrary
prefactor `ρ > 0`, yielding `(ρ² / 2) * √λ`. -/
theorem principal_small_distance_lower_factor
    {A X ρ : ℝ} {g : ℕ → ℂ} {θ t : ℝ} {q : ℕ}
    (hρ : 0 < ρ)
    (hg : LambertDigits.Collision.OneBoundedMultiplicative g)
    (hprime : ∀ p : ℕ, p.Prime → (LambertDigits.Collision.lambda X) ^ A < (p : ℝ) →
      (p : ℝ) ≤ X ^ (2 : ℕ) → g p = LambertDigits.Collision.ePhase θ)
    (hgap : LambertDigits.Collision.distanceOfIntegers
      (ρ * (LambertDigits.Collision.lambda X) ^ (-1 / 4 : ℝ)) θ)
    (hX : 1 < X) (hl : 0 < LambertDigits.Collision.lambda X) (hq : 1 ≤ q)
    (hqQ : (q : ℝ) ≤ LambertDigits.PrimeInputs.modulusBound X)
    (hAQ : (LambertDigits.Collision.lambda X) ^ A ≤ LambertDigits.PrimeInputs.modulusBound X)
    (hupper : LambertDigits.PrimeInputs.smallUpperBound X ≤ X ^ (2 : ℕ))
    (hmass : LambertDigits.Collision.lambda X / 8 ≤
      LambertDigits.Arithmetic.Model.primeWindow (LambertDigits.PrimeInputs.modulusBound X) (LambertDigits.PrimeInputs.smallUpperBound X))
    (herror : (Real.log X) ^ (-1 / 4 : ℝ) ≤
      4 * (ρ * (LambertDigits.Collision.lambda X) ^ (-1 / 4 : ℝ)) ^ (2 : ℕ))
    (ht : |t| ≤ (Real.log X) ^ (-1 / 2 : ℝ)) :
    (ρ ^ (2 : ℕ) / 2) * Real.sqrt (LambertDigits.Collision.lambda X) ≤
      LambertDigits.PrimeInputs.distanceSquare g (1 : DirichletCharacter ℂ q) t (X ^ (2 : ℕ)) := by
  let δ : ℝ := ρ * (LambertDigits.Collision.lambda X) ^ (-1 / 4 : ℝ)
  have hδ0 : 0 ≤ δ := mul_nonneg hρ.le (Real.rpow_nonneg hl.le _)
  let P := (⌊LambertDigits.PrimeInputs.smallUpperBound X⌋₊).primesLE.filter
    (fun p : ℕ => LambertDigits.PrimeInputs.modulusBound X < (p : ℝ))
  have hP : P ⊆ (⌊X ^ (2 : ℕ)⌋₊).primesLE :=
    fun p hp => Nat.primesLE_mono (Nat.floor_mono hupper) (mem_filter.mp hp).1
  have hpoint : ∀ p ∈ P, (4 * δ ^ (2 : ℕ)) / (p : ℝ) ≤
      LambertDigits.PrimeInputs.distanceSummand g (1 : DirichletCharacter ℂ q) t p := by
    intro p hp
    obtain ⟨hp', hQp⟩ := mem_filter.mp hp
    obtain ⟨hpbound, hpp⟩ := Nat.mem_primesLE.mp hp'
    have hpb : (p : ℝ) ≤ LambertDigits.PrimeInputs.smallUpperBound X :=
      (Nat.le_floor_iff' hpp.ne_zero).mp hpbound
    have hpq : q < p := by exact_mod_cast hqQ.trans_lt hQp
    have hgp : g p = LambertDigits.Collision.ePhase θ :=
      hprime p hpp (hAQ.trans_lt hQp) (hpb.trans hupper)
    rw [LambertDigits.PrimeInputs.distanceSummand, hgp, LambertDigits.PrimeInputs.principal_prime_eq_one hq hpp hpq,
      one_mul, LambertDigits.PrimeInputs.star_archPhase]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg p)
    exact LambertDigits.PrimeInputs.phase_re_perturbation_lower hδ0 hgap
      ((LambertDigits.PrimeInputs.small_height_phase_bound hX hpp ht hpb).trans herror)
  have hsum := Finset.sum_le_sum hpoint
  have hmass' : (4 * δ ^ (2 : ℕ)) * LambertDigits.Arithmetic.Model.primeWindow
      (LambertDigits.PrimeInputs.modulusBound X) (LambertDigits.PrimeInputs.smallUpperBound X) ≤
      ∑ p ∈ P, LambertDigits.PrimeInputs.distanceSummand g (1 : DirichletCharacter ℂ q) t p := by
    simpa only [LambertDigits.Arithmetic.Model.primeWindow, P, div_eq_mul_inv, Finset.mul_sum] using hsum
  have hlower : (ρ ^ (2 : ℕ) / 2) * Real.sqrt (LambertDigits.Collision.lambda X) ≤
      (4 * δ ^ (2 : ℕ)) * LambertDigits.Arithmetic.Model.primeWindow
        (LambertDigits.PrimeInputs.modulusBound X) (LambertDigits.PrimeInputs.smallUpperBound X) := by
    have hh := mul_le_mul_of_nonneg_left hmass (by positivity : 0 ≤ 4 * δ ^ (2 : ℕ))
    have h4δ : 4 * δ ^ (2 : ℕ) =
        (4 * ρ ^ (2 : ℕ)) * ((LambertDigits.Collision.lambda X) ^ (-1 / 4 : ℝ)) ^ (2 : ℕ) := by
      dsimp [δ]; ring
    have hident : ((LambertDigits.Collision.lambda X) ^ (-1 / 4 : ℝ)) ^ (2 : ℕ) *
        LambertDigits.Collision.lambda X = Real.sqrt (LambertDigits.Collision.lambda X) :=
      LambertDigits.PrimeInputs.quarter_power_sq_mul hl
    have hmul : (4 * δ ^ (2 : ℕ)) * (LambertDigits.Collision.lambda X / 8) =
        (ρ ^ (2 : ℕ) / 2) * Real.sqrt (LambertDigits.Collision.lambda X) := by
      rw [h4δ]
      calc
        4 * ρ ^ (2 : ℕ) * ((LambertDigits.Collision.lambda X) ^ (-1 / 4 : ℝ)) ^ (2 : ℕ) *
            (LambertDigits.Collision.lambda X / 8)
          = (ρ ^ (2 : ℕ) / 2) * (((LambertDigits.Collision.lambda X) ^ (-1 / 4 : ℝ)) ^ (2 : ℕ) *
              LambertDigits.Collision.lambda X) := by ring
        _ = (ρ ^ (2 : ℕ) / 2) * Real.sqrt (LambertDigits.Collision.lambda X) := by rw [hident]
    linarith
  exact hlower.trans (hmass'.trans
    (LambertDigits.PrimeInputs.sum_distance_summand_le_distance_square hg.1 _ t _ P hP))

/-- For every `ρ > 0`, `primeDistanceFactor` follows with constant
`c₁ = min (1 / 16) (ρ² / 2)` from the same three prime-number blocks
as `LambertDigits.PrimeInputs.primeDistance`.
-/
theorem prime_distance_factor_of_blocks
    (hklein : LambertDigits.PrimeInputs.primeBlockSmallHeight)
    (hgross : LambertDigits.PrimeInputs.primeBlockLargeHeight)
    (hmittel : LambertDigits.PrimeInputs.primeBlockMeanHeight) :
    primeDistanceFactor := by
  obtain ⟨Ck, Xk, hCk, _, hk⟩ := hklein
  obtain ⟨Cg, Xg, hCg, _, hgr⟩ := hgross
  obtain ⟨Cm, Xm, hCm, _, hm⟩ := hmittel
  intro ρ hρ
  let c₁ : ℝ := min (1 / 16 : ℝ) (ρ ^ (2 : ℕ) / 2)
  have hc₁ : 0 < c₁ := lt_min (by norm_num) (by positivity)
  refine ⟨c₁, hc₁, ?_⟩
  intro A _hA
  have hevent : ∀ᶠ X : ℝ in atTop, ∀ (g : ℕ → ℂ) (θ : ℝ),
      LambertDigits.Collision.OneBoundedMultiplicative g →
      (∀ p : ℕ, p.Prime → (LambertDigits.Collision.lambda X) ^ A < (p : ℝ) →
        (p : ℝ) ≤ X ^ (2 : ℕ) → g p = LambertDigits.Collision.ePhase θ) →
      LambertDigits.Collision.distanceOfIntegers
        (ρ * (LambertDigits.Collision.lambda X) ^ (-1 / 4 : ℝ)) θ →
      c₁ * Real.sqrt (LambertDigits.Collision.lambda X) ≤
        LambertDigits.PrimeInputs.M g (X ^ (2 : ℕ)) (LambertDigits.PrimeInputs.modulusBound X) := by
    filter_upwards [eventually_ge_atTop Xk, eventually_ge_atTop Xg,
      eventually_ge_atTop Xm, eventually_gt_atTop (1 : ℝ),
      Real.tendsto_log_atTop.eventually_ge_atTop 1,
      LambertDigits.PrimeInputs.lambda_tendsto.eventually_ge_atTop 1,
      LambertDigits.PrimeInputs.lambda_tendsto.eventually_ge_atTop (16 * Ck),
      LambertDigits.PrimeInputs.lambda_tendsto.eventually_ge_atTop (16 * Cg),
      LambertDigits.PrimeInputs.lambda_tendsto.eventually_ge_atTop (16 * Cm),
      LambertDigits.PrimeInputs.eventually_lambda_rpow_le_modulus_bound A,
      LambertDigits.PrimeInputs.eventually_block_primeWindow_lower,
      LambertDigits.PrimeInputs.eventually_mean_prime_window_lower,
      LambertDigits.PrimeInputs.eventually_small_prime_window_lower,
      eventually_small_phase_error_factor hρ] with X hXk hXg hXm hX hlog hl hCkX hCgX hCmX
        hAQ hmassB hmassM hmassK herr
    intro g θ hg hprime hgap
    have hXpos : 0 < X := zero_lt_one.trans hX
    have hlpos : 0 < LambertDigits.Collision.lambda X := zero_lt_one.trans_le hl
    have hsqrt : Real.sqrt (LambertDigits.Collision.lambda X) ≤ LambertDigits.Collision.lambda X :=
      Real.sqrt_le_self_iff.mpr (Or.inr hl)
    have hsq0 : 0 ≤ Real.sqrt (LambertDigits.Collision.lambda X) := Real.sqrt_nonneg _
    have hc1_16 : c₁ * Real.sqrt (LambertDigits.Collision.lambda X) ≤
        (1 / 16 : ℝ) * Real.sqrt (LambertDigits.Collision.lambda X) :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) hsq0
    have hc1_ρ : c₁ * Real.sqrt (LambertDigits.Collision.lambda X) ≤
        (ρ ^ (2 : ℕ) / 2) * Real.sqrt (LambertDigits.Collision.lambda X) :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) hsq0
    have hQ : 1 ≤ LambertDigits.PrimeInputs.modulusBound X :=
      Real.one_le_rpow hlog (by norm_num)
    have hXX : X ≤ X ^ (2 : ℕ) := by nlinarith
    have hQB := LambertDigits.PrimeInputs.modulus_bound_le_block_lower_bound hX hlog
    have hQM := LambertDigits.PrimeInputs.modulus_bound_le_mean_lower_bound hX hlog
    have hupper : LambertDigits.PrimeInputs.smallUpperBound X ≤ X ^ (2 : ℕ) :=
      (LambertDigits.PrimeInputs.exp_log_rpow_le_self hXpos hlog (by norm_num)).trans hXX
    have hblockprime : ∀ p : ℕ, p.Prime → LambertDigits.PrimeInputs.blockLowerBound X < (p : ℝ) →
        (p : ℝ) ≤ X → g p = LambertDigits.Collision.ePhase θ := by
      intro p hp hlo hup
      exact hprime p hp ((hAQ.trans hQB).trans_lt hlo) (hup.trans hXX)
    have hmittelprime : ∀ p : ℕ, p.Prime → LambertDigits.PrimeInputs.meanLowerBound X < (p : ℝ) →
        (p : ℝ) ≤ X ^ (2 : ℕ) → g p = LambertDigits.Collision.ePhase θ := by
      intro p hp hlo hup
      exact hprime p hp ((hAQ.trans hQM).trans_lt hlo) hup
    apply LambertDigits.PrimeInputs.le_M (sq_nonneg X) hQ
    intro q hq hqQ χ t ht
    by_cases hheight : 10 * LambertDigits.Collision.lambda X ≤ |t|
    · have hbound := hgr X hXg q hq hqQ χ t hheight ht
      have hd := LambertDigits.PrimeInputs.prime_window_sub_block_norm_le_distance_square hg.1 χ t θ
        (LambertDigits.PrimeInputs.blockLowerBound X) X (X ^ (2 : ℕ)) hXX hblockprime
      linarith
    · have hheight' : |t| < 10 * LambertDigits.Collision.lambda X := lt_of_not_ge hheight
      by_cases hprincipal : χ = 1
      · subst χ
        by_cases hlow : |t| < (Real.log X) ^ (-1 / 2 : ℝ)
        · have hd := principal_small_distance_lower_factor hρ hg hprime hgap hX hlpos
            hq hqQ hAQ hupper hmassK herr hlow.le
          linarith
        · have hbound := hm X hXm q hq hqQ t (le_of_not_gt hlow) hheight'
          have hd := LambertDigits.PrimeInputs.prime_window_sub_block_norm_le_distance_square hg.1
            (1 : DirichletCharacter ℂ q) t θ (LambertDigits.PrimeInputs.meanLowerBound X)
            (X ^ (2 : ℕ)) (X ^ (2 : ℕ)) le_rfl hmittelprime
          linarith
      · have hbound := hk X hXk q hq hqQ χ hprincipal t hheight'
        have hd := LambertDigits.PrimeInputs.prime_window_sub_block_norm_le_distance_square hg.1 χ t θ
          (LambertDigits.PrimeInputs.blockLowerBound X) X (X ^ (2 : ℕ)) hXX hblockprime
        linarith
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp hevent
  refine ⟨max (Real.exp (Real.exp 1)) X₀, le_max_left _ _, ?_⟩
  intro X hX g θ hg hprime hgap
  exact hX₀ X ((le_max_right _ _).trans hX) g θ hg hprime hgap

/-- `primeDistanceFactor` in particular implies the existing `LambertDigits.PrimeInputs.primeDistance`
(specialization to `ρ = 1`).
-/
theorem prime_distance_factor_implies_prime_distance (h : primeDistanceFactor) :
    LambertDigits.PrimeInputs.primeDistance := by
  obtain ⟨c₁, hc₁, hP⟩ := h 1 zero_lt_one
  refine ⟨c₁, hc₁, ?_⟩
  intro A hA
  obtain ⟨X₀, hX₀, hPX⟩ := hP A hA
  refine ⟨X₀, hX₀, ?_⟩
  intro X hX g ϑ hg
  apply hPX X hX g ϑ hg.1 hg.2.1
  intro k
  simpa only [one_mul] using hg.2.2 k

/-- Antitonicity of `M(g; Z, Q)` in the modulus bound `Q`: a smaller `Q`
shrinks the set over which the infimum is taken. -/
theorem M_antitone_Q {g : ℕ → ℂ} (hg : ∀ n : ℕ, ‖g n‖ ≤ 1)
    {Z Q₁ Q₂ : ℝ} (hZ : 0 ≤ Z) (hQ₁ : 1 ≤ Q₁) (hQ : Q₁ ≤ Q₂) :
    LambertDigits.PrimeInputs.M g Z Q₂ ≤ LambertDigits.PrimeInputs.M g Z Q₁ := by
  apply csInf_le_csInf
  · refine ⟨0, ?_⟩
    rintro d ⟨q, _, _, χ, t, _, rfl⟩
    exact Finset.sum_nonneg (fun p _ => LambertDigits.PrimeInputs.distance_summand_nonneg hg χ t p)
  · refine ⟨LambertDigits.PrimeInputs.distanceSquare g (1 : DirichletCharacter ℂ 1) 0 Z,
      1, le_rfl, by simpa using hQ₁, (1 : DirichletCharacter ℂ 1), 0, by simpa using hZ, rfl⟩
  · rintro d ⟨q, hq1, hqQ₁, χ, t, ht, rfl⟩
    exact ⟨q, hq1, hqQ₁.trans hQ, χ, t, ht, rfl⟩

#print axioms prime_distance_factor_of_blocks
#print axioms prime_distance_factor_implies_prime_distance
#print axioms M_antitone_Q

end LambertDigits.Correlation.Logarithmic
