import LambertDigits.PrimeInputs.PrimeBlockDistance
import LambertDigits.PrimeInputs.PrimePhases

/-!
# The elementary principal-character case: |t| < (log X)^(-1/2)

The proof uses only Jordan, the cosine Lipschitz bound, Mertens and
elementary real-power rules. Higher prime powers and prime values
below λ^A do not occur.
-/

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology

namespace LambertDigits.PrimeInputs

@[simp] theorem star_archPhase (t : ℝ) (n : ℕ) :
    star (archPhase t n) = archPhase (-t) n := by
  change (starRingEnd ℂ) (Complex.exp (((t * Real.log (n : ℝ) : ℝ) : ℂ) * Complex.I)) = _
  rw [← Complex.exp_conj]
  unfold archPhase
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I,
    Complex.ofReal_mul, Complex.ofReal_neg, neg_mul, mul_neg]

/-- The critical power identity turns δ²λ into exactly √λ. -/
theorem quarter_power_sq_mul {l : ℝ} (hl : 0 < l) :
    (l ^ (-1 / 4 : ℝ)) ^ (2 : ℕ) * l = Real.sqrt l := by
  rw [← Real.rpow_mul_natCast hl.le]
  norm_num
  rw [← Real.rpow_add_one hl.ne']
  norm_num
  exact (Real.sqrt_eq_rpow l).symm

theorem quarter_power_sq_mul_sqrt {l : ℝ} (hl : 0 < l) :
    (l ^ (-1 / 4 : ℝ)) ^ (2 : ℕ) * Real.sqrt l = 1 := by
  rw [← Real.rpow_mul_natCast hl.le, Real.sqrt_eq_rpow, ← Real.rpow_add hl]
  norm_num

/-- On the small block, the possible archimedean perturbation is smaller
than the quadratic frequency gap beyond an absolute threshold. -/
theorem eventually_small_phase_error :
    ∀ᶠ X : ℝ in atTop,
      (Real.log X) ^ (-1 / 4 : ℝ) ≤
        4 * ((LambertDigits.Collision.lambda X) ^ (-1 / 4 : ℝ)) ^ (2 : ℕ) := by
  have hlim : Tendsto (fun X : ℝ =>
      (LambertDigits.Collision.lambda X) ^ (1 / 2 : ℝ) *
        Real.exp (-(1 / 4 : ℝ) * LambertDigits.Collision.lambda X)) atTop (𝓝 0) :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 / 2) (1 / 4)
      (by norm_num)).comp lambda_tendsto
  filter_upwards [hlim.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 4)),
    lambda_tendsto.eventually_gt_atTop 0, eventually_gt_atTop (1 : ℝ)] with X hh hl hX
  have heq : (Real.log X) ^ (-1 / 4 : ℝ) =
      Real.exp (-(1 / 4 : ℝ) * LambertDigits.Collision.lambda X) := by
    rw [log_rpow_eq_exp_lambda hX]
    norm_num
  rw [← Real.sqrt_eq_rpow] at hh
  have hpow := quarter_power_sq_mul_sqrt hl
  have hδ : 0 ≤ ((LambertDigits.Collision.lambda X) ^ (-1 / 4 : ℝ)) ^ (2 : ℕ) := sq_nonneg _
  have hmul := mul_le_mul_of_nonneg_right hh hδ
  rw [heq]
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

/-- The perturbation `t log p` on the small block has the size
`(log X)^(-1/4)` stated in the paper. -/
theorem small_height_phase_bound {X t : ℝ} {p : ℕ}
    (hX : 1 < X) (hp : p.Prime)
    (ht : |t| ≤ (Real.log X) ^ (-1 / 2 : ℝ))
    (hpb : (p : ℝ) ≤ smallUpperBound X) :
    |(-t) * Real.log (p : ℝ)| ≤ (Real.log X) ^ (-1 / 4 : ℝ) := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hlogp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg hp1
  have hlogpup : Real.log (p : ℝ) ≤ (Real.log X) ^ (1 / 4 : ℝ) := by
    have h := Real.log_le_log (by exact_mod_cast hp.pos) hpb
    simpa only [smallUpperBound, Real.log_exp] using h
  rw [abs_mul, abs_neg, abs_of_nonneg hlogp]
  calc
    |t| * Real.log (p : ℝ) ≤
        (Real.log X) ^ (-1 / 2 : ℝ) * (Real.log X) ^ (1 / 4 : ℝ) :=
      mul_le_mul ht hlogpup hlogp (Real.rpow_nonneg (Real.log_pos hX).le _)
    _ = (Real.log X) ^ (-1 / 4 : ℝ) := by
      rw [← Real.rpow_add (Real.log_pos hX)]
      norm_num

/-- The entire elementary principal-character case under explicit scale
conditions to be established eventually in the later argument. -/
theorem principal_small_distance_lower
    {A X : ℝ} {g : ℕ → ℂ} {θ t : ℝ} {q : ℕ}
    (hprime : primeValueHypothesis A X g θ) (hX : 1 < X)
    (hl : 0 < LambertDigits.Collision.lambda X) (hq : 1 ≤ q)
    (hqQ : (q : ℝ) ≤ modulusBound X)
    (hAQ : (LambertDigits.Collision.lambda X) ^ A ≤ modulusBound X)
    (hupper : smallUpperBound X ≤ X ^ (2 : ℕ))
    (hmass : LambertDigits.Collision.lambda X / 8 ≤
      LambertDigits.Arithmetic.Model.primeWindow (modulusBound X) (smallUpperBound X))
    (herror : (Real.log X) ^ (-1 / 4 : ℝ) ≤
      4 * ((LambertDigits.Collision.lambda X) ^ (-1 / 4 : ℝ)) ^ (2 : ℕ))
    (ht : |t| ≤ (Real.log X) ^ (-1 / 2 : ℝ)) :
    Real.sqrt (LambertDigits.Collision.lambda X) / 2 ≤
      distanceSquare g (1 : DirichletCharacter ℂ q) t (X ^ (2 : ℕ)) := by
  let δ : ℝ := (LambertDigits.Collision.lambda X) ^ (-1 / 4 : ℝ)
  let P := (⌊smallUpperBound X⌋₊).primesLE.filter
    (fun p : ℕ => modulusBound X < (p : ℝ))
  have hP : P ⊆ (⌊X ^ (2 : ℕ)⌋₊).primesLE :=
    fun p hp => Nat.primesLE_mono (Nat.floor_mono hupper) (mem_filter.mp hp).1
  have hpoint : ∀ p ∈ P, (4 * δ ^ (2 : ℕ)) / (p : ℝ) ≤
      distanceSummand g (1 : DirichletCharacter ℂ q) t p := by
    intro p hp
    obtain ⟨hp', hQp⟩ := mem_filter.mp hp
    obtain ⟨hpbound, hpp⟩ := Nat.mem_primesLE.mp hp'
    have hpb : (p : ℝ) ≤ smallUpperBound X :=
      (Nat.le_floor_iff' hpp.ne_zero).mp hpbound
    have hpq : q < p := by exact_mod_cast hqQ.trans_lt hQp
    have hg : g p = LambertDigits.Collision.ePhase θ :=
      hprime.2.1 p hpp (hAQ.trans_lt hQp) (hpb.trans hupper)
    rw [distanceSummand, hg, principal_prime_eq_one hq hpp hpq, one_mul, star_archPhase]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg p)
    exact phase_re_perturbation_lower (Real.rpow_nonneg hl.le _) hprime.2.2
      ((small_height_phase_bound hX hpp ht hpb).trans herror)
  have hsum := Finset.sum_le_sum hpoint
  have hmass' : (4 * δ ^ (2 : ℕ)) * LambertDigits.Arithmetic.Model.primeWindow
      (modulusBound X) (smallUpperBound X) ≤
      ∑ p ∈ P, distanceSummand g (1 : DirichletCharacter ℂ q) t p := by
    simpa only [LambertDigits.Arithmetic.Model.primeWindow, P, div_eq_mul_inv, Finset.mul_sum] using hsum
  have hlower : Real.sqrt (LambertDigits.Collision.lambda X) / 2 ≤
      (4 * δ ^ (2 : ℕ)) * LambertDigits.Arithmetic.Model.primeWindow
        (modulusBound X) (smallUpperBound X) := by
    have hh := mul_le_mul_of_nonneg_left hmass (by positivity : 0 ≤ 4 * δ ^ (2 : ℕ))
    have hident : δ ^ (2 : ℕ) * LambertDigits.Collision.lambda X = Real.sqrt (LambertDigits.Collision.lambda X) :=
      quarter_power_sq_mul hl
    nlinarith
  exact hlower.trans (hmass'.trans
    (sum_distance_summand_le_distance_square hprime.1.1 _ t _ P hP))

#print axioms eventually_small_phase_error
#print axioms principal_small_distance_lower

end LambertDigits.PrimeInputs
