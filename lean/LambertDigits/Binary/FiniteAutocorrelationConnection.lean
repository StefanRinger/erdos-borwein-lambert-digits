import LambertDigits.Binary.FiniteAutocorrelation

/-!
# Finite phase correlations on the actual initial source classes

The period-divisibility threshold is independent of the pair distance and
of the source position. Thus the exact pair mean below is simultaneous in
both parameters, as required by the scaled proxy collision sum.
-/

noncomputable section
open Filter Finset
open scoped BigOperators Topology Classical

namespace LambertDigits.Binary.FiniteAutocorrelation
open LambertDigits.Arithmetic.Model.PaperParameter

variable {t M : ℕ} [NeZero M]

theorem phaseDensity_eq_zero_of_phase_ne (f : ℕ → ℝ) (ξ ζ : Fin t)
    (hphase : ∀ n, f n ≠ 0 → n % t = ξ.val) (hne : ζ ≠ ξ) :
    phaseDensity f t M ζ = 0 := by
  have hf (a : ZMod M) : fiberWeight f t M ζ a = 0 := by
    by_contra hn
    have hm := hphase (ζ.val + t * a.val) hn
    have hmod : (ζ.val + t * a.val) % t = ζ.val := by
      simp only [Nat.add_mod, Nat.mul_mod_right, add_zero, Nat.mod_eq_of_lt ζ.isLt]
    rw [hmod] at hm
    exact hne (Fin.ext hm)
  simp only [phaseDensity, hf, sum_const_zero, mul_zero]

theorem phaseDensity_eq_full_sourceMean (f : ℕ → ℝ) (ξ : Fin t)
    (hphase : ∀ n, f n ≠ 0 → n % t = ξ.val) :
    phaseDensity f t M ξ = LambertDigits.Arithmetic.Model.residueAverage (t * M) f := by
  rw [phaseDensity_nat_sourceMean]
  have heq : (fun n => if n % t = ξ.val then f n else 0) = f := by
    funext n
    by_cases hn : n % t = ξ.val
    · simp only [hn, if_true]
    · have hf : f n = 0 := by
        by_contra hne
        exact hn (hphase n hne)
      simp only [hn, if_false, hf]
  rw [heq]

/-- When the finite label already contains its source phase, the collision
mean is exactly `t` times the square of its unconditioned source density. -/
theorem phaseCorrelation_periodMean_single_phase (f : ℕ → ℝ) (ht : 0 < t)
    (ξ : Fin t) (hphase : ∀ n, f n ≠ 0 → n % t = ξ.val) :
    LambertDigits.Collision.periodicWeightMean M (phaseCorrelation f t M) =
      ((t : ℝ) * (LambertDigits.Arithmetic.Model.residueAverage (t * M) f) ^ 2 : ℝ) := by
  rw [phaseCorrelation_periodMean f ht]
  have hs : (∑ ζ : Fin t, phaseDensity f t M ζ ^ 2) = phaseDensity f t M ξ ^ 2 := by
    apply sum_eq_single ξ
    · intro ζ hζ hne
      rw [phaseDensity_eq_zero_of_phase_ne f ξ ζ hphase hne, zero_pow (by decide : 2 ≠ 0)]
    · simp
  rw [hs, phaseDensity_eq_full_sourceMean f ξ hphase]

def initialSourcePairMean (f : ℕ → ℝ) (t : ℕ) (Y : ℝ) (d j b : ℕ) : ℝ :=
  ∑ s : Fin (Q Y), initialWeight Y s *
    (f (LambertDigits.Arithmetic.Model.coverIndex d s.val + j) *
      f (LambertDigits.Arithmetic.Model.coverIndex d s.val + j + t * b))

/-- Exact pair means at one scale whose quotient modulus contains the
fixed source period. No restriction on the pair distance is needed. -/
theorem initialSourcePairMean_eq_phaseCorrelation (f : ℕ → ℝ) (ht : 0 < t)
    (hper : Function.Periodic f (t * M)) (Y : ℝ) {d : ℕ}
    (hd : 0 < d) (hdQ : d ∣ Q Y) (hLQ : t * M ∣ Q Y / d) (j b : ℕ) :
    initialSourcePairMean f t Y d j b = phaseCorrelationReal f t M (b : ZMod M) := by
  let F : ℕ → ℝ := fun n => f n * f (n + t * b)
  have hL : 0 < t * M := Nat.mul_pos ht (Nat.pos_of_ne_zero (NeZero.ne M))
  have hF : Function.Periodic F (t * M) := by
    intro n
    dsimp [F]
    rw [hper n]
    congr 1
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hper (n + t * b)
  have hFM : Function.Periodic F (Q Y / d) := by
    obtain ⟨m, hm⟩ := hLQ
    rw [hm]
    simpa only [Nat.cast_id, Nat.mul_comm] using hF.nat_mul m
  have hQd : 0 < Q Y / d := Nat.div_pos (Nat.le_of_dvd (Q_pos Y) hdQ) hd
  calc
    _ = LambertDigits.Arithmetic.Model.residueAverage (Q Y) (fun s => F (LambertDigits.Arithmetic.Model.coverIndex d s + j)) := by
      unfold initialSourcePairMean
      change (∑ s : Fin (Q Y), (Q Y : ℝ)⁻¹ * F (LambertDigits.Arithmetic.Model.coverIndex d s.val + j)) = _
      rw [← mul_sum, Fin.sum_univ_eq_sum_range (fun s => F (LambertDigits.Arithmetic.Model.coverIndex d s + j))]
      simp only [LambertDigits.Arithmetic.Model.residueAverage, div_eq_mul_inv, mul_comm]
    _ = LambertDigits.Arithmetic.Model.residueAverage (Q Y / d) F :=
      LambertDigits.Poisson.Hits.residue_average_cover_index (Q_pos Y) hd hdQ F hFM j
    _ = LambertDigits.Arithmetic.Model.residueAverage (t * M) F := by
      simpa only [Nat.add_zero] using LambertDigits.Arithmetic.Model.residueAverage_period_dvd hL hQd hLQ F hF 0
    _ = _ := (phaseCorrelation_nat_sourceMean f hper b).symm

/-- The same eventual set works for every allowed dilation, every source
position and every natural pair distance. -/
theorem initialSourcePairMean_eventually_exact (f : ℕ → ℝ) (ht : 0 < t)
    (hper : Function.Periodic f (t * M)) :
    ∀ᶠ Y : ℝ in atTop, ∀ d : ℕ, 0 < d → d ≤ D Y → ∀ j b : ℕ,
      initialSourcePairMean f t Y d j b = phaseCorrelationReal f t M (b : ZMod M) := by
  have hL : 0 < t * M := Nat.mul_pos ht (Nat.pos_of_ne_zero (NeZero.ne M))
  obtain ⟨Y₀, hY₀⟩ := dvd_q_threshold
  filter_upwards [eventually_ge_atTop Y₀, LambertDigits.Poisson.Hits.fixedPeriod_dvd_quotient_eventually (t * M) hL]
    with Y hY hdiv
  intro d hd hdD j b
  have hD : 0 < D Y := D_pos Y
  exact initialSourcePairMean_eq_phaseCorrelation f ht hper Y hd
    (hY₀ Y hY d hd (by nlinarith)) (hdiv d hd hdD) j b

#print axioms phaseCorrelation_periodMean_single_phase
#print axioms initialSourcePairMean_eventually_exact

end LambertDigits.Binary.FiniteAutocorrelation
