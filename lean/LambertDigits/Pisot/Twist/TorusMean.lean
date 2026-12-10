import LambertDigits.Pisot.Twist.PeriodicApproximation
import LambertDigits.Pisot.Twist.FiniteOrbits

/-! # Mean-periodic images and rational perturbations

The rational perturbation is approximated by a genuinely finite residue
orbit. No assertion about arbitrary real scalar invariance is used.
-/

noncomputable section
open Filter Finset LambertDigits.Pisot.Geometry
open scoped Topology BigOperators Matrix

namespace LambertDigits.Pisot.Twist

theorem meanPeriodicApproximation_map_lipschitz
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (T : UnitAddTorus ι → UnitAddTorus κ) {K : ℝ} (hK : 0 ≤ K)
    (hT : ∀ x y, dist (T x) (T y) ≤ K * dist x y)
    {x : ℕ → UnitAddTorus ι} (hx : MeanPeriodicApproximation x) :
    MeanPeriodicApproximation (fun n => T (x n)) := by
  intro ε hε
  obtain ⟨h, hh, p, hp, hmean⟩ := hx (ε / (K + 1)) (by positivity)
  refine ⟨h, hh, fun n => T (p n), fun n => congrArg T (hp n), ?_⟩
  filter_upwards [hmean] with N hN
  have hle : torusMeanDistance (fun n => T (x n)) (fun n => T (p n)) N ≤
      K * torusMeanDistance x p N := by
    unfold torusMeanDistance
    rw [← mul_div_assoc, mul_sum]
    exact div_le_div_of_nonneg_right (sum_le_sum fun n _ => hT (x n) (p n))
      (Nat.cast_nonneg N)
  have hd : K * (ε / (K + 1)) < ε := by
    have hk1 : 0 < K + 1 := by linarith
    rw [← mul_div_assoc, div_lt_iff₀ hk1]
    nlinarith
  exact hle.trans_lt ((mul_le_mul_of_nonneg_left hN.le hK).trans_lt hd)

theorem integerTorusEndomorphism_dist_le {q : ℕ}
    (S : Matrix (Fin q) (Fin q) ℤ) (x y : UnitAddTorus (Fin q)) :
    dist (integerTorusEndomorphism S x) (integerTorusEndomorphism S y) ≤
      (∑ i, ∑ j, ‖S i j‖) * dist x y := by
  apply (dist_pi_le_iff (mul_nonneg
    (sum_nonneg fun i _ => sum_nonneg fun j _ => norm_nonneg _) dist_nonneg)).mpr
  intro i
  change dist (∑ j, S i j • x j) (∑ j, S i j • y j) ≤ _
  calc
    _ ≤ ∑ j, dist (S i j • x j) (S i j • y j) := dist_sum_sum_le _ _ _
    _ ≤ ∑ j, ‖S i j‖ * dist x y := by
      apply sum_le_sum
      intro j _
      rw [dist_eq_norm, ← smul_sub]
      exact (norm_zsmul_le _ _).trans
        (mul_le_mul_of_nonneg_left (by simpa only [dist_eq_norm] using
          (dist_le_pi_dist x y j)) (norm_nonneg _))
    _ = (∑ j, ‖S i j‖) * dist x y := by rw [sum_mul]
    _ ≤ (∑ i, ∑ j, ‖S i j‖) * dist x y :=
      mul_le_mul_of_nonneg_right
        (single_le_sum (fun i _ => sum_nonneg fun j _ => norm_nonneg _) (mem_univ i))
        dist_nonneg

theorem meanPeriodicApproximation_integerTorusEndomorphism {q : ℕ}
    (S : Matrix (Fin q) (Fin q) ℤ) {x : ℕ → UnitAddTorus (Fin q)}
    (hx : MeanPeriodicApproximation x) :
    MeanPeriodicApproximation (fun n => integerTorusEndomorphism S (x n)) :=
  meanPeriodicApproximation_map_lipschitz _
    (sum_nonneg fun i _ => sum_nonneg fun j _ => norm_nonneg _)
    (integerTorusEndomorphism_dist_le S) hx

theorem meanPeriodicApproximation_finite_iterate
    {α ι : Type*} [Finite α] [Fintype ι]
    (f : α → α) (a : α) (L : α → UnitAddTorus ι) :
    MeanPeriodicApproximation (fun n => L (f^[n] a)) := by
  obtain ⟨h, hh, p, hp, he⟩ := exists_periodic_eventually_eq_iterate f a
  have hperiodic : MeanPeriodicApproximation (fun n => L (p n)) := by
    intro ε hε
    refine ⟨h, hh, fun n => L (p n), fun n => congrArg L (hp n), ?_⟩
    filter_upwards [] with N
    simpa only [torusMeanDistance, dist_self, sum_const_zero, zero_div] using hε
  apply hperiodic.of_tendsto_dist_zero
  apply tendsto_const_nhds.congr'
  filter_upwards [he] with n hn
  simp [hn]

theorem integerTorusEndomorphism_iterate_real_powers {q : ℕ}
    (S : Matrix (Fin q) (Fin q) ℤ) (x : Fin q → ℝ) (n : ℕ) :
    (fun y => integerTorusEndomorphism S y)^[n] (torusQuotient x) =
      torusQuotient (S.map (Int.castRingHom ℝ) ^ n *ᵥ x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih,
      integerTorusEndomorphism_torusQuotient, pow_succ', Matrix.mulVec_mulVec]

def finiteTorusEmbedding (q N : ℕ) [NeZero N] (z : Fin q → ZMod N) :
    UnitAddTorus (Fin q) := fun i => ZMod.toAddCircle (z i)

theorem meanPeriodicApproximation_rational_matrix_orbit {q : ℕ}
    (S : Matrix (Fin q) (Fin q) ℤ) (v : Fin q → ℤ) (r : ℚ) :
    MeanPeriodicApproximation (fun n =>
      torusQuotient (S.map (Int.castRingHom ℝ) ^ n *ᵥ
        ((r : ℝ) • (fun i => (v i : ℝ))))) := by
  let N := r.den
  letI : NeZero N := ⟨r.den_ne_zero⟩
  let T : (Fin q → ZMod N) → (Fin q → ZMod N) :=
    fun z i => ∑ j, S i j • z j
  let L := finiteTorusEmbedding q N
  let z : Fin q → ZMod N := fun i => ((r.num * v i : ℤ) : ZMod N)
  have hL (a : Fin q → ZMod N) : integerTorusEndomorphism S (L a) = L (T a) := by
    ext i
    simp only [integerTorusEndomorphism, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      L, finiteTorusEmbedding, T, map_sum, map_zsmul]
  have hz : L z = torusQuotient ((r : ℝ) • (fun i => (v i : ℝ))) := by
    ext i
    change ZMod.toAddCircle (((r.num * v i : ℤ) : ZMod N)) =
      (((r : ℝ) * (v i : ℝ) : ℝ) : UnitAddCircle)
    rw [ZMod.toAddCircle_intCast]
    apply congrArg (fun s : ℝ => (s : UnitAddCircle))
    simp only [Int.cast_mul, Rat.cast_def, N]
    ring
  have hi (n : ℕ) : (fun a => integerTorusEndomorphism S a)^[n] (L z) =
      L (T^[n] z) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, hL,
        Function.iterate_succ_apply']
  have he (n : ℕ) : L (T^[n] z) = torusQuotient
      (S.map (Int.castRingHom ℝ) ^ n *ᵥ ((r : ℝ) • (fun i => (v i : ℝ)))) := by
    rw [← hi, hz, integerTorusEndomorphism_iterate_real_powers]
  simpa only [he] using meanPeriodicApproximation_finite_iterate T z L

end LambertDigits.Pisot.Twist

#print axioms LambertDigits.Pisot.Twist.meanPeriodicApproximation_integerTorusEndomorphism
#print axioms LambertDigits.Pisot.Twist.meanPeriodicApproximation_rational_matrix_orbit
