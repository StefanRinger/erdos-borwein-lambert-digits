import LambertDigits.Collision.FrequencyRates
import LambertDigits.Collision.ScalesParameter
import LambertDigits.Arithmetic.Model.Assumptions
import LambertDigits.Arithmetic.Model.CouplingLift

/-! # The two-shift model at fixed outer X

The model lemma is applied with
`N=u`, `ξ=λ(X)` and shifts `0,b`. For unmarked statistics, `Q=1`
suffices. The upper window endpoint depends on `u`, while `λ` depends
explicitly on the fixed outer `X`. The subsequent lift to the actual
source preserves both marginals and the entire discrepancy probability.
-/

noncomputable section
open Filter Finset
open scoped BigOperators Topology Classical

namespace LambertDigits.Collision

set_option backward.isDefEq.respectTransparency false

def twoShiftSet (b : ℕ) : Finset ℕ := {0, b}

def twoShiftPrimeWindow (X u : ℝ) : Finset ℕ :=
  (⌊u ^ ((lambda X ^ 4)⁻¹)⌋₊).primesLE.filter fun p => ⌈lambda X ^ 12⌉₊ < p

theorem mem_two_shift_set {b t : ℕ} :
    t ∈ twoShiftSet b ↔ t = 0 ∨ t = b := by
  simp [twoShiftSet]

theorem two_shift_set_card {b : ℕ} (hb : b ≠ 0) :
    (twoShiftSet b).card = 2 := by
  simp [twoShiftSet, Ne.symm hb]

theorem two_shift_prime_window_mem {X u : ℝ} (hu : 0 ≤ u) {p : ℕ}
    (hp : p ∈ twoShiftPrimeWindow X u) :
    p.Prime ∧ lambda X ^ 12 < (p : ℝ) ∧
      (p : ℝ) ≤ u ^ ((lambda X ^ 4)⁻¹) ∧ p.Coprime 1 := by
  obtain ⟨hpTop, hpLow⟩ := Finset.mem_filter.mp hp
  refine ⟨Nat.prime_of_mem_primesLE hpTop, ?_, ?_, by simp⟩
  · exact (Nat.le_ceil (lambda X ^ 12)).trans_lt (by exact_mod_cast hpLow)
  · exact (by exact_mod_cast Nat.le_of_mem_primesLE hpTop :
      (p : ℝ) ≤ (⌊u ^ ((lambda X ^ 4)⁻¹)⌋₊ : ℝ)).trans
      (Nat.floor_le (Real.rpow_nonneg hu _))

private theorem lambda_sqrt {X : ℝ} (hX : 1 < X) :
    lambda (Real.sqrt X) = lambda X + Real.log (1 / 2 : ℝ) := by
  simpa only [Real.sqrt_eq_rpow, LambertDigits.Arithmetic.Model.PaperParameter.lambda, lambda] using
    paperLambda_rpow hX (by norm_num : (0 : ℝ) < 1 / 2)

/-- The model bound is satisfied uniformly over the entire u window;
λ(u) is not substituted as a new model parameter. -/
theorem eventually_lambda_le_two_loglog_u :
    ∀ᶠ X : ℝ in atTop, ∀ u : ℝ, Real.sqrt X ≤ u →
      lambda X ≤ 2 * Real.log (Real.log u) := by
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    lambda_tendsto.eventually_ge_atTop (-2 * Real.log (1 / 2 : ℝ))]
    with X hX hlam
  intro u hu
  have hs : 1 < Real.sqrt X := by
    simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1) hX
  have hm : lambda (Real.sqrt X) ≤ Real.log (Real.log u) :=
    Real.log_le_log (Real.log_pos hs)
      (Real.log_le_log (lt_trans zero_lt_one hs) hu)
  rw [lambda_sqrt hX] at hm
  linarith

theorem two_shift_parameter {X : ℝ} (hlam : 2 ≤ lambda X)
    {b : ℕ} (hb : 1 ≤ b) (hbH : b ≤ H X) :
    ((twoShiftSet b).card : ℝ) ≤ lambda X ^ 3 ∧
      ∀ t ∈ twoShiftSet b, ∀ v ∈ twoShiftSet b,
        |(t : ℝ) - v| < lambda X ^ 12 := by
  have hlam0 : 0 < lambda X := by linarith
  have h3 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hlam 3
  have h10 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hlam 10
  norm_num at h3 h10
  have hceil := Nat.ceil_lt_add_one (sq_nonneg (lambda X))
  have hH : (H X : ℝ) < 2 * lambda X ^ 2 := by
    change (H X : ℝ) < lambda X ^ 2 + 1 at hceil
    have h2 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hlam 2
    norm_num at h2
    linarith
  have hdiam : (b : ℝ) < lambda X ^ 12 := by
    calc
      (b : ℝ) ≤ H X := by exact_mod_cast hbH
      _ < 2 * lambda X ^ 2 := hH
      _ < lambda X ^ 10 * lambda X ^ 2 :=
        mul_lt_mul_of_pos_right (by linarith) (sq_pos_of_pos hlam0)
      _ = lambda X ^ 12 := by ring
  refine ⟨?_, ?_⟩
  · rw [two_shift_set_card (by omega : b ≠ 0)]
    norm_num
    linarith
  · intro t ht v hv
    have htN : t ≤ b := by
      rcases mem_two_shift_set.mp ht with rfl | rfl <;> omega
    have hvN : v ≤ b := by
      rcases mem_two_shift_set.mp hv with rfl | rfl <;> omega
    have htR : (t : ℝ) ≤ b := by exact_mod_cast htN
    have hvR : (v : ℝ) ≤ b := by exact_mod_cast hvN
    have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    have hv0 : (0 : ℝ) ≤ v := Nat.cast_nonneg v
    have habs : |(t : ℝ) - v| ≤ (b : ℝ) :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    exact habs.trans_lt hdiam

/-- The literal model assumption gives the two independent Poisson counts
simultaneously uniformly in u and in the source gap b. -/
theorem two_shift_count_coupling (hModell : LambertDigits.Arithmetic.Model.modelLemma26Uniform) :
    ∀ᶠ X : ℝ in atTop, ∀ u ∈ Set.Icc (Real.sqrt X) X,
      ∀ b : ℕ, 1 ≤ b → b ≤ H X →
        Nonempty (LambertDigits.Arithmetic.Model.ModelImport.CountCoupling u (lambda X) 1
          (twoShiftSet b) (twoShiftPrimeWindow X u) 0) := by
  obtain ⟨N0, xi0, _hN0, _hxi0, hUniform⟩ := hModell
  filter_upwards [Real.tendsto_sqrt_atTop.eventually_ge_atTop (max N0 2),
    lambda_tendsto.eventually_ge_atTop (max xi0 2),
    eventually_lambda_le_two_loglog_u] with X hsqrt hlam hlog
  intro u hu b hb hbH
  have huN : N0 ≤ u := (le_max_left N0 2).trans (hsqrt.trans hu.1)
  have hu2 : 2 ≤ u := (le_max_right N0 2).trans (hsqrt.trans hu.1)
  have hxi : xi0 ≤ lambda X := (le_max_left xi0 2).trans hlam
  have hlam2 : 2 ≤ lambda X := (le_max_right xi0 2).trans hlam
  obtain ⟨hT, hdiam⟩ := two_shift_parameter hlam2 hb hbH
  have hQ : (1 : ℝ) ≤ u ^ (1 / 8 : ℝ) :=
    Real.one_le_rpow (by linarith) (by norm_num)
  exact hUniform u (lambda X) huN hxi (hlog u hu.1) 1 (by decide) (by simpa only [Nat.cast_one] using hQ)
    (twoShiftSet b) (twoShiftPrimeWindow X u) hT hdiam
    (fun _ hp => two_shift_prime_window_mem (by linarith) hp) 0

/-- The source adapter remains usable for each admissible Q. The Poisson
coordinates are not made independent of a remainder field. -/
def modelSourcesLift {N xi : ℝ} {Q : ℕ} {T P : Finset ℕ} {s : Fin Q}
    (C : LambertDigits.Arithmetic.Model.ModelImport.CountCoupling N xi Q T P s)
    (hS : (LambertDigits.Arithmetic.Model.ModelImport.probe N Q s).Nonempty) :
    LambertDigits.Arithmetic.Model.UniformFiberLift (LambertDigits.Arithmetic.Model.ModelImport.probe N Q s)
      (LambertDigits.Arithmetic.Model.ModelImport.count T P) C.law := by
  apply LambertDigits.Arithmetic.Model.uniformFiberLift _ hS
  intro v
  have hf : LambertDigits.Arithmetic.Model.fiberCount (LambertDigits.Arithmetic.Model.ModelImport.probe N Q s)
      (LambertDigits.Arithmetic.Model.ModelImport.count T P) v =
      (LambertDigits.Arithmetic.Model.ModelImport.countFiber N Q T P s v).card := by
    unfold LambertDigits.Arithmetic.Model.fiberCount LambertDigits.Arithmetic.Model.ModelImport.countFiber
    congr 1
    ext n
    simp only [Finset.mem_filter]
  rw [hf]
  exact C.arith_marginal v

theorem sample_one (u : ℝ) :
    LambertDigits.Arithmetic.Model.ModelImport.probe u 1 0 = LambertDigits.Arithmetic.Model.sample u := by
  unfold LambertDigits.Arithmetic.Model.ModelImport.probe LambertDigits.Arithmetic.Model.initialClass
  apply Finset.filter_eq_self.mpr
  intro n hn
  change n % 1 = (0 : ℕ) % 1
  simp only [Nat.mod_one]

theorem sample_one_nonempty {u : ℝ} (hu : 2 ≤ u) :
    (LambertDigits.Arithmetic.Model.ModelImport.probe u 1 0).Nonempty := by
  exact LambertDigits.Arithmetic.Model.initial_class_nonempty (by decide) (by simpa using hu)

#print axioms two_shift_count_coupling
#print axioms modelSourcesLift

end LambertDigits.Collision
