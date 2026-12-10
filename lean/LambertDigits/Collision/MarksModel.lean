import LambertDigits.Collision.TwoShiftModel
import LambertDigits.Collision.MarksDecomposition

/-! # The conditional two-shift model for the actual periodic mark

The periodic
modulus is literally the existing modulus from Lemma. An elementary
factorial bound establishes its admissibility at every inner scale u≥√X.
All parameters remain tied to the fixed outer X; the coupling is supplied
separately for each residue class.
-/

noncomputable section
open Filter Finset
open scoped BigOperators Topology Classical

namespace LambertDigits.Collision

set_option backward.isDefEq.respectTransparency false

def marksModulus (X : ℝ) : ℕ := LambertDigits.Digits.Laws.markPeriod (P X)

theorem marks_modulus_pos (X : ℝ) : 0 < marksModulus X :=
  LambertDigits.Digits.Laws.markPeriod_pos (P X)

theorem log_markPeriod_le {K : ℕ} (hK : 1 ≤ K) :
    Real.log (LambertDigits.Digits.Laws.markPeriod K : ℝ) ≤ 4 * (K : ℝ) ^ 3 := by
  have hKR : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hfac : (K.factorial : ℝ) ≤ (K : ℝ) ^ K := by
    exact_mod_cast Nat.factorial_le_pow K
  have hfac0 : (0 : ℝ) < K.factorial := by exact_mod_cast Nat.factorial_pos K
  have hf := Real.log_le_log hfac0 hfac
  rw [Real.log_pow] at hf
  have hlog : Real.log (K.factorial : ℝ) ≤ (K : ℝ) ^ 2 := by
    calc
      _ ≤ (K : ℝ) * Real.log K := hf
      _ ≤ (K : ℝ) * K := mul_le_mul_of_nonneg_left
        (Real.log_le_self (Nat.cast_nonneg K)) (Nat.cast_nonneg K)
      _ = _ := by ring
  simp only [LambertDigits.Digits.Laws.markPeriod, Nat.cast_pow, Real.log_pow,
    Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  calc
    (2 * (K : ℝ) + 2) * Real.log K.factorial ≤
        (2 * (K : ℝ) + 2) * (K : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    _ ≤ 4 * (K : ℝ) ^ 3 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hKR) (sq_nonneg (K : ℝ))]

theorem log_marks_modulus_le {X : ℝ} (hlam : 1 ≤ lambda X) :
    Real.log (marksModulus X : ℝ) ≤ 32 * lambda X ^ 36 := by
  have hlam0 : 0 < lambda X := by linarith
  have hpow : (1 : ℝ) ≤ lambda X ^ 12 := one_le_pow₀ hlam
  have hP1 : (1 : ℝ) ≤ P X := hpow.trans (Nat.le_ceil (lambda X ^ 12))
  have hPN : 1 ≤ P X := by exact_mod_cast hP1
  have hceil := Nat.ceil_lt_add_one (show 0 ≤ lambda X ^ 12 by positivity)
  change (P X : ℝ) < lambda X ^ 12 + 1 at hceil
  have hP : (P X : ℝ) ≤ 2 * lambda X ^ 12 := by linarith
  calc
    _ ≤ 4 * (P X : ℝ) ^ 3 := log_markPeriod_le hPN
    _ ≤ 4 * (2 * lambda X ^ 12) ^ 3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hP 3)
        (by norm_num)
    _ = _ := by ring

/-- The actual mark modulus is smaller than every fixed positive power
of every inner scale. This is an established growth comparison,
not an additional model asymptotic. -/
theorem marks_modulus_le_u_rpow (a : ℝ) (ha : 0 < a) :
    ∀ᶠ X : ℝ in atTop, ∀ u : ℝ, Real.sqrt X ≤ u →
      (marksModulus X : ℝ) ≤ u ^ a := by
  filter_upwards [lambda_tendsto.eventually_ge_atTop 1,
    eventually_gt_atTop (1 : ℝ),
    ((Real.tendsto_exp_div_pow_atTop 36).comp lambda_tendsto).eventually_ge_atTop (64 / a)]
    with X hlam hX hexp
  intro u hu
  have hlam0 : 0 < lambda X := by linarith
  have hX0 : 0 < X := by linarith
  have hsqrt : 0 < Real.sqrt X := Real.sqrt_pos.mpr hX0
  have hu0 : 0 < u := hsqrt.trans_le hu
  have hpow : (64 / a) * lambda X ^ 36 ≤ Real.exp (lambda X) :=
    (le_div_iff₀ (pow_pos hlam0 36)).mp hexp
  rw [show Real.exp (lambda X) = Real.log X from Real.exp_log (Real.log_pos hX)] at hpow
  have hlogscale : 64 * lambda X ^ 36 ≤ a * Real.log X := by
    calc
      _ = a * ((64 / a) * lambda X ^ 36) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow ha.le
  have hlogu := Real.log_le_log hsqrt hu
  rw [Real.log_sqrt hX0.le] at hlogu
  have hlogQ : Real.log (marksModulus X : ℝ) ≤ a * Real.log u := by
    calc
      _ ≤ 32 * lambda X ^ 36 := log_marks_modulus_le hlam
      _ ≤ a * (Real.log X / 2) := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left hlogu ha.le
  have hQpos : (0 : ℝ) < marksModulus X := by exact_mod_cast marks_modulus_pos X
  rw [Real.rpow_def_of_pos hu0]
  calc
    (marksModulus X : ℝ) = Real.exp (Real.log (marksModulus X : ℝ)) :=
      (Real.exp_log hQpos).symm
    _ ≤ Real.exp (a * Real.log u) := Real.exp_le_exp.mpr hlogQ
    _ = _ := by rw [mul_comm a]

theorem eventually_four_marks_modulus_le_u :
    ∀ᶠ X : ℝ in atTop, ∀ u : ℝ, Real.sqrt X ≤ u →
      4 * (marksModulus X : ℝ) ≤ u := by
  filter_upwards [marks_modulus_le_u_rpow (1 / 2) (by norm_num),
    Real.tendsto_sqrt_atTop.eventually_ge_atTop 16] with X hQ hX
  intro u hu
  have hu16 : 16 ≤ u := hX.trans hu
  have hu0 : 0 ≤ u := by linarith
  have hQ' : (marksModulus X : ℝ) ≤ Real.sqrt u := by
    simpa only [Real.sqrt_eq_rpow] using hQ u hu
  have hs : 4 ≤ Real.sqrt u := by
    have he : Real.sqrt (16 : ℝ) = 4 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
    simpa only [he] using Real.sqrt_le_sqrt hu16
  have hsu : 4 * Real.sqrt u ≤ u := by
    nlinarith [Real.sq_sqrt hu0,
      mul_nonneg (sub_nonneg.mpr hs) (Real.sqrt_nonneg u)]
  linarith

/-- Lemma on each residue class of the actual mark modulus.
-/
theorem marks_count_coupling (hModell : LambertDigits.Arithmetic.Model.modelLemma26Uniform) :
    ∀ᶠ X : ℝ in atTop, ∀ u ∈ Set.Icc (Real.sqrt X) X,
      ∀ b : ℕ, 1 ≤ b → b ≤ H X → ∀ s : Fin (marksModulus X),
        Nonempty (LambertDigits.Arithmetic.Model.ModelImport.CountCoupling u (lambda X) (marksModulus X)
          (twoShiftSet b) (twoShiftPrimeWindow X u) s) := by
  obtain ⟨N0, xi0, _hN0, _hxi0, hUniform⟩ := hModell
  filter_upwards [Real.tendsto_sqrt_atTop.eventually_ge_atTop (max N0 2),
    lambda_tendsto.eventually_ge_atTop (max xi0 2),
    eventually_lambda_le_two_loglog_u,
    marks_modulus_le_u_rpow (1 / 8) (by norm_num)] with X hsqrt hlam hlog hQ
  intro u hu b hb hbH s
  have huN : N0 ≤ u := (le_max_left N0 2).trans (hsqrt.trans hu.1)
  have hu2 : 2 ≤ u := (le_max_right N0 2).trans (hsqrt.trans hu.1)
  have hxi : xi0 ≤ lambda X := (le_max_left xi0 2).trans hlam
  have hlam2 : 2 ≤ lambda X := (le_max_right xi0 2).trans hlam
  obtain ⟨hT, hdiam⟩ := two_shift_parameter hlam2 hb hbH
  refine hUniform u (lambda X) huN hxi (hlog u hu.1) (marksModulus X)
    (marks_modulus_pos X) (hQ u hu.1)
    (twoShiftSet b) (twoShiftPrimeWindow X u) hT hdiam ?_ s
  intro p hp
  obtain ⟨hprime, hlow, hhigh, _⟩ := two_shift_prime_window_mem (by linarith) hp
  have hP : P X < p := (Finset.mem_filter.mp hp).2
  exact ⟨hprime, hlow, hhigh, prime_coprime_markPeriod hprime hP⟩

theorem marks_sample_nonempty {X u : ℝ} (hu : 4 * (marksModulus X : ℝ) ≤ u)
    (s : Fin (marksModulus X)) :
    (LambertDigits.Arithmetic.Model.ModelImport.probe u (marksModulus X) s).Nonempty := by
  apply LambertDigits.Arithmetic.Model.initial_class_nonempty (marks_modulus_pos X)
  linarith [show (0 : ℝ) ≤ marksModulus X from Nat.cast_nonneg _]

#print axioms marks_modulus_le_u_rpow
#print axioms marks_count_coupling

end LambertDigits.Collision
