import LambertDigits.Binary.ProxyCollision
import LambertDigits.Binary.ScaledPoissonKernel
import LambertDigits.Collision.DistantPairs

/-!
# Large source gaps for the actual binary proxy height

The height is the integer `n-t*omega(n)` throughout, so there is no
truncated-natural-subtraction convention at small sources. A collision
at source gap greater than H forces omega at its later source to exceed
H/t. The existing exponential Omega moment then gives a uniform vanishing
far-pair error for every fixed positive t.
-/

noncomputable section
open Finset Filter Real
open scoped BigOperators Topology Classical

namespace LambertDigits.Binary.ProxyDistantPairs
open LambertDigits.Collision LambertDigits.Arithmetic.Model

def proxyPairs (t : ℕ) (S : Finset ℕ) : Finset (ℕ × ℕ) :=
  (S ×ˢ S).filter (fun p => p.1 < p.2 ∧ proxyHeight 1 t p.1 = proxyHeight 1 t p.2)

def farPairs (t : ℕ) (S : Finset ℕ) (K : ℕ) : Finset (ℕ × ℕ) :=
  (proxyPairs t S).filter (fun p => K < p.2 - p.1)

theorem collision_displacement {t p q : ℕ}
    (heq : proxyHeight 1 t p = proxyHeight 1 t q) : q ≤ p + t * omega q := by
  simp only [proxyHeight, Nat.div_one, Nat.cast_mul] at heq
  have hp : (0 : ℤ) ≤ (t : ℤ) * (LambertDigits.Digits.Laws.omega p : ℤ) := by positivity
  have hh : (q : ℤ) ≤ (p : ℤ) + (t : ℤ) * (LambertDigits.Digits.Laws.omega q : ℤ) := by omega
  exact_mod_cast hh

theorem collision_gap_le {t p q : ℕ}
    (heq : proxyHeight 1 t p = proxyHeight 1 t q) : q - p ≤ t * omega q := by
  have hh := collision_displacement heq
  omega

theorem earlier_collision_card_le (t : ℕ) (S : Finset ℕ) (U q : ℕ)
    (hq : 1 ≤ q) (hqU : q ≤ U) :
    (S.filter fun p => p < q ∧ proxyHeight 1 t p = proxyHeight 1 t q).card ≤
      t * Nat.log 2 U := by
  have hsub : (S.filter fun p => p < q ∧ proxyHeight 1 t p = proxyHeight 1 t q) ⊆
      Ico (q - t * Nat.log 2 U) q := by
    intro p hp
    obtain ⟨_, hpq, heq⟩ := mem_filter.mp hp
    have hd := collision_displacement heq
    have homega := Nat.mul_le_mul_left t
      ((omega_le_natLog (by omega : q ≠ 0)).trans (Nat.log_mono_right hqU))
    exact mem_Ico.mpr ⟨by omega, hpq⟩
  exact (card_le_card hsub).trans (by rw [Nat.card_Ico]; omega)

theorem farPairs_card_eq_sum (t : ℕ) (S : Finset ℕ) (K : ℕ) :
    (farPairs t S K).card = ∑ q ∈ S,
      (S.filter fun p => p < q ∧ proxyHeight 1 t p = proxyHeight 1 t q ∧ K < q - p).card := by
  simp only [farPairs, proxyPairs, filter_filter, card_filter, sum_product, and_assoc]
  rw [sum_comm]

theorem farPairs_card_le (t : ℕ) (S : Finset ℕ) (N K : ℕ)
    (hS : ∀ n ∈ S, 1 ≤ n ∧ n ≤ N) :
    (farPairs t S K).card ≤
      ((S.filter fun n => K / t < OmegaIn Set.univ n).card) * (t * Nat.log 2 N) := by
  rw [farPairs_card_eq_sum]
  calc
    _ ≤ ∑ q ∈ S, if K / t < OmegaIn Set.univ q then t * Nat.log 2 N else 0 := by
      apply sum_le_sum
      intro q hq
      by_cases hbad : K / t < OmegaIn Set.univ q
      · rw [if_pos hbad]
        refine (card_le_card ?_).trans (earlier_collision_card_le t S N q
          (hS q hq).1 (hS q hq).2)
        intro p hp
        exact mem_filter.mpr ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2.1,
          (mem_filter.mp hp).2.2.1⟩
      · rw [if_neg hbad]
        apply Nat.le_zero.mpr
        rw [card_eq_zero, eq_empty_iff_forall_notMem]
        intro p hp
        have hh := (mem_filter.mp hp).2
        have hgap := collision_gap_le hh.2.1
        have hΩ := Nat.mul_le_mul_left t (omega_le_OmegaIn_univ q)
        have hsmall := Nat.mul_le_mul_left t (Nat.le_of_not_gt hbad)
        have hdiv := Nat.mul_div_le K t
        omega
    _ = _ := by
      simp only [card_filter, sum_mul, ite_mul, one_mul, zero_mul]

theorem farPairs_moment_le (t : ℕ) (S : Finset ℕ) (N K : ℕ)
    (hS : ∀ n ∈ S, 1 ≤ n ∧ n ≤ N) {z : ℝ} (hz1 : 1 < z) (hz2 : z < 2) :
    ((farPairs t S K).card : ℝ) ≤
      (t : ℝ) * (Nat.log 2 N : ℝ) * z ^ (-((K / t : ℕ) : ℝ)) * (N : ℝ) *
        Real.exp ((z - 1) * ∑ p ∈ N.primesLE, (p : ℝ)⁻¹ + momentError z) := by
  have hcard : ((farPairs t S K).card : ℝ) ≤
      ((S.filter fun n => K / t < OmegaIn Set.univ n).card : ℝ) *
        ((t : ℝ) * (Nat.log 2 N : ℝ)) := by exact_mod_cast farPairs_card_le t S N K hS
  have htail := mul_le_mul_of_nonneg_right (omega_exception_card_le S N (K / t) hS hz1 hz2)
    (mul_nonneg (Nat.cast_nonneg t) (Nat.cast_nonneg (Nat.log 2 N)))
  exact hcard.trans (by convert htail using 1 <;> ring)

def farMean (t : ℕ) (X u : ℝ) : ℝ :=
  ((farPairs t (LambertDigits.Arithmetic.Model.sample u) (H X)).card : ℝ) / u

def farError (t : ℕ) (X : ℝ) : ℝ :=
  2 * (t : ℝ) * Real.logb 2 (2 * X) * (3 / 2 : ℝ) ^ (-((H X / t : ℕ) : ℝ)) *
    Real.exp ((1 / 2 : ℝ) * primeReciprocal (3 * X) + momentError (3 / 2))

theorem farMean_le (t : ℕ) {X u : ℝ} (hu : 1 ≤ u) (huX : u ≤ X) :
    farMean t X u ≤ farError t X := by
  have hu0 : 0 < u := by linarith
  let S : Finset ℕ := LambertDigits.Arithmetic.Model.sample u
  let N : ℕ := ⌊2 * u⌋₊
  have hS : ∀ n ∈ S, 1 ≤ n ∧ n ≤ N := by
    intro n hn
    have hh := mem_Ioc.mp hn
    exact ⟨by omega, hh.2⟩
  have hN : 1 ≤ N := by
    have hh := Nat.floor_mono (show (1 : ℝ) ≤ 2 * u by linarith)
    simpa only [Nat.floor_one] using hh
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hNle : (N : ℝ) ≤ 2 * u := Nat.floor_le (by positivity)
  have hlog : (Nat.log 2 N : ℝ) ≤ Real.logb 2 (2 * X) :=
    (Real.natLog_le_logb N 2).trans
      (Real.logb_le_logb_of_le (by norm_num) hNpos (by linarith))
  have hlog0 : 0 ≤ Real.logb 2 (2 * X) := Real.logb_nonneg (by norm_num) (by linarith)
  have hpsum : (∑ p ∈ N.primesLE, (p : ℝ)⁻¹) ≤ primeReciprocal (3 * X) := by
    change primeReciprocal (2 * u) ≤ primeReciprocal (3 * X)
    exact prime_reciprocal_mono_far (by linarith)
  have hexp :
      Real.exp (((3 / 2 : ℝ) - 1) * ∑ p ∈ N.primesLE, (p : ℝ)⁻¹ + momentError (3 / 2)) ≤
      Real.exp ((1 / 2 : ℝ) * primeReciprocal (3 * X) + momentError (3 / 2)) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  have hz0 : 0 ≤ (3 / 2 : ℝ) ^ (-((H X / t : ℕ) : ℝ)) := Real.rpow_nonneg (by norm_num) _
  have hfirst := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg t : (0 : ℝ) ≤ t)
  have hmul := mul_le_mul (mul_le_mul_of_nonneg_right hfirst hz0) hNle
    (Nat.cast_nonneg N) (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hlog0) hz0)
  have hnum := mul_le_mul hmul hexp (Real.exp_pos _).le
    (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hlog0) hz0)
      (by positivity : 0 ≤ 2 * u))
  have hpairs := farPairs_moment_le t S N (H X) hS
    (z := (3 / 2 : ℝ)) (by norm_num) (by norm_num)
  calc
    farMean t X u ≤
        ((t : ℝ) * (Nat.log 2 N : ℝ) * (3 / 2 : ℝ) ^ (-((H X / t : ℕ) : ℝ)) *
          (N : ℝ) * Real.exp (((3 / 2 : ℝ) - 1) *
            ∑ p ∈ N.primesLE, (p : ℝ)⁻¹ + momentError (3 / 2))) / u :=
      div_le_div_of_nonneg_right hpairs hu0.le
    _ ≤ ((t : ℝ) * Real.logb 2 (2 * X) * (3 / 2 : ℝ) ^ (-((H X / t : ℕ) : ℝ)) *
          (2 * u) * Real.exp ((1 / 2 : ℝ) * primeReciprocal (3 * X) + momentError (3 / 2))) / u :=
      div_le_div_of_nonneg_right hnum hu0.le
    _ = farError t X := by unfold farError; field_simp

theorem farError_nonneg (t : ℕ) {X : ℝ} (hX : 1 ≤ X) : 0 ≤ farError t X := by
  have hh : 0 ≤ Real.logb 2 (2 * X) := Real.logb_nonneg (by norm_num) (by linarith)
  unfold farError
  positivity

theorem farError_tendsto {t : ℕ} (ht : 0 < t) : Tendsto (farError t) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := LambertDigits.Arithmetic.Model.PaperArray.primeReciprocal_threeY_upper
  let A : ℝ := C / 2 + momentError (3 / 2)
  let B : ℝ := (4 * (t : ℝ) / Real.log 2) * Real.exp A
  have hlim : Tendsto (fun X => B * Real.exp (-lambda X)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp lambda_tendsto).const_mul B
  have htR : (0 : ℝ) < t := by exact_mod_cast ht
  apply squeeze_zero'
    (by filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
        exact farError_nonneg t hX) ?_ hlim
  filter_upwards [hC, eventually_ge_atTop (2 : ℝ),
    lambda_tendsto.eventually_ge_atTop (16 * (t : ℝ)),
    scaledCollisionCutoff_eventually_bounds ht] with X hCX hX hlam hK
  have hX0 : 0 < X := by linarith
  have hlogX : 0 < Real.log X := Real.log_pos (by linarith)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogup : Real.logb 2 (2 * X) ≤ (2 / Real.log 2) * Real.exp (lambda X) := by
    have hh : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) hX
    calc
      Real.logb 2 (2 * X) = (Real.log 2 + Real.log X) / Real.log 2 := by
        rw [Real.logb, Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hX0.ne']
      _ ≤ (2 * Real.log X) / Real.log 2 := div_le_div_of_nonneg_right (by linarith) hlog2.le
      _ = (2 / Real.log 2) * Real.exp (lambda X) := by rw [lambda, Real.exp_log hlogX]; ring
  have hlogz : (1 / 3 : ℝ) ≤ Real.log (3 / 2) := by
    have hh := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 3 / 2)
    norm_num at hh
    exact hh
  have hmul := mul_le_mul_of_nonneg_right hlogz
    (Nat.cast_nonneg (H X / t) : (0 : ℝ) ≤ (H X / t : ℕ))
  have hKquad : lambda X ^ 2 ≤ ((H X / t : ℕ) : ℝ) * (2 * (t : ℝ)) :=
    (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * t)).mp hK.2.2
  have hlam0 : 0 ≤ lambda X := by linarith
  have hquad : 0 ≤ lambda X * (lambda X - 16 * (t : ℝ)) :=
    mul_nonneg hlam0 (by linarith)
  have hcut : 8 * lambda X ≤ ((H X / t : ℕ) : ℝ) := by nlinarith
  have hC' : primeReciprocal (3 * X) ≤ lambda X + C := hCX
  have hexp : lambda X + Real.log (3 / 2) * (-((H X / t : ℕ) : ℝ)) +
      (1 / 2 : ℝ) * primeReciprocal (3 * X) + momentError (3 / 2) ≤ A - lambda X := by
    dsimp [A]
    nlinarith
  calc
    farError t X ≤
        2 * (t : ℝ) * ((2 / Real.log 2) * Real.exp (lambda X)) *
          (3 / 2 : ℝ) ^ (-((H X / t : ℕ) : ℝ)) *
            Real.exp ((1 / 2 : ℝ) * primeReciprocal (3 * X) + momentError (3 / 2)) := by
      unfold farError
      gcongr
    _ = (4 * (t : ℝ) / Real.log 2) * Real.exp (lambda X +
        Real.log (3 / 2) * (-((H X / t : ℕ) : ℝ)) +
          (1 / 2 : ℝ) * primeReciprocal (3 * X) + momentError (3 / 2)) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
      simp_rw [Real.exp_add]
      ring
    _ ≤ (4 * (t : ℝ) / Real.log 2) * Real.exp (A - lambda X) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by positivity)
    _ = B * Real.exp (-lambda X) := by
      dsimp [B]
      rw [sub_eq_add_neg, Real.exp_add]
      ring

theorem farMean_uniform {t : ℕ} (ht : 0 < t) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ u ∈ Set.Icc (Real.sqrt X) X, farMean t X u ≤ ε := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (farError_tendsto ht).eventually (ge_mem_nhds hε)] with X hX hb
  intro u hu
  exact (farMean_le t ((Real.one_le_sqrt.mpr hX).trans hu.1) hu.2).trans hb

#print axioms farPairs_moment_le
#print axioms farError_tendsto
#print axioms farMean_uniform

end LambertDigits.Binary.ProxyDistantPairs
