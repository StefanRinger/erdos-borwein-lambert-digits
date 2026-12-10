import LambertDigits.Arithmetic.Model.ArrayParameter
import LambertDigits.Arithmetic.Model.Exceptions
import LambertDigits.Arithmetic.Model.ExceptionRates
import LambertDigits.Arithmetic.Model.ModulusBounds
import LambertDigits.Arithmetic.Model.KernelRates

/-! # Actual normalized costs of the two incidence deletions

Paper: Proposition B.37(iii), `eq:arith-deletion`. Bad initial classes
are paid for separately. Only deletions due to excessive word
multiplicity and excessive small Ω occur here. The natural thresholds
used are exactly floor(m₁) and floor(B₁).
-/

noncomputable section
open Filter Finset
open scoped Topology BigOperators Classical

namespace LambertDigits.Arithmetic.Model.PaperArray
open PaperParameter

def deletionSum (Y η : ℝ) (s : Fin (Q Y)) : ℝ :=
  ∑ i : Fin (k Y),
    if mStar Y < wordDivisorMultiplicity (fullWords Y) (s.val + i.val) ∨
        smallBudget Y < smallOmega (D Y) (smallPartial Y s i.val)
    then ((shiftIncidences (words Y η) (LPrime Y) s.val i.val).card : ℝ)
    else 0

def deletionMass (Y η : ℝ) : ℝ :=
  (∑ s : Fin (Q Y), initialWeight Y s * deletionSum Y η s) / J Y η

theorem deletionSum_nonneg (Y η : ℝ) (s : Fin (Q Y)) : 0 ≤ deletionSum Y η s := by
  apply sum_nonneg
  intro i _
  split_ifs <;> positivity

theorem deletionMass_nonneg (Y η : ℝ) : 0 ≤ deletionMass Y η := by
  apply div_nonneg _ (Nat.cast_nonneg _)
  exact sum_nonneg fun s _ => mul_nonneg (initial_weight_nonneg Y s)
    (deletionSum_nonneg Y η s)

def deletionRate (Y : ℝ) : ℝ :=
  4 * (1 + Real.log (D Y)) / m1 Y +
    (3 / 2 : ℝ) ^ (-B1 Y) *
      (Real.exp ((∑ p ∈ (D Y).primesLE, (p : ℝ)⁻¹) + 6) * (1 + Real.log (D Y)))

theorem deletionRate_nonneg {Y : ℝ} (hm : 0 < m1 Y) : 0 ≤ deletionRate Y := by
  have hlog : 0 ≤ Real.log (D Y) := Real.log_nonneg (by exact_mod_cast D_pos Y)
  unfold deletionRate
  positivity

theorem deletion_initial_weight_mean (Y : ℝ) (f : ℕ → ℝ) :
    (∑ s : Fin (Q Y), initialWeight Y s * f s.val) = residueAverage (Q Y) f := by
  unfold initialWeight
  rw [← mul_sum, Fin.sum_univ_eq_sum_range f]
  simp only [residueAverage, div_eq_mul_inv, mul_comm]

theorem deletion_bad_iff_real_bounds (Y : ℝ) (hm : 0 ≤ m1 Y)
    (s : Fin (Q Y)) (t : ℕ) :
    (mStar Y < wordDivisorMultiplicity (fullWords Y) (s.val + t) ∨
      smallBudget Y < smallOmega (D Y) (smallPartial Y s t)) ↔
    (m1 Y < (wordMultiplicity (fullWords Y) (s.val + t) : ℝ) ∨
      B1 Y < (OmegaIn (Set.Iic (D Y)) (Nat.gcd (Q Y) (s.val + t)) : ℝ)) := by
  have hw (n : ℕ) : wordDivisorMultiplicity (fullWords Y) n =
      wordMultiplicity (fullWords Y) n := rfl
  have hs (n : ℕ) : smallOmega (D Y) n = OmegaIn (Set.Iic (D Y)) n := by
    unfold smallOmega smallPrimeFactors OmegaIn
    apply sum_congr
    · ext p
      simp only [mem_filter, Set.mem_Iic]
    · intro p hp
      rfl
  simp only [mStar, smallBudget, hw, hs, smallPartial,
    Nat.floor_lt hm, Nat.floor_lt (show 0 ≤ B1 Y from sq_nonneg _)]

/-- The two concrete deletion rules at an offset under the original
    uniform initial weights. -/
theorem deletionOffset_mean_le (Y η : ℝ) (hη : η ≤ 1 / 2)
    (hm : 0 < m1 Y) (hdQ : ∀ d : ℕ, 0 < d → d ≤ D Y → d ∣ Q Y) (t : ℕ) :
    (∑ s : Fin (Q Y), initialWeight Y s *
      if mStar Y < wordDivisorMultiplicity (fullWords Y) (s.val + t) ∨
          smallBudget Y < smallOmega (D Y) (smallPartial Y s t)
      then ((shiftIncidences (words Y η) (LPrime Y) s.val t).card : ℝ)
      else 0) ≤ deletionRate Y := by
  let f : ℕ → ℝ := fun s =>
    if m1 Y < (wordMultiplicity (fullWords Y) (s + t) : ℝ) ∨
        B1 Y < (OmegaIn (Set.Iic (D Y)) (Nat.gcd (Q Y) (s + t)) : ℝ)
    then (wordMultiplicity (fullWords Y) (s + t) : ℝ) else 0
  have hpoint (s : Fin (Q Y)) :
      (if mStar Y < wordDivisorMultiplicity (fullWords Y) (s.val + t) ∨
          smallBudget Y < smallOmega (D Y) (smallPartial Y s t)
       then ((shiftIncidences (words Y η) (LPrime Y) s.val t).card : ℝ)
       else 0) ≤ f s.val := by
    have hbad := deletion_bad_iff_real_bounds Y hm.le s t
    have hinc := card_shift_incidences_le_word_multiplicity
      (fun _ hd => dilations_pos hd) (dilations_subset_half (D Y) hη)
      (LPrime Y) s.val t
    dsimp only [f]
    by_cases hb : mStar Y < wordDivisorMultiplicity (fullWords Y) (s.val + t) ∨
        smallBudget Y < smallOmega (D Y) (smallPartial Y s t)
    · rw [if_pos hb, if_pos (hbad.mp hb)]
      exact_mod_cast hinc
    · rw [if_neg hb, if_neg (fun h => hb (hbad.mpr h))]
  have hfin := residueAverage_deletion_cost_le (Set.Iic (D Y)) (Q_pos Y) (D_pos Y)
    (fullWords Y) (fun _ h => h)
    (fun d hd => hdQ d (by have h := (mem_Ioc.mp hd).1; omega) (mem_Ioc.mp hd).2)
    (z := (3 / 2 : ℝ)) (m := m1 Y) (B := B1 Y)
    (by norm_num) (by norm_num) hm (fun _ _ h => h) t
  have hexp : 2 * (((3 / 2 : ℝ) - 1) *
      (∑ p ∈ (D Y).primesLE, (p : ℝ)⁻¹) + momentError (3 / 2)) =
      (∑ p ∈ (D Y).primesLE, (p : ℝ)⁻¹) + 6 := by
    norm_num [momentError]
    ring
  rw [hexp] at hfin
  calc
    _ ≤ ∑ s : Fin (Q Y), initialWeight Y s * f s.val :=
      sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hpoint s) (initial_weight_nonneg Y s)
    _ = residueAverage (Q Y) f := deletion_initial_weight_mean Y f
    _ ≤ deletionRate Y := hfin

/-- The exact incidence loss is divided by J_η only after summation. -/
theorem deletionMass_le_k_mul_rate (Y η : ℝ) (hη : η ≤ 1 / 2)
    (hm : 0 < m1 Y) (hdQ : ∀ d : ℕ, 0 < d → d ≤ D Y → d ∣ Q Y) :
    deletionMass Y η ≤ ((k Y : ℝ) / J Y η) * deletionRate Y := by
  have hsum : (∑ s : Fin (Q Y), initialWeight Y s * deletionSum Y η s) ≤
      (k Y : ℝ) * deletionRate Y := by
    simp only [deletionSum, mul_sum]
    rw [sum_comm]
    calc
      _ ≤ ∑ _i : Fin (k Y), deletionRate Y :=
        sum_le_sum fun i _ => deletionOffset_mean_le Y η hη hm hdQ i.val
      _ = (k Y : ℝ) * deletionRate Y := by simp
  calc
    deletionMass Y η ≤ ((k Y : ℝ) * deletionRate Y) / J Y η :=
      div_le_div_of_nonneg_right hsum (Nat.cast_nonneg _)
    _ = ((k Y : ℝ) / J Y η) * deletionRate Y := by ring

/-- The existing Mertens limit suffices for the weighted D divisor sum factor. -/
theorem mertens_D_exp_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Y : ℝ in atTop,
      Real.exp ((∑ p ∈ (D Y).primesLE, (p : ℝ)⁻¹) + 6) ≤ C * Real.log (D Y) := by
  obtain ⟨B, hB⟩ := mertens_threshold
  obtain ⟨X₀, _hX₀, hX⟩ := hB 1 (by norm_num)
  refine ⟨Real.exp (B + 7), Real.exp_pos _, ?_⟩
  have hDtop : Tendsto (fun Y => (D Y : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp D_tendsto
  filter_upwards [hDtop.eventually_ge_atTop X₀, hDtop.eventually_gt_atTop 1]
    with Y hDX hD1
  have hM := (abs_le.mp (hX (D Y) hDX)).2
  have heq : primeReciprocal (D Y : ℝ) = ∑ p ∈ (D Y).primesLE, (p : ℝ)⁻¹ := by
    simp only [primeReciprocal, Nat.floor_natCast,
      PrimeGapNormality.Prime.mertensPrimeReciprocalSum]
  rw [heq] at hM
  calc
    Real.exp ((∑ p ∈ (D Y).primesLE, (p : ℝ)⁻¹) + 6) ≤
        Real.exp (Real.log (Real.log (D Y)) + (B + 7)) :=
      Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp (B + 7) * Real.log (D Y) := by
      rw [Real.exp_add, Real.exp_log (Real.log_pos hD1), mul_comm]

theorem deletionRate_tendsto : Tendsto deletionRate atTop (𝓝 0) := by
  obtain ⟨C, hC, hM⟩ := mertens_D_exp_bound
  have h1 := one_add_log_D_div_m1_tendsto.const_mul 4
  have h2 := (B1_tail_one_add_log_D_sq_tendsto
    (by norm_num : (1 : ℝ) < 3 / 2)).const_mul C
  have hbound : Tendsto (fun Y => 4 * ((1 + Real.log (D Y)) / m1 Y) +
      C * ((3 / 2 : ℝ) ^ (-B1 Y) * (1 + Real.log (D Y)) ^ 2)) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using h1.add h2
  apply squeeze_zero' ?_ ?_ hbound
  · filter_upwards [nu_tendsto.eventually_gt_atTop 0] with Y hnu
    exact deletionRate_nonneg (Real.rpow_pos_of_pos hnu _)
  · filter_upwards [hM] with Y hMY
    have hlog : 0 ≤ Real.log (D Y) := Real.log_nonneg (by exact_mod_cast D_pos Y)
    have hz : 0 ≤ (3 / 2 : ℝ) ^ (-B1 Y) := Real.rpow_nonneg (by norm_num) _
    have hs : Real.log (D Y) * (1 + Real.log (D Y)) ≤ (1 + Real.log (D Y)) ^ 2 := by
      nlinarith
    have hsecond : (3 / 2 : ℝ) ^ (-B1 Y) *
        (Real.exp ((∑ p ∈ (D Y).primesLE, (p : ℝ)⁻¹) + 6) * (1 + Real.log (D Y))) ≤
        C * ((3 / 2 : ℝ) ^ (-B1 Y) * (1 + Real.log (D Y)) ^ 2) := by
      calc
        _ ≤ (3 / 2 : ℝ) ^ (-B1 Y) * ((C * Real.log (D Y)) * (1 + Real.log (D Y))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hMY (by positivity)) hz
        _ = (C * (3 / 2 : ℝ) ^ (-B1 Y)) * (Real.log (D Y) * (1 + Real.log (D Y))) := by ring
        _ ≤ (C * (3 / 2 : ℝ) ^ (-B1 Y)) * (1 + Real.log (D Y)) ^ 2 :=
          mul_le_mul_of_nonneg_left hs (mul_nonneg hC.le hz)
        _ = _ := by ring
    unfold deletionRate
    simpa only [mul_div_assoc] using
      add_le_add (le_refl (4 * ((1 + Real.log (D Y)) / m1 Y))) hsecond

theorem deletion_mass_threshold_half (η : ℝ) (hη0 : 0 < η) (hη1 : η ≤ 1 / 2)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y → deletionMass Y η ≤ ε := by
  have hrate : Tendsto (fun Y => (6 / η) * deletionRate Y) atTop (𝓝 0) := by
    simpa only [mul_zero] using deletionRate_tendsto.const_mul (6 / η)
  apply eventually_atTop.mp
  filter_upwards [hrate.eventually (ge_mem_nhds hε),
    lambda_tendsto.eventually_ge_atTop 1, nu_tendsto.eventually_ge_atTop 1,
    eventually_x0_lt_ell,
    normalization_tendsto.eventually (ge_mem_nhds (by norm_num : (1 : ℝ) < 2))]
    with Y hrateY hlam hnu hmargin hnorm
  have hm : 0 < m1 Y := Real.rpow_pos_of_pos (by linarith : 0 < nu Y) _
  have hdQ : ∀ d : ℕ, 0 < d → d ≤ D Y → d ∣ Q Y := by
    intro d hd hdD
    apply dvd_Q_of_le_D_sq hlam hnu hd
    exact hdD.trans (le_self_pow (Nat.succ_le_of_lt (D_pos Y)) (by decide : (2 : ℕ) ≠ 0))
  have hk := candidates_div_j_le Y η hη0 (by linarith) hmargin hnorm
  calc
    deletionMass Y η ≤ ((k Y : ℝ) / J Y η) * deletionRate Y :=
      deletionMass_le_k_mul_rate Y η (by linarith) hm hdQ
    _ ≤ (6 / η) * deletionRate Y := mul_le_mul_of_nonneg_right hk (deletionRate_nonneg hm)
    _ ≤ ε := hrateY

/-- The existing nearby-word interface is retained unchanged. -/
theorem deletion_mass_threshold (η : ℝ) (hη0 : 0 < η) (hη1 : η ≤ 1 / 4)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y → deletionMass Y η ≤ ε :=
  deletion_mass_threshold_half η hη0 (by linarith) ε hε

#print axioms deletionOffset_mean_le
#print axioms deletion_mass_threshold
#print axioms deletion_mass_threshold_half

end LambertDigits.Arithmetic.Model.PaperArray
