import LambertDigits.Additive.Model.TameInitialClasses
import LambertDigits.Additive.Model.TameKernelBudget
import LambertDigits.Arithmetic.Model.DeletionCost

/-!
# Incidence deletion costs on the enlarged tame array

The sums run over the new candidates and their actual incidences up
to LPrime(C). The existing candidate-independent scalar individual
rate is connected again to these incidences using the general periodic
moment theorem. Bad classes are paid for separately.
-/

noncomputable section
open Filter Finset LambertDigits.Arithmetic.Model
open scoped Topology BigOperators Classical

namespace LambertDigits.Additive.Model.TameModel

open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray

def deletionSum (C : ℕ) (Y η : ℝ) (s : Fin (Q Y)) : ℝ :=
  ∑ i : Fin (k C Y),
    if mStar Y < wordDivisorMultiplicity (fullWords Y) (s.val + i.val) ∨
        smallBudget Y < smallOmega (D Y) (smallPartial Y s i.val)
    then ((shiftIncidences (words Y η) (TameParameters.LPrime C Y)
      s.val i.val).card : ℝ)
    else 0

def deletionMass (C : ℕ) (Y η : ℝ) : ℝ :=
  (∑ s : Fin (Q Y), initialWeight Y s * deletionSum C Y η s) /
    TameParameters.J C Y η

theorem deletionSum_nonneg (C : ℕ) (Y η : ℝ) (s : Fin (Q Y)) :
    0 ≤ deletionSum C Y η s := by
  apply sum_nonneg
  intro i _
  split_ifs <;> positivity

theorem deletionMass_nonneg (C : ℕ) (Y η : ℝ) : 0 ≤ deletionMass C Y η := by
  apply div_nonneg _ (Nat.cast_nonneg _)
  exact sum_nonneg fun s _ => mul_nonneg (initial_weight_nonneg Y s)
    (deletionSum_nonneg C Y η s)

/-- On a good class, the sum is exactly the actual deletion. -/
theorem deletion_sum_eq_on_good_class (C : ℕ) (Y η : ℝ) (s : Fin (Q Y))
    (hs : goodClass C Y s) :
    ((∑ i : Fin (k C Y), if retained Y (goodClass C Y) s i.val then 0
      else (shiftIncidences (words Y η) (TameParameters.LPrime C Y)
        s.val i.val).card : ℕ) : ℝ) = deletionSum C Y η s := by
  rw [Nat.cast_sum]
  unfold deletionSum
  apply sum_congr rfl
  intro i _
  have hkeep : retained Y (goodClass C Y) s i.val ↔
      ¬(mStar Y < wordDivisorMultiplicity (fullWords Y) (s.val + i.val) ∨
        smallBudget Y < smallOmega (D Y) (smallPartial Y s i.val)) := by
    simp only [retained, arithRetained, hs, true_and, not_or, not_lt]
  simp only [hkeep, ite_not, Nat.cast_ite, Nat.cast_zero]

/-- The new word length is bounded only by the full word multiplicity. -/
theorem deletionOffset_mean_le (C : ℕ) (Y η : ℝ) (hη : η ≤ 1 / 2)
    (hm : 0 < m1 Y) (hdQ : ∀ d : ℕ, 0 < d → d ≤ D Y → d ∣ Q Y) (t : ℕ) :
    (∑ s : Fin (Q Y), initialWeight Y s *
      if mStar Y < wordDivisorMultiplicity (fullWords Y) (s.val + t) ∨
          smallBudget Y < smallOmega (D Y) (smallPartial Y s t)
      then ((shiftIncidences (words Y η) (TameParameters.LPrime C Y)
        s.val t).card : ℝ)
      else 0) ≤ deletionRate Y := by
  let f : ℕ → ℝ := fun s =>
    if m1 Y < (wordMultiplicity (fullWords Y) (s + t) : ℝ) ∨
        B1 Y < (OmegaIn (Set.Iic (D Y)) (Nat.gcd (Q Y) (s + t)) : ℝ)
    then (wordMultiplicity (fullWords Y) (s + t) : ℝ) else 0
  have hpoint (s : Fin (Q Y)) :
      (if mStar Y < wordDivisorMultiplicity (fullWords Y) (s.val + t) ∨
          smallBudget Y < smallOmega (D Y) (smallPartial Y s t)
       then ((shiftIncidences (words Y η) (TameParameters.LPrime C Y)
         s.val t).card : ℝ)
       else 0) ≤ f s.val := by
    have hbad := deletion_bad_iff_real_bounds Y hm.le s t
    have hinc := card_shift_incidences_le_word_multiplicity
      (fun _ hd => dilations_pos hd) (dilations_subset_half (D Y) hη)
      (TameParameters.LPrime C Y) s.val t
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

theorem deletionMass_le_k_mul_rate (C : ℕ) (Y η : ℝ) (hη : η ≤ 1 / 2)
    (hm : 0 < m1 Y) (hdQ : ∀ d : ℕ, 0 < d → d ≤ D Y → d ∣ Q Y) :
    deletionMass C Y η ≤
      ((k C Y : ℝ) / TameParameters.J C Y η) * deletionRate Y := by
  have hsum : (∑ s : Fin (Q Y), initialWeight Y s * deletionSum C Y η s) ≤
      (k C Y : ℝ) * deletionRate Y := by
    simp only [deletionSum, mul_sum]
    rw [sum_comm]
    calc
      _ ≤ ∑ _i : Fin (k C Y), deletionRate Y :=
        sum_le_sum fun i _ => deletionOffset_mean_le C Y η hη hm hdQ i.val
      _ = (k C Y : ℝ) * deletionRate Y := by simp
  calc
    deletionMass C Y η ≤ ((k C Y : ℝ) * deletionRate Y) / TameParameters.J C Y η :=
      div_le_div_of_nonneg_right hsum (Nat.cast_nonneg _)
    _ = ((k C Y : ℝ) / TameParameters.J C Y η) * deletionRate Y := by ring

theorem eventually_deletionMass_le_rate (C : ℕ) (η : ℝ)
    (hη0 : 0 < η) (hη1 : η ≤ 1 / 2) :
    ∀ᶠ Y : ℝ in atTop, deletionMass C Y η ≤ (6 / η) * deletionRate Y := by
  filter_upwards [lambda_tendsto.eventually_ge_atTop 1, nu_tendsto.eventually_ge_atTop 1,
    TameParameters.eventually_x0_lt_ell C,
    (TameParameters.normalization_tendsto C).eventually
      (ge_mem_nhds (by norm_num : (1 : ℝ) < 2))]
    with Y hlam hnu hmargin hnorm
  have hm : 0 < m1 Y := Real.rpow_pos_of_pos (by linarith : 0 < nu Y) _
  have hdQ : ∀ d : ℕ, 0 < d → d ≤ D Y → d ∣ Q Y := by
    intro d hd hdD
    apply dvd_Q_of_le_D_sq hlam hnu hd
    exact hdD.trans (le_self_pow (Nat.succ_le_of_lt (D_pos Y)) (by decide : (2 : ℕ) ≠ 0))
  have hk := candidates_div_j_le C Y η hη0 (by linarith) hmargin hnorm
  exact (deletionMass_le_k_mul_rate C Y η hη1 hm hdQ).trans
    (mul_le_mul_of_nonneg_right hk (deletionRate_nonneg hm))

theorem deletionMass_tendsto (C : ℕ) (η : ℝ) (hη0 : 0 < η) (hη1 : η ≤ 1 / 2) :
    Tendsto (fun Y => deletionMass C Y η) atTop (𝓝 0) := by
  have hrate : Tendsto (fun Y => (6 / η) * deletionRate Y) atTop (𝓝 0) := by
    simpa only [mul_zero] using deletionRate_tendsto.const_mul (6 / η)
  exact squeeze_zero' (Eventually.of_forall (fun Y => deletionMass_nonneg C Y η))
    (eventually_deletionMass_le_rate C η hη0 hη1) hrate

theorem deletion_mass_threshold (C : ℕ) (η : ℝ) (hη0 : 0 < η) (hη1 : η ≤ 1 / 2)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ Y0 : ℝ, 1 ≤ Y0 ∧ ∀ Y : ℝ, Y0 ≤ Y → deletionMass C Y η ≤ ε := by
  obtain ⟨Y1, hY1⟩ := eventually_atTop.mp
    ((deletionMass_tendsto C η hη0 hη1).eventually (ge_mem_nhds hε))
  exact ⟨max 1 Y1, le_max_left _ _, fun Y hY => hY1 Y ((le_max_right _ _).trans hY)⟩

#print axioms deletion_sum_eq_on_good_class
#print axioms deletionOffset_mean_le
#print axioms deletionMass_tendsto
#print axioms deletion_mass_threshold

end LambertDigits.Additive.Model.TameModel
