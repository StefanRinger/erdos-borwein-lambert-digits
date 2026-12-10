import LambertDigits.Additive.Model.TameModelLaws
import LambertDigits.Arithmetic.Model.KernelRates
import LambertDigits.Probability.Coupling.Budget
import LambertDigits.Probability.Coupling.Projection

/-!
# Budget and atoms of the actual tame model

The existing general budget and projection theorems are applied to the
enlarged candidate set. Each offset being read pays the remainder entropy
once. A denotes the divisor-density constant and C the fixed local growth
constant of the additive function.
-/

noncomputable section
open Finset LambertDigits.Arithmetic.Model
open scoped BigOperators Classical

namespace LambertDigits.Additive.Model.TameModel

open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray

set_option backward.isDefEq.respectTransparency false

theorem read_has_divisor (C : ℕ) (Y η : ℝ) (hη : η ≤ 1 / 2)
    (gut : Fin (Q Y) → Prop) (s : Fin (Q Y)) {t : ℕ}
    (ht : read C Y η gut s t) :
    ∃ d ∈ fullWords Y, d ∣ s.val + t := by
  obtain ⟨⟨d, j⟩, hdj⟩ := ht.2
  rcases mem_filter.mp hdj with ⟨hdj, hdt⟩
  have hd := (mem_product.mp hdj).1
  exact ⟨d, dilations_subset_half (D Y) hη hd,
    hdt ▸ dvd_add_source_shift (dilations_pos hd)⟩

/-- S-B and S-P are established theorems here, not new theorem parameters. -/
theorem model_field_budget_density (f : ℕ → ℕ) (C : ℕ) (Y η : ℝ)
    (hη : η ≤ 1 / 2)
    (hdQ : ∀ d : ℕ, 0 < d → d ≤ D Y → d ∣ Q Y)
    (gut : Fin (Q Y) → Prop)
    (K : ∀ s : Fin (Q Y), TameParameters.ModelCoupling C Y s) :
    (modelField f C Y η gut K).Kbar ≤
      2 * k C Y * divisorDensity (D Y) * Real.log (w Y + 1) := by
  apply budget_le_read_density LambertDigits.Probability.Coupling.core_budget_contract LambertDigits.Probability.Coupling.core_projection_contract
    (modelField f C Y η gut K) (fun s => budgetData C Y η gut s (K s))
    (list f C Y η gut) (model_field_is_list_projection f C Y η gut K)
    (fun s => budget_data_raw_ac C Y η gut s (K s))
    (fun s i => read C Y η gut s i.val)
    (fun s i => ∃ d ∈ Ioc (D Y / 2) (D Y), d ∣ s.val + i.val)
    (fun s i hi => read_has_divisor C Y η hη gut s hi) (w Y)
    (fun s => budget_data_w_support C Y η gut s (K s))
    (fun s => budget_data_w_unread C Y η gut s (K s))
  intro i
  have hp : divisorModulus (D Y) ∣ Q Y := divisor_modulus_dvd fun d hd =>
    hdQ d (mem_Icc.mp hd).1 (mem_Icc.mp hd).2
  have heq : (∑ s, (modelField f C Y η gut K).π s *
      (@ite ℝ (∃ d ∈ Ioc (D Y / 2) (D Y), d ∣ s.val + i.val)
        (Classical.propDecidable _) 1 0)) = divisorDensity (D Y) := by
    convert fin_mean_divisor_support (Q_pos Y) hp i.val using 1
    apply sum_congr rfl
    intro s _
    dsimp only [modelField, field, readFieldFromDiscreteLaws,
      initialDistribution, initialWeight]
    split_ifs <;> rfl
  exact heq.le

theorem model_field_atom (f : ℕ → ℕ) (C : ℕ) (Y η : ℝ)
    (gut : Fin (Q Y) → Prop)
    (K : ∀ s : Fin (Q Y), TameParameters.ModelCoupling C Y s)
    (hμ : 2 ≤ poissonMean Y) :
    ∀ s i a, (modelField f C Y η gut K).referenceHitMass s i a ≤ eta0 Y := by
  apply reference_hit_mass_le_atom LambertDigits.Probability.Coupling.core_projection_contract
    (modelField f C Y η gut K)
    (fun s => (budgetData C Y η gut s (K s)).X)
    (fun s => (budgetData C Y η gut s (K s)).q)
    (list f C Y η gut) (model_field_is_list_projection f C Y η gut K)
  · intro s
    exact (LambertDigits.Probability.Coupling.core_budget_contract (k C Y) (budgetData C Y η gut s (K s))).1
  · intro s
    exact budget_data_raw_ac C Y η gut s (K s)
  · exact list_one_read_value f C Y η gut
  · unfold eta0
    positivity
  · intro s i y
    exact budget_data_q_atom_le C Y η gut s (K s) _
      (poisson_mass_le_two_div_sqrt hμ) i y

theorem candidates_div_j_le (C : ℕ) (Y η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1)
    (hm : TameParameters.x0 C Y < ell Y)
    (hr : (TameParameters.LPrime C Y : ℝ) /
      (ell Y - TameParameters.x0 C Y : ℕ) ≤ 2) :
    (k C Y : ℝ) / TameParameters.J C Y η ≤ 6 / η := by
  have hD : (1 : ℝ) ≤ D Y := by exact_mod_cast D_pos Y
  have hL : (1 : ℝ) ≤ TameParameters.LPrime C Y := by
    have h : 1 ≤ TameParameters.LPrime C Y := by unfold TameParameters.LPrime; omega
    exact_mod_cast h
  have hE : (0 : ℝ) < (ell Y - TameParameters.x0 C Y : ℕ) := by
    exact_mod_cast Nat.sub_pos_of_lt hm
  have hJ : (0 : ℝ) < TameParameters.J C Y η := by
    exact_mod_cast TameParameters.J_pos C Y hη hη1 hm
  have hM := (card_dilations_bounds (D Y) hη.le hη1).1
  change η * (D Y : ℝ) ≤ M Y η at hM
  have hk : (k C Y : ℝ) ≤ 3 * (D Y : ℝ) * TameParameters.LPrime C Y := by
    unfold k
    push_cast
    nlinarith
  have hLE : (TameParameters.LPrime C Y : ℝ) ≤
      2 * (ell Y - TameParameters.x0 C Y : ℕ) := (div_le_iff₀ hE).mp hr
  have hkE : (k C Y : ℝ) ≤
      6 * (D Y : ℝ) * (ell Y - TameParameters.x0 C Y : ℕ) := by
    have hh := mul_le_mul_of_nonneg_left hLE (by positivity : 0 ≤ 3 * (D Y : ℝ))
    nlinarith
  have hMJ : η * (D Y : ℝ) * (ell Y - TameParameters.x0 C Y : ℕ) ≤
      TameParameters.J C Y η := by
    simpa only [TameParameters.J, Nat.cast_mul] using mul_le_mul_of_nonneg_right hM hE.le
  have hηk : (k C Y : ℝ) * η ≤ 6 * (TameParameters.J C Y η : ℝ) := by
    have hh := mul_le_mul_of_nonneg_left hkE hη.le
    nlinarith
  apply (div_le_iff₀ hJ).mpr
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ hη).mpr hηk

theorem codegree_le_paper (C : ℕ) (hC1 : 1 ≤ C) (Y : ℝ) :
    (codegree C Y : ℝ) ≤ (C : ℝ) * (2 * B1 Y + 1) := by
  have hfloor := Nat.floor_le (show 0 ≤ B1 Y from sq_nonneg _)
  have hC : (1 : ℝ) ≤ C := by exact_mod_cast hC1
  simp only [codegree, smallBudget, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_one]
  nlinarith [mul_le_mul_of_nonneg_left hfloor (Nat.cast_nonneg C)]

theorem model_field_norm_budget (f : ℕ → ℕ) (C : ℕ)
    {A Y η : ℝ} (hA : 0 ≤ A) (hη : 0 < η) (hηhalf : η ≤ 1 / 2)
    (hdQ : ∀ d : ℕ, 0 < d → d ≤ D Y → d ∣ Q Y)
    (hm : TameParameters.x0 C Y < ell Y)
    (hr : (TameParameters.LPrime C Y : ℝ) /
      (ell Y - TameParameters.x0 C Y : ℕ) ≤ 2)
    (hdichte : divisorDensity (D Y) ≤ A * rhoMajorant Y)
    (gut : Fin (Q Y) → Prop)
    (K : ∀ s : Fin (Q Y), TameParameters.ModelCoupling C Y s) :
    (modelField f C Y η gut K).Kbar / TameParameters.J C Y η ≤ normBudget A η Y := by
  have hη1 : η ≤ 1 := by linarith
  have hJ : (0 : ℝ) < TameParameters.J C Y η := by
    exact_mod_cast TameParameters.J_pos C Y hη hη1 hm
  have hk := candidates_div_j_le C Y η hη hη1 hm hr
  have hb := model_field_budget_density f C Y η hηhalf hdQ gut K
  have hstep := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hdichte (by positivity : 0 ≤ 2 * (k C Y : ℝ)))
    (log_w_nonneg Y)
  have hh : (modelField f C Y η gut K).Kbar ≤
      2 * (k C Y : ℝ) * (A * rhoMajorant Y) * Real.log (w Y + 1) := hb.trans hstep
  have hnorm := div_le_div_of_nonneg_right hh hJ.le
  have hcoef : 0 ≤ 2 * A * rhoMajorant Y * Real.log (w Y + 1) :=
    mul_nonneg (mul_nonneg (by positivity) (rho_majorant_nonneg Y)) (log_w_nonneg Y)
  have hlast := mul_le_mul_of_nonneg_right hk hcoef
  calc
    _ ≤ (2 * (k C Y : ℝ) * (A * rhoMajorant Y) * Real.log (w Y + 1)) /
        TameParameters.J C Y η := hnorm
    _ = ((k C Y : ℝ) / TameParameters.J C Y η) *
        (2 * A * rhoMajorant Y * Real.log (w Y + 1)) := by ring
    _ ≤ (6 / η) * (2 * A * rhoMajorant Y * Real.log (w Y + 1)) := hlast
    _ = normBudget A η Y := by unfold normBudget; ring

/-- The original codegree rate is scaled only by the fixed constant C. -/
theorem model_field_norm_codegree_budget (f : ℕ → ℕ) (C : ℕ) (hC1 : 1 ≤ C)
    {A Y η : ℝ} (hA : 0 ≤ A) (hη : 0 < η)
    (gut : Fin (Q Y) → Prop)
    (K : ∀ s : Fin (Q Y), TameParameters.ModelCoupling C Y s)
    (hK : (modelField f C Y η gut K).Kbar / TameParameters.J C Y η ≤ normBudget A η Y) :
    (codegree C Y : ℝ) * (modelField f C Y η gut K).Kbar / TameParameters.J C Y η ≤
      normCodegreeBudget ((C : ℝ) * A) η Y := by
  have hkn : 0 ≤ (modelField f C Y η gut K).Kbar / TameParameters.J C Y η :=
    div_nonneg (modelField f C Y η gut K).Kbar_nonneg (Nat.cast_nonneg _)
  have hh := mul_le_mul (codegree_le_paper C hC1 Y) hK hkn
    (by unfold B1; positivity : 0 ≤ (C : ℝ) * (2 * B1 Y + 1))
  calc
    _ = (codegree C Y : ℝ) *
        ((modelField f C Y η gut K).Kbar / TameParameters.J C Y η) := by ring
    _ ≤ ((C : ℝ) * (2 * B1 Y + 1)) * normBudget A η Y := hh
    _ = normCodegreeBudget ((C : ℝ) * A) η Y := by
      unfold normCodegreeBudget normBudget
      ring

#print axioms model_field_budget_density
#print axioms model_field_atom
#print axioms model_field_norm_budget
#print axioms model_field_norm_codegree_budget

end LambertDigits.Additive.Model.TameModel
