import LambertDigits.Resonance.Geometry.Converse.OccupancyPoisson

/-!
# Literal bottom and reserve events in a true arithmetic cell
-/

noncomputable section
open Finset Filter LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer
open scoped Classical Topology

namespace LambertDigits.Resonance.Geometry.Converse

set_option backward.isDefEq.respectTransparency false

theorem paperBottom_card (b : ℤ) (k L₀ i : ℕ) : (paperBottom b k L₀ i).card = L₀ := by
  unfold paperBottom
  rw [Int.card_Ico]
  rw [show b + (i : ℤ) * (k + L₀ : ℕ) + L₀ - (b + (i : ℤ) * (k + L₀ : ℕ)) =
    (L₀ : ℤ) by ring]
  simp

theorem paperReserve_card (b : ℤ) (H : ℕ) : (paperReserve b H).card = H := by
  unfold paperReserve
  rw [Int.card_Ico]
  rw [show b - (H : ℤ) - (b - 2 * H) = (H : ℤ) by ring]
  simp

theorem paperBottom_mem_bounds {b : ℤ} {H k L₀ i : ℕ}
    (hi : i ∈ range (H / (k + L₀))) {q : ℤ} (hq : q ∈ paperBottom b k L₀ i) :
    (b : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ (b : ℝ) + H := by
  have hi' := Nat.succ_le_of_lt (mem_range.mp hi)
  have hmul := (Nat.mul_le_mul_right (k + L₀) hi').trans (Nat.div_mul_le_self H (k + L₀))
  have hend : i * (k + L₀) + L₀ ≤ H := by nlinarith
  have hendZ : (i : ℤ) * (k + L₀ : ℕ) + L₀ ≤ H := by exact_mod_cast hend
  have hiZ : (0 : ℤ) ≤ (i : ℤ) * (k + L₀ : ℕ) := by positivity
  obtain ⟨hqlo, hqhi⟩ := mem_Ico.mp hq
  constructor <;> exact_mod_cast (show _ by omega)

theorem paperReserve_mem_bounds {b : ℤ} {H : ℕ} {q : ℤ}
    (hq : q ∈ paperReserve b H) :
    (b : ℝ) - 2 * H ≤ (q : ℝ) ∧ (q : ℝ) ≤ (b : ℝ) + H := by
  obtain ⟨hlo, hhi⟩ := mem_Ico.mp hq
  constructor
  · exact_mod_cast hlo
  · exact_mod_cast (show q ≤ b + H by omega)

theorem poissonCellHeight_pos_of_large {μ : ℝ} (hμ : 36 ≤ μ) :
    0 < poissonCellHeight μ := by
  have hμ₀ : 0 ≤ μ := by linarith
  have hs := Real.sq_sqrt hμ₀
  have hs₀ := Real.sqrt_nonneg μ
  have hs1 : ((1 : ℕ) : ℝ) ≤ Real.sqrt μ := by norm_num; nlinarith
  exact lt_of_lt_of_le Nat.zero_lt_one (Nat.le_floor hs1)

/-- Uniform lower masses for every actual bottom and for the actual reserve. -/
theorem paper_bottom_reserve_masses_eventually :
    ∀ᶠ μ : ℝ in atTop, 0 < poissonCellHeight μ ∧
      ∀ α : ℝ, ∀ b vbar j : ℤ,
      InPaperCell α μ b (poissonCellHeight μ) vbar j →
      (∀ k L₀ i : ℕ, i ∈ range (poissonCellHeight μ / (k + L₀)) →
        (L₀ : ℝ) * (centralPoissonConstant / (poissonCellHeight μ : ℝ)) ≤
          poissonEventMass μ {n : ℕ | (n : ℤ) - siteOffset α vbar j ∈ paperBottom b k L₀ i}) ∧
      centralPoissonConstant ≤
        poissonEventMass μ {n : ℕ | (n : ℤ) - siteOffset α vbar j ∈ paperReserve b (poissonCellHeight μ)} := by
  filter_upwards [paper_cell_poisson_mass_eventually, eventually_ge_atTop (36 : ℝ)] with μ hmass hμ
  have hH := poissonCellHeight_pos_of_large hμ
  refine ⟨hH, ?_⟩
  intro α b vbar j hj
  have hinterval (J : Finset ℤ)
      (hJ : ∀ q ∈ J, (b : ℝ) - 2 * (poissonCellHeight μ : ℝ) ≤ (q : ℝ) ∧
        (q : ℝ) ≤ (b : ℝ) + (poissonCellHeight μ : ℝ)) :
      (J.card : ℝ) * (centralPoissonConstant / (poissonCellHeight μ : ℝ)) ≤
        poissonEventMass μ {n : ℕ | (n : ℤ) - siteOffset α vbar j ∈ J} := by
    apply poisson_height_interval_mass_lower
    · intro q hq
      exact paper_cell_exponent_nonneg hμ hj (hJ q hq)
    · intro q hq
      exact (hmass α b vbar j q hj (hJ q hq).1 (hJ q hq).2).1
  constructor
  · intro k L₀ i hi
    have h := hinterval (paperBottom b k L₀ i) (by
      intro q hq
      have hbounds := paperBottom_mem_bounds hi hq
      exact ⟨by linarith [poissonCellHeight_nonneg μ], hbounds.2⟩)
    simpa only [paperBottom_card] using h
  · have h := hinterval (paperReserve b (poissonCellHeight μ))
      (fun q hq => paperReserve_mem_bounds hq)
    rw [paperReserve_card] at h
    have hHreal : (poissonCellHeight μ : ℝ) ≠ 0 := by exact_mod_cast hH.ne'
    simpa only [mul_div_cancel₀ _ hHreal] using h

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def modelHeights (α : ℝ) (vbar : ℤ) (j : ι → ℤ) (x : ι → ℕ) (u : ι) : ℤ :=
  (x u : ℤ) - siteOffset α vbar (j u)

/-- The two reference losses on the same complete Poisson vector. -/
theorem paper_cell_model_losses_eventually :
    ∀ᶠ μ : ℝ in atTop,
      ∀ α : ℝ, ∀ b vbar : ℤ, ∀ j : ι → ℤ, ∀ S : Finset ι,
      (∀ u ∈ S, InPaperCell α μ b (poissonCellHeight μ) vbar (j u)) →
      ∀ k L₀ : ℕ, ∀ τ : ℝ, 0 < τ → 4 * τ ≤ (S.card : ℝ) * centralPoissonConstant →
      (∀ i ∈ range (poissonCellHeight μ / (k + L₀)),
        weightedEventMass (poissonProductWeight (fun _ : ι => μ))
            {x | ¬∃ u ∈ S, modelHeights α vbar j x u ∈ paperBottom b k L₀ i} ≤
          Real.exp (-((S.card : ℝ) * L₀ * centralPoissonConstant / (poissonCellHeight μ : ℝ)))) ∧
      weightedEventMass (poissonProductWeight (fun _ : ι => μ))
          {x | ((reserveSites S (modelHeights α vbar j x) (paperReserve b (poissonCellHeight μ))).card : ℝ) < 2 * τ} ≤
        4 / ((S.card : ℝ) * centralPoissonConstant) := by
  filter_upwards [paper_bottom_reserve_masses_eventually, eventually_ge_atTop (36 : ℝ)] with μ hmass hμ
  intro α b vbar j S hS k L₀ τ hτ hτmean
  have hμ₀ : 0 ≤ μ := by linarith
  constructor
  · intro i hi
    let E : ι → Set ℕ := fun u =>
      {n | (n : ℤ) - siteOffset α vbar (j u) ∈ paperBottom b k L₀ i}
    have hmean : (S.card : ℝ) * L₀ * centralPoissonConstant / (poissonCellHeight μ : ℝ) ≤
        ∑ u ∈ S, poissonEventMass μ (E u) := by
      have hsum := sum_le_sum (fun u hu => (hmass.2 α b vbar (j u) (hS u hu)).1 k L₀ i hi)
      simp only [sum_const, nsmul_eq_mul] at hsum
      calc
        _ = (S.card : ℝ) * ((L₀ : ℝ) *
          (centralPoissonConstant / (poissonCellHeight μ : ℝ))) := by ring
        _ ≤ _ := hsum
    have hno := poisson_noHit_on_sites hμ₀ S E
    have hevent : {x : ι → ℕ | ∀ u ∈ S, x u ∉ E u} =
        {x | ¬∃ u ∈ S, modelHeights α vbar j x u ∈ paperBottom b k L₀ i} := by
      ext x
      simp only [E, modelHeights, Set.mem_setOf_eq, not_exists, not_and]
    rw [hevent] at hno
    exact hno.trans (Real.exp_le_exp.mpr (neg_le_neg hmean))
  · let E : ι → Set ℕ := fun u =>
      {n | (n : ℤ) - siteOffset α vbar (j u) ∈ paperReserve b (poissonCellHeight μ)}
    have hmean : (S.card : ℝ) * centralPoissonConstant ≤
        ∑ u ∈ S, poissonEventMass μ (E u) := by
      simpa only [sum_const, nsmul_eq_mul] using
        sum_le_sum (fun u hu => (hmass.2 α b vbar (j u) (hS u hu)).2)
    have hfail := poisson_reserve_failure hμ₀ hτ S E (hτmean.trans hmean)
    simpa only [E, modelHeights, reserveSites, Set.mem_setOf_eq] using
      hfail.trans (div_le_div_of_nonneg_left (by norm_num)
        (show 0 < (S.card : ℝ) * centralPoissonConstant by linarith) hmean)

#print axioms paper_bottom_reserve_masses_eventually
#print axioms paper_cell_model_losses_eventually

end LambertDigits.Resonance.Geometry.Converse
