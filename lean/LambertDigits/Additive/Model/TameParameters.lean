import LambertDigits.Arithmetic.Model.ModulusBounds
import LambertDigits.Arithmetic.Model.ArrayParameter

/-!
# The C-dependent boundary of the tame plus array

The scales lambda, nu, D, N, ell, and the initial modulus remain the
existing paper parameters. Only the boundary, word length, and candidate
set are enlarged for fixed C. All limits run over real scales; no
uniformity in C is claimed. At C = 1, the parameters are exactly the
existing omega-array parameters.
-/

noncomputable section
open Filter Finset
open scoped Topology

namespace LambertDigits.Additive.Model.TameParameters

open LambertDigits.Arithmetic.Model.PaperParameter

/-- The boundary factor from the proof of Theorem.
-/
def K (C : ℕ) : ℕ := 8 * C + 8

def x0 (C : ℕ) (Y : ℝ) : ℕ := ⌈(K C : ℝ) * lambda Y⌉₊

def LPrime (C : ℕ) (Y : ℝ) : ℕ := ell Y + x0 C Y

def candidates (C : ℕ) (Y : ℝ) : Finset ℕ :=
  range (D Y * (LPrime C Y + 1) + 1)

abbrev Offset (C : ℕ) (Y : ℝ) := ↥(candidates C Y)

def I (C : ℕ) (Y η : ℝ) : ℕ :=
  LambertDigits.Arithmetic.Model.PaperArray.M Y η * LPrime C Y

def J (C : ℕ) (Y η : ℝ) : ℕ :=
  LambertDigits.Arithmetic.Model.PaperArray.M Y η * (ell Y - x0 C Y)

theorem K_pos (C : ℕ) : 0 < K C := by
  unfold K
  omega

theorem K_ge_sixteen {C : ℕ} (hC : 1 ≤ C) : 16 ≤ K C := by
  unfold K
  omega

@[simp] theorem K_one : K 1 = LambertDigits.Arithmetic.Model.PaperParameter.K := by
  norm_num [K, LambertDigits.Arithmetic.Model.PaperParameter.K]

@[simp] theorem x0_one (Y : ℝ) : x0 1 Y = LambertDigits.Arithmetic.Model.PaperParameter.x0 Y := by
  simp only [x0, K_one, LambertDigits.Arithmetic.Model.PaperParameter.x0]

@[simp] theorem LPrime_one (Y : ℝ) :
    LPrime 1 Y = LambertDigits.Arithmetic.Model.PaperParameter.LPrime Y := by
  simp only [LPrime, x0_one, LambertDigits.Arithmetic.Model.PaperParameter.LPrime]

@[simp] theorem candidates_one (Y : ℝ) :
    candidates 1 Y = LambertDigits.Arithmetic.Model.PaperParameter.candidates Y := by
  simp only [candidates, LPrime_one, LambertDigits.Arithmetic.Model.PaperParameter.candidates]

theorem Offset_one (Y : ℝ) : Offset 1 Y = LambertDigits.Arithmetic.Model.PaperParameter.Offset Y := by
  unfold Offset LambertDigits.Arithmetic.Model.PaperParameter.Offset
  rw [candidates_one]

@[simp] theorem I_one (Y η : ℝ) : I 1 Y η = LambertDigits.Arithmetic.Model.PaperArray.I Y η := by
  simp only [I, LPrime_one, LambertDigits.Arithmetic.Model.PaperArray.I]

@[simp] theorem J_one (Y η : ℝ) : J 1 Y η = LambertDigits.Arithmetic.Model.PaperArray.J Y η := by
  simp only [J, x0_one, LambertDigits.Arithmetic.Model.PaperArray.J]

theorem card_candidates (C : ℕ) (Y : ℝ) :
    (candidates C Y).card = D Y * (LPrime C Y + 1) + 1 := by
  simp only [candidates, card_range]

/-- Mathlib rounding limit, composed with lambda for fixed C. -/
theorem x0_div_lambda_tendsto (C : ℕ) :
    Tendsto (fun Y => (x0 C Y : ℝ) / lambda Y) atTop (𝓝 (K C : ℝ)) := by
  simpa only [x0, Function.comp_def] using
    (tendsto_nat_ceil_mul_div_atTop (Nat.cast_nonneg (K C) : (0 : ℝ) ≤ K C)).comp
      lambda_tendsto

theorem x0_div_ell_tendsto (C : ℕ) :
    Tendsto (fun Y => (x0 C Y : ℝ) / ell Y) atTop (𝓝 0) := by
  have h := ((x0_div_lambda_tendsto C).mul
    (tendsto_inv_atTop_zero.comp lambda_tendsto)).div
    ell_div_lambda_sq_tendsto (by norm_num : (1 : ℝ) ≠ 0)
  simp only [mul_zero, zero_div] at h
  apply h.congr'
  filter_upwards [lambda_tendsto.eventually_gt_atTop 0,
    ell_tendsto.eventually_ge_atTop 1] with Y hl he
  have he0 : (ell Y : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt he)
  change ((x0 C Y : ℝ) / lambda Y * (lambda Y)⁻¹) /
    ((ell Y : ℝ) / lambda Y ^ 2) = (x0 C Y : ℝ) / ell Y
  field_simp

theorem eventually_x0_lt_ell (C : ℕ) :
    ∀ᶠ Y : ℝ in atTop, x0 C Y < ell Y := by
  have hr := (tendsto_order.mp (x0_div_ell_tendsto C)).2 1 (by norm_num)
  filter_upwards [hr, ell_tendsto.eventually_ge_atTop 1] with Y hratio he
  have hepos : (0 : ℝ) < ell Y := by exact_mod_cast he
  have hx : (x0 C Y : ℝ) < ell Y := by
    simpa using (div_lt_iff₀ hepos).mp hratio
  exact_mod_cast hx

theorem normalization_tendsto (C : ℕ) :
    Tendsto (fun Y => (LPrime C Y : ℝ) / (ell Y - x0 C Y : ℕ))
      atTop (𝓝 1) := by
  have h := ((tendsto_const_nhds (x := (1 : ℝ))).add (x0_div_ell_tendsto C)).div
    ((tendsto_const_nhds (x := (1 : ℝ))).sub (x0_div_ell_tendsto C)) (by norm_num)
  simp only [add_zero, sub_zero, div_self one_ne_zero] at h
  apply h.congr'
  filter_upwards [eventually_x0_lt_ell C] with Y hm
  have he0 : (ell Y : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt hm))
  have hd0 : (ell Y : ℝ) - x0 C Y ≠ 0 := by
    have hh : (x0 C Y : ℝ) < ell Y := by exact_mod_cast hm
    linarith
  change (1 + (x0 C Y : ℝ) / ell Y) / (1 - (x0 C Y : ℝ) / ell Y) =
    (LPrime C Y : ℝ) / (ell Y - x0 C Y : ℕ)
  rw [LPrime, Nat.cast_add, Nat.cast_sub hm.le]
  field_simp

theorem normalization_threshold (C : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ Y0 : ℝ, 1 ≤ Y0 ∧ ∀ Y : ℝ, Y0 ≤ Y →
      x0 C Y < ell Y ∧ (LPrime C Y : ℝ) / (ell Y - x0 C Y : ℕ) ≤ 1 + ε := by
  have hq := (tendsto_order.mp (normalization_tendsto C)).2 (1 + ε) (by linarith)
  obtain ⟨Y1, hY1⟩ := eventually_atTop.mp ((eventually_x0_lt_ell C).and hq)
  refine ⟨max 1 Y1, le_max_left _ _, ?_⟩
  intro Y hY
  obtain ⟨hm, hq⟩ := hY1 Y ((le_max_right _ _).trans hY)
  exact ⟨hm, hq.le⟩

theorem J_pos (C : ℕ) (Y : ℝ) {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hmargin : x0 C Y < ell Y) : 0 < J C Y η :=
  Nat.mul_pos (LambertDigits.Arithmetic.Model.PaperArray.M_pos Y hη0 hη1) (Nat.sub_pos_of_lt hmargin)

/-- The common word count cancels without a new counting theorem. -/
theorem normalization_eq (C : ℕ) (Y η : ℝ) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hm : x0 C Y < ell Y) :
    (I C Y η : ℝ) / J C Y η = (LPrime C Y : ℝ) / (ell Y - x0 C Y : ℕ) := by
  have hM : (LambertDigits.Arithmetic.Model.PaperArray.M Y η : ℝ) ≠ 0 := by
    exact_mod_cast (LambertDigits.Arithmetic.Model.PaperArray.M_pos Y hη0 hη1).ne'
  have he : ((ell Y - x0 C Y : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.sub_pos_of_lt hm).ne'
  simp only [I, J, Nat.cast_mul]
  field_simp

theorem I_div_J_tendsto (C : ℕ) {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) :
    Tendsto (fun Y => (I C Y η : ℝ) / J C Y η) atTop (𝓝 1) := by
  apply (normalization_tendsto C).congr'
  filter_upwards [eventually_x0_lt_ell C] with Y hm
  exact (normalization_eq C Y η hη0 hη1 hm).symm

#print axioms x0_div_lambda_tendsto
#print axioms x0_div_ell_tendsto
#print axioms normalization_tendsto
#print axioms I_div_J_tendsto

end LambertDigits.Additive.Model.TameParameters
