import LambertDigits.Arithmetic.Model.ConcreteKernelConnection
import LambertDigits.Arithmetic.Model.PoissonRates
import LambertDigits.Arithmetic.Model.ModulusBounds

/-! # From the arithmetic budget to the two core errors

The majorants depend on η. All limits are used only with fixed η>0;
the later removal of dilation chooses η beforehand.
-/

noncomputable section
open Filter
open scoped Topology

namespace LambertDigits.Arithmetic.Model.PaperArray

open PaperParameter

theorem candidates_div_j_le (Y η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1)
    (hm : x0 Y < ell Y)
    (hr : (LPrime Y : ℝ) / (ell Y - x0 Y : ℕ) ≤ 2) :
    (k Y : ℝ) / J Y η ≤ 6 / η := by
  have hD : (1 : ℝ) ≤ D Y := by exact_mod_cast D_pos Y
  have hL : (1 : ℝ) ≤ LPrime Y := by
    have h : 1 ≤ LPrime Y := by unfold LPrime; omega
    exact_mod_cast h
  have hE : (0 : ℝ) < (ell Y - x0 Y : ℕ) := by exact_mod_cast Nat.sub_pos_of_lt hm
  have hJ : (0 : ℝ) < J Y η := by exact_mod_cast J_pos Y hη hη1 hm
  have hM := (card_dilations_bounds (D Y) hη.le hη1).1
  change η * (D Y : ℝ) ≤ M Y η at hM
  have hk : (k Y : ℝ) ≤ 3 * (D Y : ℝ) * LPrime Y := by
    unfold k
    push_cast
    nlinarith
  have hLE : (LPrime Y : ℝ) ≤ 2 * (ell Y - x0 Y : ℕ) :=
    (div_le_iff₀ hE).mp hr
  have hkE : (k Y : ℝ) ≤ 6 * (D Y : ℝ) * (ell Y - x0 Y : ℕ) := by
    have hh := mul_le_mul_of_nonneg_left hLE (by positivity : 0 ≤ 3 * (D Y : ℝ))
    nlinarith
  have hMJ : η * (D Y : ℝ) * (ell Y - x0 Y : ℕ) ≤ J Y η := by
    simpa only [J, Nat.cast_mul] using mul_le_mul_of_nonneg_right hM hE.le
  have hηk : (k Y : ℝ) * η ≤ 6 * (J Y η : ℝ) := by
    have hh := mul_le_mul_of_nonneg_left hkE hη.le
    nlinarith
  apply (div_le_iff₀ hJ).mpr
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ hη).mpr hηk

def normBudget (C η Y : ℝ) : ℝ :=
  (12 * C / η) * rhoMajorant Y * Real.log (w Y + 1)

def normCodegreeBudget (C η Y : ℝ) : ℝ := (2 * B1 Y + 1) * normBudget C η Y

def normS2 (C η Y : ℝ) : ℝ :=
  2 * Real.sqrt (eta0 Y) + 3 * m1 Y * normBudget C η Y / Real.log (1 / eta0 Y)

def normDelta (C η B Y : ℝ) : ℝ :=
  2 * B * normCodegreeBudget C η Y + 4 * B * Real.sqrt (2 * normCodegreeBudget C η Y)

theorem normBudget_nonneg {C η : ℝ} (hC : 0 ≤ C) (hη : 0 < η) (Y : ℝ) :
    0 ≤ normBudget C η Y := by
  unfold normBudget
  exact mul_nonneg (mul_nonneg (by positivity)
    (rho_majorant_nonneg Y)) (log_w_nonneg Y)

theorem norm_codegree_budget_nonneg {C η : ℝ} (hC : 0 ≤ C) (hη : 0 < η) (Y : ℝ) :
    0 ≤ normCodegreeBudget C η Y := by
  exact mul_nonneg (by unfold B1; positivity) (normBudget_nonneg hC hη Y)

theorem normBudget_tendsto (C η : ℝ) :
    Tendsto (normBudget C η) atTop (𝓝 0) := by
  have h := budget_rate_tendsto.const_mul (12 * C / η)
  change Tendsto (fun Y => (12 * C / η) * rhoMajorant Y * Real.log (w Y + 1)) atTop (𝓝 0)
  simpa only [mul_assoc, mul_zero] using h

theorem norm_codegree_budget_tendsto (C η : ℝ) :
    Tendsto (normCodegreeBudget C η) atTop (𝓝 0) := by
  have h := codegree_budget_rate_tendsto.const_mul (12 * C / η)
  simp only [mul_zero] at h
  exact h.congr (fun Y => by unfold normCodegreeBudget normBudget; ring)

theorem normS2_tendsto (C η : ℝ) : Tendsto (normS2 C η) atTop (𝓝 0) := by
  have hs := sqrt_eta0_tendsto.const_mul 2
  have hb := antipin_budget_rate_tendsto.const_mul (36 * C / η)
  have h := hs.add hb
  simp only [mul_zero, add_zero] at h
  exact h.congr (fun Y => by unfold normS2 normBudget; ring)

theorem normDelta_tendsto (C η B : ℝ) : Tendsto (normDelta C η B) atTop (𝓝 0) := by
  have hs := Real.continuous_sqrt.continuousAt.tendsto.comp
    ((norm_codegree_budget_tendsto C η).const_mul 2)
  have h := ((norm_codegree_budget_tendsto C η).const_mul (2 * B)).add (hs.const_mul (4 * B))
  change Tendsto (fun Y => 2 * B * normCodegreeBudget C η Y +
    4 * B * Real.sqrt (2 * normCodegreeBudget C η Y)) atTop (𝓝 0)
  simpa only [mul_zero, Real.sqrt_zero, add_zero, Function.comp_def] using h

theorem kernel_field_norm_budget (hBudget : kernelContractBudget)
    (hProjektion : kernelContractProjection)
    {C Y η : ℝ} (hC : 0 ≤ C) (hη : 0 < η) (hηhalf : η ≤ 1 / 2)
    (hdQ : ∀ d : ℕ, 0 < d → d ≤ D Y → d ∣ Q Y)
    (hm : x0 Y < ell Y) (hr : (LPrime Y : ℝ) / (ell Y - x0 Y : ℕ) ≤ 2)
    (hdichte : divisorDensity (D Y) ≤ C * rhoMajorant Y)
    (gut : Fin (Q Y) → Prop) (K : ∀ s : Fin (Q Y), ModelCoupling Y s) :
    (kernelField Y η gut K).Kbar / J Y η ≤ normBudget C η Y := by
  have hη1 : η ≤ 1 := by linarith
  have hJ : (0 : ℝ) < J Y η := by exact_mod_cast J_pos Y hη hη1 hm
  have hk := candidates_div_j_le Y η hη hη1 hm hr
  have hb := kernel_field_budget_density hBudget hProjektion Y η hηhalf hdQ gut K
  have hstep := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hdichte (by positivity : 0 ≤ 2 * (k Y : ℝ))) (log_w_nonneg Y)
  have hh : (kernelField Y η gut K).Kbar ≤
      2 * (k Y : ℝ) * (C * rhoMajorant Y) * Real.log (w Y + 1) := hb.trans hstep
  have hnorm := div_le_div_of_nonneg_right hh hJ.le
  have hcoef : 0 ≤ 2 * C * rhoMajorant Y * Real.log (w Y + 1) :=
    mul_nonneg (mul_nonneg (by positivity) (rho_majorant_nonneg Y)) (log_w_nonneg Y)
  have hlast := mul_le_mul_of_nonneg_right hk hcoef
  calc
    (kernelField Y η gut K).Kbar / J Y η ≤
        (2 * (k Y : ℝ) * (C * rhoMajorant Y) * Real.log (w Y + 1)) / J Y η := hnorm
    _ = ((k Y : ℝ) / J Y η) * (2 * C * rhoMajorant Y * Real.log (w Y + 1)) := by ring
    _ ≤ (6 / η) * (2 * C * rhoMajorant Y * Real.log (w Y + 1)) := hlast
    _ = normBudget C η Y := by unfold normBudget; ring

theorem kernel_field_norm_codegree_budget {C Y η : ℝ} (hC : 0 ≤ C) (hη : 0 < η)
    (gut : Fin (Q Y) → Prop) (K : ∀ s : Fin (Q Y), ModelCoupling Y s)
    (hK : (kernelField Y η gut K).Kbar / J Y η ≤ normBudget C η Y) :
    (codegree Y : ℝ) * (kernelField Y η gut K).Kbar / J Y η ≤ normCodegreeBudget C η Y := by
  have hkn : 0 ≤ (kernelField Y η gut K).Kbar / J Y η :=
    div_nonneg (kernelField Y η gut K).Kbar_nonneg (Nat.cast_nonneg _)
  have hh := mul_le_mul (codegree_le_paper Y) hK hkn (by unfold B1; positivity)
  simpa only [normCodegreeBudget, mul_div_assoc] using hh

theorem S2_norm_le {S : Type} [Fintype S] {J' k' : ℕ}
    (F : ReadField S J' k') (I' m' : ℕ) {a M κ : ℝ}
    (hκ : 0 ≤ κ) (hK : F.Kbar / J' ≤ κ)
    (hm : (m' : ℝ) ≤ M) (hM : 0 ≤ M)
    (hI : (I' : ℝ) / J' ≤ 2) (hlog : 0 < Real.log (1 / a)) :
    F.s2Star I' m' a / J' ≤
      2 * Real.sqrt a + 3 * M * κ / Real.log (1 / a) := by
  have hK0 : 0 ≤ F.Kbar / J' := div_nonneg F.Kbar_nonneg (Nat.cast_nonneg _)
  have hfirst := mul_le_mul_of_nonneg_right hI (Real.sqrt_nonneg a)
  have hsecond := mul_le_mul hm hK hK0 hM
  have hsecond' := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hsecond (by norm_num : (0 : ℝ) ≤ 3)) hlog.le
  calc
    F.s2Star I' m' a / J' = ((I' : ℝ) / J') * Real.sqrt a +
        (3 * ((m' : ℝ) * (F.Kbar / J'))) / Real.log (1 / a) := by
      unfold ReadField.s2Star
      ring
    _ ≤ _ := add_le_add hfirst (by simpa only [mul_assoc] using hsecond')

theorem delta_norm_le {S : Type} [Fintype S] {J' k' : ℕ}
    (F : ReadField S J' k') (I' c' : ℕ) {B χ : ℝ}
    (hJ : 0 < J') (hB : 0 ≤ B) (hχ : 0 ≤ χ)
    (hI : (I' : ℝ) / J' ≤ 2) (hK : (c' : ℝ) * F.Kbar / J' ≤ χ) :
    F.deltaVoid I' c' B ≤ 2 * B * χ + 4 * B * Real.sqrt (2 * χ) := by
  have hJr : (0 : ℝ) < J' := by exact_mod_cast hJ
  have hII : (I' : ℝ) ≤ 2 * J' := (div_le_iff₀ hJr).mp hI
  have hKK : (c' : ℝ) * F.Kbar ≤ χ * J' := (div_le_iff₀ hJr).mp hK
  have hnum : (c' : ℝ) * I' * F.Kbar ≤ (2 * χ) * (J' : ℝ) ^ 2 := by
    have h := mul_le_mul hKK hII (Nat.cast_nonneg I') (by positivity : 0 ≤ χ * (J' : ℝ))
    nlinarith
  have hs := Real.sqrt_le_sqrt hnum
  rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * χ), Real.sqrt_sq (Nat.cast_nonneg J')] at hs
  have hs' : Real.sqrt ((c' : ℝ) * I' * F.Kbar) / J' ≤ Real.sqrt (2 * χ) :=
    (div_le_iff₀ hJr).mpr hs
  have hfirst := mul_le_mul_of_nonneg_left hK (by positivity : 0 ≤ 2 * B)
  have hsecond := mul_le_mul_of_nonneg_left hs' (by positivity : 0 ≤ 4 * B)
  calc
    F.deltaVoid I' c' B = 2 * B * ((c' : ℝ) * F.Kbar / J') +
        4 * B * (Real.sqrt ((c' : ℝ) * I' * F.Kbar) / J') := by
      unfold ReadField.deltaVoid
      ring
    _ ≤ _ := add_le_add hfirst hsecond

end LambertDigits.Arithmetic.Model.PaperArray
