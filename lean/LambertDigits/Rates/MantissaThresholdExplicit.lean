import LambertDigits.Resonance.Geometry.Converse.MantissasIntervals
import LambertDigits.Rates.ExplicitPowerThresholds

/-! Explicit finite-type thresholds for the true mantissa interval counts. -/
namespace LambertDigits.Rates
open Finset Filter Real LambertDigits.Resonance.Geometry.Converse
open scoped Classical Topology
noncomputable section

/-- A direct numerical threshold for the finite Dirichlet-block mantissa count. -/
def explicitMantissaThreshold (κ c₀ : ℝ) : ℕ :=
  ⌈max 4 ((4/(c₀/2)^(1/(κ-1))+1)^(2*κ))⌉₊

/-- The two finite errors of the actual rational-grid argument are
absorbed above the displayed explicit threshold. -/
theorem cellScale_bound_at {κ c₀ : ℝ} (hκ : 2≤κ) (hc₀ : 0<c₀)
    {Δ : ℕ} (hthreshold : explicitMantissaThreshold κ c₀≤Δ) :
    1≤cellDenominator κ Δ ∧
      ∀q:ℕ,q≤cellDenominator κ Δ →
        (c₀*(cellDenominator κ Δ:ℝ))^(1/(κ-1))≤(q:ℝ) →
          4*(Δ:ℝ)/q+q≤(Δ:ℝ)*cellWidth κ Δ := by
  have hk : 0<κ := by linarith
  have hkm : 0<κ-1 := by linarith
  let b : ℝ := (κ-1)/κ
  let a : ℝ := 1/(κ-1)
  let g : ℝ := 1/(2*κ)
  let K : ℝ := (c₀/2)^a
  let C : ℝ := 4/K+1
  have hb : 0<b := div_pos hkm hk
  have ha : 0<a := one_div_pos.mpr hkm
  have hg : 0<g := one_div_pos.mpr (mul_pos (by norm_num) hk)
  have hK : 0<K := Real.rpow_pos_of_pos (by positivity) _
  have hC : 0<C := by dsimp [C]; positivity
  have hexp : b*a=1/κ := by dsimp [b,a]; field_simp
  have hexpb : 1-1/κ=b := by dsimp [b]; field_simp
  have hexpg : b+g=1-g := by dsimp [b,g]; field_simp; ring
  have hceil := (Nat.le_ceil (max 4 (C^(2*κ)))).trans
    (show (explicitMantissaThreshold κ c₀:ℝ)≤Δ by exact_mod_cast hthreshold)
  have hD4 : (4:ℝ)≤Δ := (le_max_left _ _).trans hceil
  have hΔ : 1≤Δ := by exact_mod_cast (show (1:ℝ)≤Δ by linarith)
  have hΔb : (2:ℝ)≤(Δ:ℝ)^b := by
    have hbhalf : (1/2:ℝ)≤b := (le_div_iff₀ hk).mpr (by linarith)
    have hs : (2:ℝ)≤sqrt (Δ:ℝ) := (le_sqrt (by norm_num) (by positivity)).mpr (by nlinarith)
    rw [sqrt_eq_rpow] at hs
    exact hs.trans (rpow_le_rpow_of_exponent_le (by linarith) hbhalf)
  have hΔg : C≤(Δ:ℝ)^g := by
    have hh := rpow_le_rpow (rpow_nonneg hC.le _) ((le_max_right _ _).trans hceil) hg.le
    rw [←rpow_mul hC.le,show 2*κ*g=1 by dsimp [g];field_simp,rpow_one] at hh
    exact hh
  have hD : (0 : ℝ) < Δ := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hΔ)
  have hDb : (0 : ℝ) < (Δ : ℝ) ^ b := Real.rpow_pos_of_pos hD _
  have hQhi : (cellDenominator κ Δ : ℝ) ≤ (Δ : ℝ) ^ b := Nat.floor_le hDb.le
  have hQlo : (Δ : ℝ) ^ b / 2 ≤ (cellDenominator κ Δ : ℝ) := by
    have hf : (Δ : ℝ) ^ b < (cellDenominator κ Δ : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  have hQone : 1 ≤ cellDenominator κ Δ := by
    have hQoneR : (1 : ℝ) ≤ (cellDenominator κ Δ : ℝ) := by linarith
    exact_mod_cast hQoneR
  refine ⟨hQone, ?_⟩
  intro q hqhi hqlo
  have hqhiR : (q : ℝ) ≤ (Δ : ℝ) ^ b :=
    (show (q : ℝ) ≤ (cellDenominator κ Δ : ℝ) by exact_mod_cast hqhi).trans hQhi
  have hqlo' : K * (Δ : ℝ) ^ (1 / κ) ≤ (q : ℝ) := by
    calc
      K * (Δ : ℝ) ^ (1 / κ) = ((c₀ / 2) * (Δ : ℝ) ^ b) ^ a := by
        rw [Real.mul_rpow (by positivity) hDb.le, ← Real.rpow_mul hD.le, hexp]
      _ ≤ (c₀ * (cellDenominator κ Δ : ℝ)) ^ a := by
        apply Real.rpow_le_rpow (by positivity) _ ha.le
        have h := mul_le_mul_of_nonneg_left hQlo hc₀.le
        nlinarith
      _ ≤ (q : ℝ) := hqlo
  have hden : 0 < K * (Δ : ℝ) ^ (1 / κ) :=
    mul_pos hK (Real.rpow_pos_of_pos hD _)
  have hqpos : (0 : ℝ) < q := hden.trans_le hqlo'
  have hratio : 4 * (Δ : ℝ) / q ≤ (4 / K) * (Δ : ℝ) ^ b := by
    calc
      4 * (Δ : ℝ) / q ≤ 4 * (Δ : ℝ) / (K * (Δ : ℝ) ^ (1 / κ)) :=
        div_le_div_of_nonneg_left (by positivity) hden hqlo'
      _ = (4 / K) * (Δ : ℝ) ^ b := by
        rw [← hexpb, Real.rpow_sub hD, Real.rpow_one]
        field_simp
  have hsmall : 4 * (Δ : ℝ) / q + q ≤ C * (Δ : ℝ) ^ b := by
    dsimp [C]
    nlinarith
  calc
    4 * (Δ : ℝ) / q + q ≤ C * (Δ : ℝ) ^ b := hsmall
    _ ≤ (Δ : ℝ) ^ g * (Δ : ℝ) ^ b := mul_le_mul_of_nonneg_right hΔg hDb.le
    _ = (Δ : ℝ) * cellWidth κ Δ := by
      rw [← Real.rpow_add hD]
      have hsum : g + b = 1 + (-g) := by linarith
      rw [hsum, Real.rpow_add hD, Real.rpow_one]
      congr 1
      unfold cellWidth
      congr 1
      dsimp [g]
      ring

/-- Finite mantissa count at the explicit threshold, uniformly in the initial phase. -/
theorem mantissaCount_le_at {α κ c₀ : ℝ} (hκ : 2≤κ) (hc₀ : 0<c₀)
    (htype : ∀p:ℤ,∀q:ℕ,1≤q → c₀*(q:ℝ)^(-κ)≤|α-(p:ℝ)/q|)
    {Δ : ℕ} (hthreshold : explicitMantissaThreshold κ c₀≤Δ)
    (j₀ : ℤ) (x η : ℝ) (hη : 0≤η) (hwidth : η≤cellWidth κ Δ) :
    mantissaCount α j₀ Δ x η≤2*(Δ:ℝ)*cellWidth κ Δ := by
  have hΔ := cellScale_bound_at hκ hc₀ hthreshold
  obtain ⟨p,q,hq,hqQ,hcop,happ,hlower⟩ :=
    exists_reduced_approximation_with_lower hκ hc₀ htype hΔ.1
  rw [mantissaCount_eq_phaseCount]
  have hfinite := orbitCountingEstimate α p q (cellDenominator κ Δ) (by omega) hqQ hcop happ
    Δ (-((j₀:ℝ)*α)) x η hη
  have herr := hΔ.2 q hqQ hlower
  have hmain := mul_le_mul_of_nonneg_left hwidth (Nat.cast_nonneg Δ : (0:ℝ)≤Δ)
  nlinarith

/-- The literal power-coefficient interval count above an explicit numerical threshold. -/
theorem powerMantissaCount_le_at {a α κ c₀ : ℝ}
    (ha : 1<a) (hκ : 2≤κ) (hc₀ : 0<c₀)
    (htype : ∀p:ℤ,∀q:ℕ,1≤q → c₀*(q:ℝ)^(-κ)≤|α-(p:ℝ)/q|)
    {Δ : ℕ} (hthreshold : explicitMantissaThreshold κ c₀≤Δ)
    (j₀ : ℤ) (e : ℤ→ℤ) (ρmin u v : ℝ) (hρ : 0<ρmin)
    (hvalues : ∀h∈range Δ,ρmin≤powerMantissaValue a α e (j₀+(h:ℤ)))
    (hwidth : v-u≤ρmin*log a*cellWidth κ Δ) :
    powerMantissaCount a α e j₀ Δ u v≤4*(Δ:ℝ)*cellWidth κ Δ := by
  have hΔ : 1≤Δ := by
    have hh := (Nat.le_ceil (max 4 ((4/(c₀/2)^(1/(κ-1))+1)^(2*κ)))).trans
      (show (explicitMantissaThreshold κ c₀:ℝ)≤Δ by exact_mod_cast hthreshold)
    have hb : (4:ℝ)≤Δ := (le_max_left _ _).trans hh
    exact_mod_cast (show (1:ℝ)≤Δ by linarith)
  rw [powerMantissaCount_clip_left a α e j₀ Δ ρmin u v hvalues]
  by_cases huv : max ρmin u≤v
  · apply powerMantissaCount_le_of_log_length ha (hρ.trans_le (le_max_left _ _)) huv
      (cellWidth_le_one hκ hΔ) e j₀ Δ
      (fun x η hη hηδ => mantissaCount_le_at hκ hc₀ htype hthreshold j₀ x η hη hηδ)
    apply logIntervalLength_le_of_width ha hρ (le_max_left _ _) huv
    linarith [le_max_right ρmin u]
  · rw [powerMantissaCount_eq_zero_of_right_lt_left a α e j₀ Δ (lt_of_not_ge huv)]
    have hw : 0≤cellWidth κ Δ := Real.rpow_nonneg (Nat.cast_nonneg Δ) _
    positivity

end
end LambertDigits.Rates
