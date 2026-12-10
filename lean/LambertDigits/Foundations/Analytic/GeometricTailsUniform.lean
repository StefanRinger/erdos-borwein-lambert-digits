
import LambertDigits.Foundations.Analytic.GeometricTails

noncomputable section
open Finset Filter LambertDigits.Normality.Divergence
open scoped Classical BigOperators Topology

namespace LambertDigits.Foundations.Analytic

/-- Paper: transfer:geometric-tails (Lemma A.8), uniform finite-scale
form. K and the vanishing error are chosen before every law, position
map, local moment bound and real cut. -/
theorem geometricTailsUniformFinite (u : ℕ → ℝ) {b ρ η C₀ : ℝ}
    (hb : 1 < b) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hη : 0 < η) (hη1 : η ≤ 1) (hC₀ : 0 ≤ C₀)
    (hgrowth : ∃ C : ℝ, 0 ≤ C ∧ ∃ e : ℕ,
      ∀ n : ℕ, 0 < n → |u n| ≤ C * ((n : ℝ) + 1) ^ e) :
    ∃ K : ℝ, 0 < K ∧ ∃ error : ℕ → ℝ,
      (∀ N, 0 ≤ error N) ∧ Tendsto error atTop (𝓝 0) ∧
      ∀ {Ω : Type*} (S : LambertDigits.Averages.Sample Ω) (m : Ω → ℕ)
        (N : ℕ) (A r H : ℝ),
        0 ≤ A → 0 ≤ r → 0 ≤ H →
        2 * ⌈r⌉₊ ≤ N + 1 →
        (∀ ω ∈ S.s, 1 ≤ m ω ∧ (m ω : ℝ) ≤ C₀ * N) →
        localShiftMomentBound S u m η A N →
        (∑ ω ∈ S.s, S.w ω * (forwardGeometricTail u b (m ω) r H) ^ η) ≤
          K * A * b ^ (-η * H) + error N ∧
        (∑ ω ∈ S.s, S.w ω * (backwardGeometricTail u ρ (m ω) H) ^ η) ≤
          K * A * ρ ^ (η * H) + error N := by
  obtain ⟨C, hC, e, hbound⟩ := hgrowth
  have hb0 : 0 < b := by linarith
  let qf : ℝ := (b ^ η)⁻¹
  let qb : ℝ := ρ ^ η
  let D : ℝ := (C + 1) * (C₀ + 2) ^ e
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hqf0 : 0 < qf := inv_pos.mpr (Real.rpow_pos_of_pos hb0 η)
  have hqf1 : qf < 1 := inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hb hη)
  have hqb0 : 0 < qb := Real.rpow_pos_of_pos hρ0 η
  have hqb1 : qb < 1 := Real.rpow_lt_one hρ0.le hρ1 hη
  have hsf0 : 0 < Real.sqrt qf := Real.sqrt_pos.2 hqf0
  have hsf1 : Real.sqrt qf < 1 := by
    simpa using Real.sqrt_lt_sqrt hqf0.le hqf1
  let Tf : ℕ → ℝ := fun N =>
    natTail (fun j : ℕ => ((j : ℝ) + 1) ^ e * (Real.sqrt qf) ^ j) (N + 1)
  let Tb : ℕ → ℝ := fun N =>
    natTail (fun j : ℕ => ((j : ℝ) + 1) ^ e * qb ^ j) (N + 1)
  let error : ℕ → ℝ := fun N => D * Tf N + D * Tb N
  let K : ℝ := 1 / (1 - qf) + 1 / (1 - qb)
  have hKf0 : 0 < 1 / (1 - qf) := one_div_pos.mpr (sub_pos.mpr hqf1)
  have hKb0 : 0 < 1 / (1 - qb) := one_div_pos.mpr (sub_pos.mpr hqb1)
  have hK : 0 < K := add_pos hKf0 hKb0
  have hTf0 (N : ℕ) : 0 ≤ Tf N := natTail_nonneg (fun j => by positivity) _
  have hTb0 (N : ℕ) : 0 ≤ Tb N := natTail_nonneg (fun j => by positivity) _
  have herr0 (N : ℕ) : 0 ≤ error N := by
    exact add_nonneg (mul_nonneg hD (hTf0 N)) (mul_nonneg hD (hTb0 N))
  have herr : Tendsto error atTop (𝓝 0) := by
    have hf := polynomialTailErrorTendsto e (D := D) hsf0 hsf1
    have hg := polynomialTailErrorTendsto e (D := D) hqb0 hqb1
    simpa only [zero_add] using hf.add hg
  refine ⟨K, hK, error, herr0, herr, ?_⟩
  intro Ω S m N A r H hA hr hH hrN hm hmoment
  have hf := forwardGeometricTailMoment S u m e N hb hη hη1 hC hC₀ hA hr hH
    hbound hm hmoment hrN
  have hg := backwardGeometricTailMoment S u m e N hρ0 hρ1 hη hη1 hC hC₀ hA hH
    hbound hm hmoment
  have hqfH : qf ^ H = b ^ (-η * H) := by
    dsimp [qf]
    rw [← Real.rpow_neg_eq_inv_rpow, ← Real.rpow_mul hb0.le]
    congr 1
    ring
  have hqbH : qb ^ H = ρ ^ (η * H) := (Real.rpow_mul hρ0.le η H).symm
  have hfnear : A * (qf ^ H / (1 - qf)) ≤ K * A * b ^ (-η * H) := by
    have hKf : 1 / (1 - qf) ≤ K := le_add_of_nonneg_right hKb0.le
    have hp := mul_le_mul_of_nonneg_right hKf
      (mul_nonneg hA (Real.rpow_nonneg hb0.le (-η * H)))
    rw [hqfH]
    simpa only [one_div, div_eq_mul_inv, one_mul, mul_assoc, mul_comm, mul_left_comm] using hp
  have hgnear : A * (qb ^ H / (1 - qb)) ≤ K * A * ρ ^ (η * H) := by
    have hKb : 1 / (1 - qb) ≤ K := le_add_of_nonneg_left hKf0.le
    have hp := mul_le_mul_of_nonneg_right hKb
      (mul_nonneg hA (Real.rpow_nonneg hρ0.le (η * H)))
    rw [hqbH]
    simpa only [one_div, div_eq_mul_inv, one_mul, mul_assoc, mul_comm, mul_left_comm] using hp
  have hffar : D * Tf N ≤ error N := le_add_of_nonneg_right (mul_nonneg hD (hTb0 N))
  have hgfar : D * Tb N ≤ error N := le_add_of_nonneg_left (mul_nonneg hD (hTf0 N))
  exact ⟨hf.trans (add_le_add hfnear hffar), hg.trans (add_le_add hgnear hgfar)⟩

/-- Paper: transfer:geometric-tails (Lemma A.8), both full asymptotic
estimates. For the prescribed arbitrary 0<η≤1, the same constant and
error work for every distribution of m supported on 1≤m≤C₀N. Only the
eventual threshold depends on the chosen sublinear real shift r. -/
theorem geometricTails (u : ℕ → ℝ) {b ρ η C₀ : ℝ}
    (hb : 1 < b) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hη : 0 < η) (hη1 : η ≤ 1) (hC₀ : 0 ≤ C₀)
    (hgrowth : ∃ C : ℝ, 0 ≤ C ∧ ∃ e : ℕ,
      ∀ n : ℕ, 0 < n → |u n| ≤ C * ((n : ℝ) + 1) ^ e) :
    ∃ K : ℝ, 0 < K ∧ ∃ error : ℕ → ℝ,
      (∀ N, 0 ≤ error N) ∧ Tendsto error atTop (𝓝 0) ∧
      ∀ r H : ℕ → ℝ,
        (∀ᶠ N in atTop, 0 ≤ r N ∧ 0 ≤ H N ∧ r N + H N ≤ (N : ℝ)) →
        Tendsto (fun N => r N / (N : ℝ)) atTop (𝓝 0) →
        ∀ᶠ N : ℕ in atTop,
          ∀ {Ω : Type*} (S : LambertDigits.Averages.Sample Ω) (m : Ω → ℕ) (A : ℝ),
            0 ≤ A →
            (∀ ω ∈ S.s, 1 ≤ m ω ∧ (m ω : ℝ) ≤ C₀ * N) →
            localShiftMomentBound S u m η A N →
            (∑ ω ∈ S.s, S.w ω * (forwardGeometricTail u b (m ω) (r N) (H N)) ^ η) ≤
              K * A * b ^ (-η * H N) + error N ∧
            (∑ ω ∈ S.s, S.w ω * (backwardGeometricTail u ρ (m ω) (H N)) ^ η) ≤
              K * A * ρ ^ (η * H N) + error N := by
  obtain ⟨K, hK, error, herr0, herr, hfinite⟩ :=
    geometricTailsUniformFinite u hb hρ0 hρ1 hη hη1 hC₀ hgrowth
  refine ⟨K, hK, error, herr0, herr, ?_⟩
  intro r H hcuts hr
  have hceil := sublinearRealShiftCeiling r (hcuts.mono (fun N hN => hN.1)) hr
  filter_upwards [hcuts, hceil] with N hN hc
  intro Ω S m A hA hm hmom
  exact hfinite S m N A (r N) (H N) hA hN.1 hN.2.1 hc hm hmom

end LambertDigits.Foundations.Analytic

#check @LambertDigits.Foundations.Analytic.geometricTailsUniformFinite
#print axioms LambertDigits.Foundations.Analytic.geometricTailsUniformFinite
#check @LambertDigits.Foundations.Analytic.geometricTails
#print axioms LambertDigits.Foundations.Analytic.geometricTails
