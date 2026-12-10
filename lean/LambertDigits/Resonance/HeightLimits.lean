import LambertDigits.Resonance.HeightOrigin

/-! # Asymptotic choice of the one-class atom budget -/

noncomputable section
open Filter Real
open scoped Topology
namespace LambertDigits.Resonance.Lattice.Scales
open LambertDigits.MultiValue.Model
open LambertDigits.MultiValue.Model.Exponential
open LambertDigits.Normality.Divergence.Exponential.ActiveParameters
open LambertDigits.Profiles.Adaptive

variable {a : Fin 1 → ℕ} {d : MultiValueData a} {S : Scales}
  {δ w Γ : ℝ} {ψ : ℕ → ℤ} {N : ℕ} {s : ℕ → ℝ}

theorem Valid.budgets (h : S.Valid d)
    (he : S.ε ≤ w / 10) (hg : 7 ≤ S.guard)
    (hk : ∀ Y, S.k Y = δ / (2 * log S.c) * nu d.majorantModel Y)
    (hc : ∀ Y, S.θ Y = costConstant Γ S.reserve / varrho d.majorantModel Y *
      exp (-S.k Y * log S.c))
    (hδ : 0 < δ) (hd : δ ≤ 1/4) (hN : 1 ≤ N) (hp : ProfileClass ψ N w Γ s)
    (hs : ∀ v : ℕ, N ≤ v → (v : ℝ) ^ (δ - 1/2) ≤ s v) :
    ∀ᶠ Y in atTop, ∃ n, Origin (S.grid d Y) (mu d.majorantModel Y) (vbar d Y) n N w ∧
      (S.grid d Y).Budget S.c (S.c ^ S.r) (J d.majorantModel (S.c ^ S.r) Y)
        (d.wordLengthNat Y) (d.coeff 1) Γ (s n) (S.θ Y) := by
  obtain ⟨C,hC,hgrowth⟩ := hp.exponentialGrowth
  let D := Γ ^ 2 * (2 * C + 1) + 1
  have hD : 0 < D := by dsimp [D]; positivity
  have hq : 2 ≤ (S.c : ℝ) := by exact_mod_cast h.hc
  have hq' : 1 < (S.c : ℝ) := by linarith
  have hl := lambda_tendsto d.majorantModel
  have hlimit := (tendsto_rpow_atTop (half_pos hδ)).comp hl
  have hγ : 1 ≤ |(d.coeff 1 : ℝ)| := by
    exact_mod_cast Int.one_le_abs d.coeff_one_ne_zero
  have hguard : ∀ᶠ Y in atTop,
      4 * D * |(d.coeff 1 : ℝ)| < (S.c : ℝ) ^ lambda d.majorantModel Y :=
    ((tendsto_rpow_atTop_of_base_gt_one _ hq').comp hl).eventually_gt_atTop _
  filter_upwards [h.eventually_good, hl.eventually_ge_atTop 1,
    hl.eventually_ge_atTop (8 * (N : ℝ)), hlimit.eventually_ge_atTop 4,
    hlimit.eventually_ge_atTop (8 / S.ε), hguard, d.wordLengthNat_tendsto.eventually_ge_atTop 1]
    with Y hu h1 h8 h4 hlarge hguard' hL
  obtain ⟨n,ho,hup,hj⟩ := hu.window hN hp.widthPos he h8
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (hN.trans ho.start)
  have hs' : 0 < s n := lt_of_lt_of_le (by positivity) (hs n ho.start)
  have hpos : 0 < lambda d.majorantModel Y := by linarith
  have hpow : (S.c : ℝ) ^ (-S.k Y) = (lambda d.majorantModel Y) ^ (-(δ/2)) := by
    rw [hk, nu, scale_power hq' hpos]
  have hsmall : (S.c : ℝ) ^ (-S.k Y) ≤ 1 / 4 := by
    rw [hpow, Real.rpow_neg hpos.le, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) h4
  have hroom := scale_room h1 h.hε hδ hd hlarge (hu.height_lower h.hε) hn hup (hs n ho.start)
  rw [← hpow] at hroom
  refine ⟨n, ho, hq', by exact_mod_cast h.base, hL, rfl, hγ, hp.gammaGeOne, hs', hu.hθ,
    mul_nonneg (by linarith : 0 ≤ S.guard) hpos.le, hsmall, hu.htail, ?_, ?_⟩
  · exact scale_guard hq (mul_le_mul_of_nonneg_right hg hpos.le) hj hD hguard'
      (envelope_bound hp hC hgrowth hu.valid.hH ho.start ho.width)
  · rw [hc]
    exact (S.grid d Y).cost_bound hq' hp.gammaGeOne hs' hu.hρ h.reserve_pos rfl hu.valid.hH
      hsmall hroom.1 hroom.2

end LambertDigits.Resonance.Lattice.Scales
