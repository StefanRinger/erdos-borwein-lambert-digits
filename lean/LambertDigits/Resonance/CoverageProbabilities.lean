import LambertDigits.Resonance.CoverageGood
import LambertDigits.Resonance.CoverageHits
import LambertDigits.Resonance.SplitCoverage
import LambertDigits.Resonance.HeightBands

/-! # Model hits for one class and for two classes -/

noncomputable section
open Filter Finset Real
open scoped Classical Topology
namespace LambertDigits.Resonance.Lattice.Scales
open LambertDigits.MultiValue.Model
open LambertDigits.MultiValue.Model.Exponential
open LambertDigits.Normality.Divergence.Exponential.ActiveParameters
open LambertDigits.Digits.Foundation.PoissonCells
open LambertDigits.Digits.Foundation.EntropyTransfer
variable {S : Scales}

def profileCardModel (S : Scales) {a : Fin 1 → ℕ} (d : MultiValueData a) (Y j : ℕ)
    (z : Fin 1 → ℕ) : Option ℤ := some (cardSize S.t S.r (vbar d Y) j (z 0))

def profileReserve (S : Scales) {a : Fin 1 → ℕ} (d : MultiValueData a) (Y : ℕ) (u : ℤ) :=
  modelReserve ((S.grid d Y).b u) (S.H d Y) S.t (L0 d.majorantModel Y)

def splitCardModel (S : Scales) {a : Fin 2 → ℕ} (d : MultiValueData a) (Y : ℕ) :=
  SplitPoisson.modelCard (d.classWindowMass Y) S.t S.r (L0 d.majorantModel Y) (vbar d Y)

theorem Valid.profile_hits {a : Fin 1 → ℕ} {d : MultiValueData a}
    (h : S.Valid d) (hhit : S.hit = stripConstant S.t (S.ε / 2)) :
    ∀ᶠ Y in atTop, (S.grid d Y).Hits (d.classWindowMass Y) (S.profileCardModel d Y)
      (S.profileReserve d Y) (S.t * S.concentration) := by
  have ht := h.ht
  have hε := h.hε
  have hmass := (mu_tendsto d.majorantModel).eventually
    (profileStripHits S.t ht (S.ε / 2) (by positivity))
  filter_upwards [h.eventually_good, hmass] with Y hy hm
  have he : d.classWindowMass Y = fun _ : Fin 1 => mu d.majorantModel Y := by
    ext i
    rw [Fin.eq_zero i]
    have he := d.sum_classWindowMass Y
    rw [Fin.sum_univ_one] at he
    exact he
  have hconst : S.t * S.concentration = stripConstant S.t (S.ε / 2) := by
    unfold concentration
    rw [mul_div_cancel₀ _ (by positivity : (S.t : ℝ) ≠ 0), hhit]
  rw [he, hconst]
  intro u j hj hj'
  obtain ⟨hb, hr⟩ := hm _ _ (S.k Y) S.r j _ (vbar d Y) hy.hlo hy.hhi hj hj'
    hy.htL hy.hL hy.valid.hk.le
  refine ⟨fun i hi => hb i ?_, hr⟩
  have hb := (S.grid d Y).block_le hy.valid hi
  rw [Nat.cast_add, Nat.cast_one] at hb
  exact hb

theorem Valid.split_fits {a : Fin 2 → ℕ} {d : MultiValueData a}
    (h : S.Valid d) (hε : S.ε = 1)
    (hm : ∀ᶠ Y : ℕ in atTop, 2 ≤ d.classWindowMass Y 0 ∧ 2 ≤ d.classWindowMass Y 1) :
    ∀ᶠ Y in atTop, ∃ D : SplitPoisson.Parameters,
      SplitPoisson.Fits (S.grid d Y) D (d.classWindowMass Y) (MembershipParameters.center d Y) ∧
      D.c = fixedRadiusPoissonConstant 4 := by
  obtain ⟨M, hM⟩ := SplitPoisson.parameters_exist
  filter_upwards [h.eventually_good, hm, (mu_tendsto d.majorantModel).eventually_ge_atTop M]
    with Y hy hm hμ
  have he : mu d.majorantModel Y = d.classWindowMass Y 0 + d.classWindowMass Y 1 := by
    have ht := d.sum_classWindowMass Y
    rw [Fin.sum_univ_two] at ht
    exact ht.symm
  have ht := h.ht
  have htL := hy.htL
  obtain ⟨D, h₀, h₁, hL, hc⟩ := hM (d.classWindowMass Y) hm.1 hm.2 (he ▸ hμ)
    (L0 d.majorantModel Y) (by omega)
  have hH := hy.hhi
  have hH' := hy.hlo
  rw [he] at hH
  rw [he, hε, one_div, inv_mul_eq_div] at hH'
  refine ⟨D, ⟨hy.valid, h₀, h₁, hL, ?_, hH', hH, ?_⟩, hc⟩
  · change S.t ≤ L0 d.majorantModel Y
    omega
  · dsimp only [grid, vbar]
    rw [he]

theorem Valid.split_hits {a : Fin 2 → ℕ} {d : MultiValueData a}
    (h : S.Valid d) (hε : S.ε = 1) (hhit : S.hit = SplitPoisson.hitConstant S.t)
    (hm : ∀ᶠ Y : ℕ in atTop, 2 ≤ d.classWindowMass Y 0 ∧ 2 ≤ d.classWindowMass Y 1) :
    ∀ᶠ Y in atTop, (S.grid d Y).Hits (d.classWindowMass Y) (S.splitCardModel d Y)
      (fun _ => Set.univ) (S.t * S.concentration) := by
  filter_upwards [h.split_fits hε hm] with Y hY
  obtain ⟨D, hf, hc⟩ := hY
  unfold concentration
  rw [mul_div_cancel₀ _ (Nat.cast_pos.mpr h.ht : (0 : ℝ) < S.t).ne', hhit]
  exact SplitPoisson.hits hf hc

end LambertDigits.Resonance.Lattice.Scales
