import LambertDigits.Foundations.Canonical.Poisson_Hits.MomentsTauKernel
import LambertDigits.Foundations.Canonical.Poisson_Hits.PairsTauExcess
import LambertDigits.Arithmetic.Model.SquareRates

/-!
# Target square sum and positive pair error in the tau array

The comparison of v₂(τ) additionally needs the arithmetically controlled
exception from large prime squares. The factor L′ in the pair statistic
is retained. It does not produce a factor G.
-/

noncomputable section
open Filter Finset
open scoped BigOperators Topology Classical

namespace LambertDigits.Poisson.Hits
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray
set_option backward.isDefEq.respectTransparency false

/-- The additional square error remains asymptotically zero even after
the sharp pair-statistic majorant L′. -/
theorem LPrime_squareMass_tendsto :
    Tendsto (fun Y => (LPrime Y : ℝ) * squareMass Y) atTop (𝓝 0) := by
  have hh : Tendsto (fun Y => 12 / lambda Y ^ 7) atTop (𝓝 0) :=
    ((tendsto_pow_atTop (by decide : (7 : ℕ) ≠ 0)).comp lambda_tendsto).const_div_atTop 12
  apply squeeze_zero' (Eventually.of_forall (fun Y =>
    mul_nonneg (Nat.cast_nonneg _) (squareMass_nonneg Y))) _ hh
  filter_upwards [lambda_tendsto.eventually_ge_atTop 18, eventually_squareMass_le]
    with Y hlambda hs
  have hL : (LPrime Y : ℝ) ≤ 2 * lambda Y ^ 2 := by
    have := LPrime_add_one_le_two_lambda_sq hlambda
    linarith
  calc
    (LPrime Y : ℝ) * squareMass Y ≤ (2 * lambda Y ^ 2) * (6 / lambda Y ^ 9) :=
      mul_le_mul hL hs (squareMass_nonneg Y) (by positivity)
    _ = 12 / lambda Y ^ 7 := by field_simp; ring

/-- The unchanged coupling and remainder-cap error, together with large squares. -/
def tauPairError (Y : ℝ) : ℝ :=
  pairCouplingErrorSharp Y + (LPrime Y : ℝ) * squareMass Y

theorem tauPairError_nonneg (Y : ℝ) : 0 ≤ tauPairError Y :=
  add_nonneg (pair_coupling_error_sharp_nonneg Y)
    (mul_nonneg (Nat.cast_nonneg _) (squareMass_nonneg Y))

theorem tauPairError_tendsto : Tendsto tauPairError atTop (𝓝 0) := by
  have h := pair_coupling_error_sharp_tendsto.add LPrime_squareMass_tendsto
  change Tendsto (fun Y => tauPairError Y) atTop (𝓝 0)
  unfold tauPairError
  simpa only [add_zero] using h

/-- The direct source-pair majorant, before inserting the excess. -/
def tauSourcesPairMajorant (R : ℕ) (Y : ℝ) : ℝ :=
  2 * (1 + 4 * Q Y / N Y) *
    ((∑ γ : LambertDigits.Digits.Laws.OddResidue R, tauCollisionMean R γ Y) +
      (TauArray.G R : ℝ) * collisionBoundaryMean Y (1 / 2)) + tauPairError Y

/-- After inserting the full positive excess, the limit is the prescribed
target square sum. -/
def tauPairMajorant (π : LambertDigits.Digits.Laws.MarkDensity) (R : ℕ) (Y : ℝ) : ℝ :=
  (1 + 4 * Q Y / N Y) *
    ((∑ γ : LambertDigits.Digits.Laws.OddResidue R, (π R γ) ^ 2) +
      2 * LambertDigits.Sieve.Shared.excessTau π R Y +
      2 * TauArray.G R * collisionBoundaryMean Y (1 / 2)) + tauPairError Y

theorem tau_sources_pair_majorant_le (π : LambertDigits.Digits.Laws.MarkDensity) (R : ℕ)
    {Y : ℝ} (hY : 0 < Y) :
    tauSourcesPairMajorant R Y ≤ tauPairMajorant π R Y := by
  have hc : 0 ≤ 1 + 4 * (Q Y : ℝ) / N Y := by
    have := N_pos hY
    positivity
  have hs := tau_collision_mean_sum_le π R Y
  unfold tauSourcesPairMajorant tauPairMajorant
  refine add_le_add ?_ le_rfl
  calc
    _ = (1 + 4 * (Q Y : ℝ) / N Y) *
        (2 * (∑ γ : LambertDigits.Digits.Laws.OddResidue R, tauCollisionMean R γ Y) +
          2 * TauArray.G R * collisionBoundaryMean Y (1 / 2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add hs le_rfl) hc

theorem tau_pair_majorant_tendsto {l : Filter ℝ} (hl : l ≤ atTop)
    (π : LambertDigits.Digits.Laws.MarkDensity) (R : ℕ)
    (hex : Tendsto (LambertDigits.Sieve.Shared.excessTau π R) l (𝓝 0)) :
    Tendsto (tauPairMajorant π R) l
      (𝓝 (∑ γ : LambertDigits.Digits.Laws.OddResidue R, (π R γ) ^ 2)) := by
  have hq : Tendsto (fun Y => 4 * (Q Y : ℝ) / N Y) l (𝓝 0) := by
    simpa only [mul_zero, mul_div_assoc] using
      ((Q_div_N_tendsto.mono_left hl).const_mul 4)
  have hb := (collisionBoundaryMean_half_tendsto.mono_left hl).const_mul
    (2 * TauArray.G R : ℝ)
  have hc := tauPairError_tendsto.mono_left hl
  have h := ((hq.const_add 1).mul
    (((hex.const_mul 2).const_add
      (∑ γ : LambertDigits.Digits.Laws.OddResidue R, (π R γ) ^ 2)).add hb)).add hc
  norm_num only [add_zero, mul_zero, one_mul] at h
  change Tendsto (fun Y => tauPairMajorant π R Y) l _
  unfold tauPairMajorant
  exact h

/-- Exact normalized target square sum when the number of height cells is positive. -/
theorem tau_q_target_normalized (π : LambertDigits.Digits.Laws.MarkDensity) (R : ℕ)
    {Y : ℝ} (hJ : 0 < J Y (1 / 2)) (F : tauField Y R) :
    F.qTarget (fun _ => TauArray.target π R) / (J Y (1 / 2) * TauArray.G R : ℕ) =
      (∑ γ : LambertDigits.Digits.Laws.OddResidue R, (π R γ) ^ 2) / TauArray.G R := by
  rw [TauArray.q_target_exact, Nat.cast_mul]
  have hJr : (J Y (1 / 2) : ℝ) ≠ 0 := by exact_mod_cast hJ.ne'
  field_simp

/-- The weighted source mean Fλ/I suffices for exactly the first-moment
hypothesis of the marked window core. -/
theorem tau_first_moment_from_source_moment {l : Filter ℝ} (hl : l ≤ atTop)
    (π : LambertDigits.Digits.Laws.MarkDensity) (R : ℕ) (F : ∀ Y, tauField Y R)
    (hfirstI : Tendsto (fun Y => (F Y).fTarget (fun _ => TauArray.target π R) /
      (I Y (1 / 2) : ℝ)) l
      (𝓝 (∑ γ : LambertDigits.Digits.Laws.OddResidue R, (π R γ) ^ 2))) :
    Tendsto (fun Y => ((F Y).fTarget (fun _ => TauArray.target π R) -
      (F Y).qTarget (fun _ => TauArray.target π R)) /
        (J Y (1 / 2) * TauArray.G R : ℕ)) l (𝓝 0) := by
  have hh := hfirstI.mul ((tau_incidence_cell_ratio R).mono_left hl)
  have hlim : Tendsto (fun Y =>
      (F Y).fTarget (fun _ => TauArray.target π R) /
        (J Y (1 / 2) * TauArray.G R : ℕ)) l
      (𝓝 ((∑ γ : LambertDigits.Digits.Laws.OddResidue R, (π R γ) ^ 2) / TauArray.G R)) := by
    have ht : (∑ γ : LambertDigits.Digits.Laws.OddResidue R, (π R γ) ^ 2) *
        (1 / TauArray.G R : ℝ) =
        (∑ γ : LambertDigits.Digits.Laws.OddResidue R, (π R γ) ^ 2) / TauArray.G R := by ring
    rw [ht] at hh
    apply hh.congr'
    filter_upwards [minus_cell_incidence_pos.filter_mono hl] with Y hJI
    have hIr : (I Y (1 / 2) : ℝ) ≠ 0 := by exact_mod_cast hJI.2.ne'
    field_simp
  have hs := hlim.sub_const ((∑ γ : LambertDigits.Digits.Laws.OddResidue R, (π R γ) ^ 2) / TauArray.G R)
  rw [sub_self] at hs
  apply hs.congr'
  filter_upwards [minus_cell_incidence_pos.filter_mono hl] with Y hJI
  rw [sub_div, tau_q_target_normalized π R hJI.1]

/-- The actual arithmetic source-pair transfer, together with the positive
full excess, gives exactly the marked pair hypothesis. -/
theorem tau_positive_pair_error {l : Filter ℝ} (hl : l ≤ atTop)
    (π : LambertDigits.Digits.Laws.MarkDensity) (R : ℕ) (F : ∀ Y, tauField Y R)
    (htransfer : ∀ᶠ Y in l, (F Y).Ptwo / I Y (1 / 2) ≤ tauSourcesPairMajorant R Y)
    (hex : Tendsto (LambertDigits.Sieve.Shared.excessTau π R) l (𝓝 0)) :
    Tendsto (fun Y => max 0
      (((F Y).Ptwo - (F Y).qTarget (fun _ => TauArray.target π R)) /
        (J Y (1 / 2) * TauArray.G R : ℕ))) l (𝓝 0) := by
  let A : ℝ := ∑ γ : LambertDigits.Digits.Laws.OddResidue R, (π R γ) ^ 2
  have hupper := (tau_pair_majorant_tendsto hl π R hex).mul
    ((tau_incidence_cell_ratio R).mono_left hl)
  have ht : A * (1 / TauArray.G R : ℝ) - A / TauArray.G R = 0 := by ring
  have hmax := (tendsto_const_nhds (x := (0 : ℝ))).max
    (hupper.sub_const (A / TauArray.G R))
  change Tendsto _ l (𝓝 (max 0 (A * (1 / TauArray.G R) - A / TauArray.G R))) at hmax
  rw [ht, max_self] at hmax
  apply squeeze_zero' (Eventually.of_forall (fun _ => le_max_left _ _)) _ hmax
  filter_upwards [htransfer, minus_cell_incidence_pos.filter_mono hl,
    (eventually_gt_atTop (0 : ℝ)).filter_mono hl] with Y hpair hJI hY
  have hb := hpair.trans (tau_sources_pair_majorant_le π R hY)
  have hnorm := mul_le_mul_of_nonneg_right hb
    (div_nonneg (Nat.cast_nonneg (I Y (1 / 2)))
      (Nat.cast_nonneg (J Y (1 / 2) * TauArray.G R)) :
        (0 : ℝ) ≤ (I Y (1 / 2) : ℝ) / (J Y (1 / 2) * TauArray.G R : ℕ))
  have hIr : (I Y (1 / 2) : ℝ) ≠ 0 := by exact_mod_cast hJI.2.ne'
  have heq : (F Y).Ptwo / I Y (1 / 2) *
      ((I Y (1 / 2) : ℝ) / (J Y (1 / 2) * TauArray.G R : ℕ)) =
      (F Y).Ptwo / (J Y (1 / 2) * TauArray.G R : ℕ) := by field_simp
  rw [heq] at hnorm
  apply max_le_max le_rfl
  rw [sub_div, tau_q_target_normalized π R hJI.1]
  change (F Y).Ptwo / (J Y (1 / 2) * TauArray.G R : ℕ) - A / TauArray.G R ≤ _
  linarith

#print axioms LPrime_squareMass_tendsto
#print axioms tau_first_moment_from_source_moment
#print axioms tau_positive_pair_error

end LambertDigits.Poisson.Hits
