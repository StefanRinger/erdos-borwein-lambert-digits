import LambertDigits.Normality.Divergence.PisotEndpoints
import LambertDigits.Applications.Extensions.PrimeFour
import LambertDigits.Applications.Extensions.QuadraticTransport
import LambertDigits.Applications.Extensions.QuadraticCorrectionDensity
import LambertDigits.Applications.Extensions.NegativeReciprocalSeries
import LambertDigits.NumberFields.Quadratic.MatrixSquare
import LambertDigits.NumberFields.Quadratic.MainCoefficients
import LambertDigits.Applications.Extensions.LucasDigits
import LambertDigits.Applications.Extensions.LucasDensity
import LambertDigits.Applications.Extensions.DensityOneConvergence

/-! Pure quadratic assembly, retaining both signs,
the original consecutive pair and the normalized even U-series. -/
noncomputable section
open Filter Finset
open scoped BigOperators Topology Classical
namespace LambertDigits.Applications.Extensions

private theorem matrixMStarTorus
    (q : ℕ) (hq : 2 ≤ q) (A : Matrix (Fin q) (Fin q) ℤ) (β : ℝ)
    (hA : LambertDigits.Pisot.Transfer.IsPisotMatrix A β) (v : Fin q → ℤ) (hv : v ≠ 0)
    (a : ℕ) (u : ℕ → ℤ) (hu : LambertDigits.Resonance.ZeroBlocks.IsMStar a u) :
    LambertDigits.Pisot.Geometry.HaarGeneric (LambertDigits.Pisot.Transfer.matrixOrbit A (LambertDigits.Pisot.Transfer.matrixSeriesPoint A β v u)) :=
  LambertDigits.Normality.Divergence.theoremJ q hq A β hA v hv a u (LambertDigits.Normality.Divergence.isMStarDiv_of_isMStar hu)

private theorem scalarMStarTorus
    (β : ℝ) (hβ : LambertDigits.Pisot.Geometry.IsPisot β) (hβint : ¬ LambertDigits.Pisot.Geometry.IsIntegerBase β)
    (a : ℕ) (u : ℕ → ℤ) (hu : LambertDigits.Resonance.ZeroBlocks.IsMStar a u) :
    LambertDigits.Pisot.Geometry.HaarGeneric (LambertDigits.Pisot.Geometry.torusPowerOrbit β
      (LambertDigits.Pisot.Geometry.betaSeries β u) (LambertDigits.Pisot.Geometry.pisotDegree β)) :=
  LambertDigits.Normality.Divergence.pisotMStar_torus β hβ (LambertDigits.Pisot.Geometry.two_le_pisotDegree_of_not_integer hβ hβint)
    a u (LambertDigits.Normality.Divergence.isMStarDiv_of_isMStar hu)

private theorem lambertTorus
    (β : ℝ) (hβ : LambertDigits.Pisot.Geometry.IsPisot β) (hβint : ¬ LambertDigits.Pisot.Geometry.IsIntegerBase β) :
    LambertDigits.Pisot.Geometry.HaarGeneric (LambertDigits.Pisot.Geometry.torusPowerOrbit β
      (LambertDigits.Pisot.Transfer.erdosBorweinBeta β) (LambertDigits.Pisot.Geometry.pisotDegree β)) :=
  LambertDigits.Normality.Divergence.pisotLambertTorus β hβ (LambertDigits.Pisot.Geometry.two_le_pisotDegree_of_not_integer hβ hβint)

private theorem lambertNormal
    (β : ℝ) (hβ : LambertDigits.Pisot.Geometry.IsPisot β) (hβint : ¬ LambertDigits.Pisot.Geometry.IsIntegerBase β) :
    LambertDigits.Pisot.Geometry.IsBetaNormal β (LambertDigits.Pisot.Transfer.erdosBorweinBeta β) :=
  LambertDigits.Normality.Divergence.pisotLambertNormal β hβ (LambertDigits.Pisot.Geometry.two_le_pisotDegree_of_not_integer hβ hβint)

private theorem oddLambertDifference_torus_uncond
    {β : ℝ} (hβ : LambertDigits.Pisot.Geometry.IsPisot β) (hInt : ¬ LambertDigits.Pisot.Geometry.IsIntegerBase β) :
    LambertDigits.Pisot.Geometry.HaarGeneric (LambertDigits.Pisot.Geometry.torusPowerOrbit β
      (LambertDigits.Pisot.Transfer.erdosBorweinBeta β - LambertDigits.Pisot.Transfer.erdosBorweinBeta (β ^ 2))
      (LambertDigits.Pisot.Geometry.pisotDegree β)) := by
  have hh := scalarMStarTorus β hβ hInt 2
    LambertDigits.Pisot.Transfer.oddDivisorSum LambertDigits.Pisot.Transfer.oddDivisorSum_isMStar
  rwa [LambertDigits.Pisot.Transfer.betaSeries_oddDivisorSum_eq_lambertDifference hβ.1] at hh

private theorem corollary_10_7_positive_torus_uncond (k : ℤ) (hk : 3 ≤ k) :
    LambertDigits.Pisot.Geometry.HaarGeneric (LambertDigits.Pisot.Geometry.torusPowerOrbit (LambertDigits.Pisot.Transfer.quadraticBeta k 1)
      (LambertDigits.Pisot.Transfer.quadraticUSeries k 1) 2) := by
  have h : LambertDigits.Pisot.Transfer.QuadraticParameters k 1 := Or.inr ⟨rfl, hk⟩
  have hh := oddLambertDifference_torus_uncond
    (LambertDigits.Pisot.Transfer.quadraticBeta_isPisot h) (LambertDigits.Pisot.Transfer.quadraticBeta_not_integer h)
  rw [LambertDigits.Pisot.Transfer.quadraticBeta_degree h] at hh
  have hs := LambertDigits.Pisot.Transfer.haarGeneric_quadratic_scale h _ hh
  rwa [← LambertDigits.Pisot.Transfer.quadraticUSeries_eq_lambert_difference hk] at hs

private theorem corollary_10_7_even_torus_uncond (k : ℤ) (hk : 1 ≤ k) :
    LambertDigits.Pisot.Geometry.HaarGeneric (LambertDigits.Pisot.Geometry.torusPowerOrbit (LambertDigits.Pisot.Transfer.quadraticBeta k (-1) ^ 2)
      (LambertDigits.Pisot.Transfer.quadraticNormalizedEvenU k (-1)) 2) := by
  have h : LambertDigits.Pisot.Transfer.QuadraticParameters k (-1) := Or.inl ⟨rfl, hk⟩
  have hh := oddLambertDifference_torus_uncond
    (LambertDigits.Pisot.Transfer.quadraticBeta_sq_isPisot h) (LambertDigits.Pisot.Transfer.quadraticBeta_sq_not_integer h)
  rw [LambertDigits.Pisot.Transfer.quadraticBeta_sq_degree h] at hh
  rwa [← LambertDigits.Pisot.Transfer.quadraticNormalizedEvenU_eq_lambert_difference h] at hh

private theorem main_series_assumptions_uncond :
    LambertDigits.NumberFields.Quadratic.MainSeriesAssumptions where
  u k hk := by
    have hp : LambertDigits.Pisot.Transfer.QuadraticParameters k (-1) := Or.inl ⟨rfl, hk⟩
    have hsq := matrixMStarTorus 2 (by decide)
      (LambertDigits.NumberFields.Quadratic.quadraticPhi k (-1) ^ 2) (LambertDigits.Pisot.Transfer.quadraticBeta k (-1) ^ 2)
      (LambertDigits.NumberFields.Quadratic.quadraticPhi_sq_isPisot hp)
      (LambertDigits.NumberFields.Quadratic.quadraticTrace k) (LambertDigits.NumberFields.Quadratic.quadraticTrace_ne_zero k)
      2 LambertDigits.Pisot.Transfer.oddDivisorSum LambertDigits.Pisot.Transfer.oddDivisorSum_isMStar
    have h := LambertDigits.Pisot.Transfer.haarGeneric_matrixOrbit_square_series
      (LambertDigits.NumberFields.Quadratic.quadraticPhi_isPisot hp) (LambertDigits.NumberFields.Quadratic.quadraticTrace k)
      LambertDigits.Pisot.Transfer.oddDivisorSum hsq
    rw [LambertDigits.NumberFields.Quadratic.expandingPart_quadraticTrace hp,
      LambertDigits.NumberFields.Quadratic.matrixOrbit_quadratic_powerPoint hp] at h
    exact h
  v k hk := by
    have hp : LambertDigits.Pisot.Transfer.QuadraticParameters k (-1) := Or.inl ⟨rfl, hk⟩
    have h := matrixMStarTorus 2 (by decide)
      (LambertDigits.NumberFields.Quadratic.quadraticPhi k (-1)) (LambertDigits.Pisot.Transfer.quadraticBeta k (-1))
      (LambertDigits.NumberFields.Quadratic.quadraticPhi_isPisot hp)
      (LambertDigits.NumberFields.Quadratic.quadraticTrace k) (LambertDigits.NumberFields.Quadratic.quadraticTrace_ne_zero k)
      2 LambertDigits.NumberFields.Quadratic.oddTau LambertDigits.NumberFields.Quadratic.oddTau_isMStar
    rw [LambertDigits.Pisot.Transfer.matrixSeriesPoint, LambertDigits.NumberFields.Quadratic.expandingPart_quadraticTrace hp,
      LambertDigits.NumberFields.Quadratic.matrixOrbit_quadratic_powerPoint hp] at h
    exact h

/-- Paper: cor:quadratic-reciprocals (Corollary 9.16).
The ε = +1 case from `LambertDigits.NumberFields.Galois.cor_10_7_eps_plus` (nonnormality and
natural zero frequency one for the reciprocal V-series) is unconditional.
-/
theorem quadraticReciprocalLaws
    (k ε : ℤ) (hp : (ε = -1 ∧ 1 ≤ k) ∨ (ε = 1 ∧ 3 ≤ k)) :
    let Δ : ℝ := (k : ℝ) ^ 2 - 4 * (ε : ℝ)
    let β : ℝ := ((k : ℝ) + Real.sqrt Δ) / 2
    let u_rec : ℝ :=
      ∑' n : ℕ+, (1 : ℝ) / (LambertDigits.Pisot.Transfer.quadraticU k ε (n : ℕ) : ℝ)
    let v_rec : ℝ :=
      ∑' n : ℕ+, (1 : ℝ) / (LambertDigits.Pisot.Transfer.quadraticV k ε (n : ℕ) : ℝ)
    let u_even : ℝ := (Real.sqrt Δ)⁻¹ *
      ∑' n : ℕ+, (1 : ℝ) / (LambertDigits.Pisot.Transfer.quadraticU k ε (2 * (n : ℕ)) : ℝ)
    LambertDigits.Pisot.Geometry.HaarGeneric (LambertDigits.Pisot.Geometry.torusPowerOrbit β u_rec 2) ∧
    LambertDigits.Pisot.Geometry.IsBetaNormal β u_rec ∧
    (ε = -1 →
      LambertDigits.Pisot.Geometry.HaarGeneric (LambertDigits.Pisot.Geometry.torusPowerOrbit β v_rec 2) ∧
      LambertDigits.Pisot.Geometry.IsBetaNormal β v_rec ∧
      LambertDigits.Pisot.Geometry.HaarGeneric (LambertDigits.Pisot.Geometry.torusPowerOrbit (β ^ 2) u_even 2) ∧
      LambertDigits.Pisot.Geometry.IsBetaNormal (β ^ 2) u_even) ∧
    (ε = 1 →
      ¬ LambertDigits.Pisot.Geometry.IsBetaNormal β v_rec ∧
      Tendsto (LambertDigits.NumberFields.Galois.fullGreedyZeroNaturalFrequency β v_rec) atTop (𝓝 1)) := by
  change
    LambertDigits.Pisot.Geometry.HaarGeneric (LambertDigits.Pisot.Geometry.torusPowerOrbit (LambertDigits.Pisot.Transfer.quadraticBeta k ε)
      (LambertDigits.Pisot.Transfer.quadraticUSeries k ε) 2) ∧
    LambertDigits.Pisot.Geometry.IsBetaNormal (LambertDigits.Pisot.Transfer.quadraticBeta k ε)
      (LambertDigits.Pisot.Transfer.quadraticUSeries k ε) ∧
    (ε = -1 →
      LambertDigits.Pisot.Geometry.HaarGeneric (LambertDigits.Pisot.Geometry.torusPowerOrbit (LambertDigits.Pisot.Transfer.quadraticBeta k ε)
        (LambertDigits.Pisot.Transfer.quadraticVSeries k ε) 2) ∧
      LambertDigits.Pisot.Geometry.IsBetaNormal (LambertDigits.Pisot.Transfer.quadraticBeta k ε)
        (LambertDigits.Pisot.Transfer.quadraticVSeries k ε) ∧
      LambertDigits.Pisot.Geometry.HaarGeneric (LambertDigits.Pisot.Geometry.torusPowerOrbit (LambertDigits.Pisot.Transfer.quadraticBeta k ε ^ 2)
        (LambertDigits.Pisot.Transfer.quadraticNormalizedEvenU k ε) 2) ∧
      LambertDigits.Pisot.Geometry.IsBetaNormal (LambertDigits.Pisot.Transfer.quadraticBeta k ε ^ 2)
        (LambertDigits.Pisot.Transfer.quadraticNormalizedEvenU k ε)) ∧
    (ε = 1 →
      ¬ LambertDigits.Pisot.Geometry.IsBetaNormal (LambertDigits.Pisot.Transfer.quadraticBeta k ε)
        (LambertDigits.Pisot.Transfer.quadraticVSeries k ε) ∧
      Tendsto (LambertDigits.NumberFields.Galois.fullGreedyZeroNaturalFrequency (LambertDigits.Pisot.Transfer.quadraticBeta k ε)
        (LambertDigits.Pisot.Transfer.quadraticVSeries k ε)) atTop (𝓝 1))
  have hKorr := LambertDigits.NumberFields.Quadratic.correction_assumptions
    LambertDigits.Additive.Assembly.standard_prime_reciprocals_mod_four_divergence
  rcases hp with ⟨rfl, hk⟩ | ⟨rfl, hk⟩
  · have hp' : LambertDigits.Pisot.Transfer.QuadraticParameters k (-1) := Or.inl ⟨rfl, hk⟩
    have hu := LambertDigits.NumberFields.Quadratic.negative_u_torus_from_components hKorr
      LambertDigits.NumberFields.Quadratic.negative_series_identities main_series_assumptions_uncond k hk
    have hv := LambertDigits.NumberFields.Quadratic.negative_v_torus_from_components hKorr
      LambertDigits.NumberFields.Quadratic.negative_series_identities main_series_assumptions_uncond k hk
    have hev := corollary_10_7_even_torus_uncond k hk
    have hevN : LambertDigits.Pisot.Geometry.IsBetaNormal (LambertDigits.Pisot.Transfer.quadraticBeta k (-1) ^ 2)
        (LambertDigits.Pisot.Transfer.quadraticNormalizedEvenU k (-1)) := by
      apply (LambertDigits.Pisot.Parry.lemma_9_2_ii (LambertDigits.Pisot.Transfer.quadraticBeta_sq_isPisot hp') _).mpr
      exact (LambertDigits.Pisot.Transfer.quadraticBeta_sq_degree hp').symm ▸ hev
    refine ⟨hu, LambertDigits.NumberFields.Quadratic.quadratic_normal_of_torus LambertDigits.Pisot.Parry.bertrandMathis hp' hu,
      fun _ => ⟨hv, LambertDigits.NumberFields.Quadratic.quadratic_normal_of_torus LambertDigits.Pisot.Parry.bertrandMathis hp' hv,
        hev, hevN⟩, ?_⟩
    intro hpos
    norm_num at hpos
  · have hp' : LambertDigits.Pisot.Transfer.QuadraticParameters k 1 := Or.inr ⟨rfl, hk⟩
    have hu := corollary_10_7_positive_torus_uncond k hk
    refine ⟨hu, LambertDigits.NumberFields.Quadratic.quadratic_normal_of_torus LambertDigits.Pisot.Parry.bertrandMathis hp' hu,
      ?_, fun _ => LambertDigits.NumberFields.Galois.cor_10_7_eps_plus hk⟩
    intro hneg
    norm_num at hneg

/-- Paper: cor:quadratic-reciprocals (Corollary 9.16), the literal pair
orbit for epsilon=+1 tends to zero in natural density.
-/
alias quadraticPositivePairDensity := LambertDigits.NumberFields.Galois.lucasPlus_pair_converges_in_density

/-- Paper: cor:quadratic-reciprocals (Corollary 9.16), one common set
of natural density one on which the full consecutive pair converges to zero.
-/
theorem quadraticPositivePairDensityOne {k : ℤ} (hk : 3 ≤ k) :
    ∃ S : Set ℕ,
      Tendsto (fun N : ℕ => (((range N).filter (fun n => n ∈ S)).card : ℝ) / N)
        atTop (𝓝 1) ∧
      Tendsto (LambertDigits.Pisot.Geometry.torusPowerOrbit (LambertDigits.Pisot.Transfer.quadraticBeta k 1)
        (LambertDigits.Pisot.Transfer.quadraticVSeries k 1) 2) (atTop ⊓ 𝓟 S) (𝓝 0) := by
  obtain ⟨S, hS, hlim⟩ := densityOneSetOfCesaroZero
    (fun n => dist (LambertDigits.Pisot.Geometry.torusPowerOrbit (LambertDigits.Pisot.Transfer.quadraticBeta k 1)
      (LambertDigits.Pisot.Transfer.quadraticVSeries k 1) 2 n) 0)
    (fun _ => dist_nonneg) (LambertDigits.NumberFields.Galois.lucasPlus_pair_mean_zero hk)
  exact ⟨S, hS, tendsto_iff_dist_tendsto_zero.mpr hlim⟩

end LambertDigits.Applications.Extensions
#print axioms LambertDigits.Applications.Extensions.quadraticReciprocalLaws
#print axioms LambertDigits.Applications.Extensions.quadraticPositivePairDensity

#print axioms LambertDigits.Applications.Extensions.quadraticPositivePairDensityOne
