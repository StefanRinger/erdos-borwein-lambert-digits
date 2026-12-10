import LambertDigits.Foundations.Canonical.Poisson_Hits.VectorTauGeneral
import LambertDigits.Poisson.Hits.VectorFrequencies

/-! # Actual Poisson vectors at arbitrary fixed marked height patterns

This additional measure and frequency conclusion uses the general marked
characteristic-function chain and the established vector adapters.
The required result is neither changed nor given an extra hypothesis.

The number r of distinct integer heights and the mark resolution R >= 1
are independent choices. The actual counting vector is placed on
Fin (r * G R) through finProdFinEquiv. Its intensity at (i,gamma) is pi R gamma.
The asserted independence concerns distinct heights and the disjoint mark
classes of one fixed modulus, not different resolutions of the same mark.

Dimension zero and zero intensities are allowed.
-/

noncomputable section
open Finset Filter MeasureTheory
open scoped BigOperators Classical Topology NNReal

namespace LambertDigits.Poisson.Hits
set_option backward.isDefEq.respectTransparency false

/-- The same flattened encoding for angles and prescribed hit counts. -/
def tauPatternsFlat {A : Type*} (R : ℕ) {r : ℕ}
    (v : Fin r → LambertDigits.Digits.Laws.OddResidue R → A)
    (z : Fin (r * TauArray.G R)) : A :=
  v (finProdFinEquiv.symm z).1 (TauArray.cellMark R z)

def tauPatternsUnfold {A : Type*} (R : ℕ) {r : ℕ}
    (v : Fin (r * TauArray.G R) → A)
    (i : Fin r) (gamma : LambertDigits.Digits.Laws.OddResidue R) : A :=
  v (finProdFinEquiv (i, Fintype.equivFin (LambertDigits.Digits.Laws.OddResidue R) gamma))

@[simp] theorem tau_patterns_flat_unfold {A : Type*} (R : ℕ) {r : ℕ}
    (v : Fin (r * TauArray.G R) → A) :
    tauPatternsFlat R (tauPatternsUnfold R v) = v := by
  funext z
  simpa only [tauPatternsFlat, tauPatternsUnfold, TauArray.cellMark,
    Equiv.apply_symm_apply, Prod.mk.eta] using
    congrArg v ((finProdFinEquiv : Fin r × Fin (TauArray.G R) ≃
      Fin (r * TauArray.G R)).apply_symm_apply z)

@[simp] theorem tau_patterns_unfold_flat {A : Type*} (R : ℕ) {r : ℕ}
    (v : Fin r → LambertDigits.Digits.Laws.OddResidue R → A) :
    tauPatternsUnfold R (tauPatternsFlat R v) = v := by
  funext i gamma
  simp [tauPatternsFlat, tauPatternsUnfold, TauArray.cellMark]

theorem sum_tau_patterns_coordinates {A : Type*} [AddCommMonoid A] (R r : ℕ)
    (f : Fin r → LambertDigits.Digits.Laws.OddResidue R → A) :
    (∑ z : Fin (r * TauArray.G R),
      f (finProdFinEquiv.symm z).1 (TauArray.cellMark R z)) =
      ∑ i : Fin r, ∑ gamma : LambertDigits.Digits.Laws.OddResidue R, f i gamma := by
  calc
    _ = ∑ z : Fin r × Fin (TauArray.G R),
        f z.1 ((Fintype.equivFin (LambertDigits.Digits.Laws.OddResidue R)).symm z.2) :=
      Fintype.sum_equiv finProdFinEquiv.symm _ _ (fun _ => rfl)
    _ = ∑ i : Fin r, ∑ gamma : Fin (TauArray.G R),
        f i ((Fintype.equivFin (LambertDigits.Digits.Laws.OddResidue R)).symm gamma) :=
      Fintype.sum_prod_type _
    _ = _ := by
      apply sum_congr rfl
      intro i _
      exact Fintype.sum_equiv (Fintype.equivFin (LambertDigits.Digits.Laws.OddResidue R)).symm
        _ _ (fun _ => rfl)

theorem prod_tau_patterns_coordinates {A : Type*} [CommMonoid A] (R r : ℕ)
    (f : Fin r → LambertDigits.Digits.Laws.OddResidue R → A) :
    (∏ z : Fin (r * TauArray.G R),
      f (finProdFinEquiv.symm z).1 (TauArray.cellMark R z)) =
      ∏ i : Fin r, ∏ gamma : LambertDigits.Digits.Laws.OddResidue R, f i gamma := by
  calc
    _ = ∏ z : Fin r × Fin (TauArray.G R),
        f z.1 ((Fintype.equivFin (LambertDigits.Digits.Laws.OddResidue R)).symm z.2) :=
      Fintype.prod_equiv finProdFinEquiv.symm _ _ (fun _ => rfl)
    _ = ∏ i : Fin r, ∏ gamma : Fin (TauArray.G R),
        f i ((Fintype.equivFin (LambertDigits.Digits.Laws.OddResidue R)).symm gamma) :=
      Fintype.prod_prod_type _
    _ = _ := by
      apply prod_congr rfl
      intro i _
      exact Fintype.prod_equiv (Fintype.equivFin (LambertDigits.Digits.Laws.OddResidue R)).symm
        _ _ (fun _ => rfl)

/-- All actual positive sources at the specified heights, each with
its actual mark modulo 2^R. -/
def tauPatternsHits (R : ℕ) {r : ℕ} (rho : Fin r → ℤ) (m : ℕ) :
    Fin (r * TauArray.G R) → ℕ :=
  tauPatternsFlat R (fun i gamma =>
    LambertDigits.Digits.Laws.hitTau R 0 gamma (((m : ℤ) + rho i).toNat))

/-- The intensity is independent of the selected height. -/
def tauPatternsIntensity (pi : LambertDigits.Digits.Laws.MarkDensity)
    (hpi : LambertDigits.Digits.Laws.marksDensities pi) (R : ℕ) (hR : 1 ≤ R) (r : ℕ)
    (z : Fin (r * TauArray.G R)) : ℝ≥0 :=
  ⟨TauArray.target pi R z, TauArray.target_nonneg hpi R hR z⟩

@[simp] theorem tau_patterns_intensity_coe (pi : LambertDigits.Digits.Laws.MarkDensity)
    (hpi : LambertDigits.Digits.Laws.marksDensities pi) (R : ℕ) (hR : 1 ≤ R) (r : ℕ)
    (z : Fin (r * TauArray.G R)) :
    (tauPatternsIntensity pi hpi R hR r z : ℝ) =
      pi R (TauArray.cellMark R z) := rfl

theorem window_vector_test_tau_patterns (R : ℕ) {r : ℕ} (rho : Fin r → ℤ)
    (theta : Fin r → LambertDigits.Digits.Laws.OddResidue R → ℝ) (m : ℕ) :
    windowVectorTest (tauPatternsFlat R theta) (tauPatternsHits R rho m) =
      tauIntegerTest R rho theta m := by
  unfold windowVectorTest tauPatternsHits tauPatternsFlat tauIntegerTest
  congr 1
  exact sum_tau_patterns_coordinates R r
    (fun i gamma => theta i gamma *
      (LambertDigits.Digits.Laws.hitTau R 0 gamma (((m : ℤ) + rho i).toNat) : ℝ))

theorem poisson_vector_cf_tau_patterns (pi : LambertDigits.Digits.Laws.MarkDensity)
    (hpi : LambertDigits.Digits.Laws.marksDensities pi) (R : ℕ) (hR : 1 ≤ R) {r : ℕ}
    (theta : Fin r → LambertDigits.Digits.Laws.OddResidue R → ℝ) :
    poissonVectorCF (tauPatternsIntensity pi hpi R hR r)
      (tauPatternsFlat R theta) = tauCoordinatesProduct pi R theta := by
  unfold poissonVectorCF tauCoordinatesProduct tauPoissonMarksProduct
  change (∏ z : Fin (r * TauArray.G R),
    Complex.exp ((pi R (TauArray.cellMark R z) : ℂ) *
      (LambertDigits.Digits.Laws.expI (theta (finProdFinEquiv.symm z).1
        (TauArray.cellMark R z)) - 1))) = _
  exact prod_tau_patterns_coordinates R r
    (fun i gamma => Complex.exp ((pi R gamma : ℂ) *
      (LambertDigits.Digits.Laws.expI (theta i gamma) - 1)))

/-- Weak convergence of the actual empirical counting vectors.
No additional hypothesis on the dimension or positivity of the intensities. -/
theorem tau_patterns_poisson_weak {pi : LambertDigits.Digits.Laws.MarkDensity}
    (hpi : LambertDigits.Digits.Laws.marksDensities pi) {Ys : Set ℝ}
    (h : hitsTauGeneralOn pi Ys) (R : ℕ) (hR : 1 ≤ R)
    {r : ℕ} (rho : Fin r → ℤ) (hrho : Function.Injective rho) :
    Tendsto (scalesVectorDistribution (tauPatternsHits R rho))
      (atTop ⊓ 𝓟 Ys)
      (𝓝 (LambertDigits.Probability.poissonVectorDistribution
        (tauPatternsIntensity pi hpi R hR r))) := by
  apply scales_vector_distribution_weak _ _ inf_le_left
  intro theta
  let theta' := tauPatternsUnfold R theta
  have ht : tauPatternsFlat R theta' = theta := tau_patterns_flat_unfold R theta
  rw [← ht, poisson_vector_cf_tau_patterns]
  simpa only [window_vector_test_tau_patterns] using h R hR r rho hrho theta'

/-- The event of a prescribed pattern in readable height-and-mark notation. -/
def tauPatternsEvent (R : ℕ) {r : ℕ} (rho : Fin r → ℤ)
    (v : Fin r → LambertDigits.Digits.Laws.OddResidue R → ℕ) (m : ℕ) : Prop :=
  ∀ i gamma, LambertDigits.Digits.Laws.hitTau R 0 gamma (((m : ℤ) + rho i).toNat) = v i gamma

theorem tau_patterns_hits_eq_iff (R : ℕ) {r : ℕ} (rho : Fin r → ℤ)
    (v : Fin r → LambertDigits.Digits.Laws.OddResidue R → ℕ) (m : ℕ) :
    tauPatternsHits R rho m = tauPatternsFlat R v ↔
      tauPatternsEvent R rho v m := by
  constructor
  · intro he i gamma
    have hz := congrFun he
      (finProdFinEquiv (i, Fintype.equivFin (LambertDigits.Digits.Laws.OddResidue R) gamma))
    simpa [tauPatternsHits, tauPatternsFlat, TauArray.cellMark] using hz
  · intro he
    funext z
    exact he (finProdFinEquiv.symm z).1 (TauArray.cellMark R z)

/-- The independent product mass with the convention 0^0=1. -/
def tauPatternsMass (pi : LambertDigits.Digits.Laws.MarkDensity) (R : ℕ) {r : ℕ}
    (v : Fin r → LambertDigits.Digits.Laws.OddResidue R → ℕ) : ℝ :=
  ∏ i : Fin r, ∏ gamma : LambertDigits.Digits.Laws.OddResidue R,
    Real.exp (-(pi R gamma)) * (pi R gamma) ^ (v i gamma) /
      (Nat.factorial (v i gamma) : ℝ)

theorem tau_patterns_mass_flat (pi : LambertDigits.Digits.Laws.MarkDensity)
    (hpi : LambertDigits.Digits.Laws.marksDensities pi) (R : ℕ) (hR : 1 ≤ R) {r : ℕ}
    (v : Fin r → LambertDigits.Digits.Laws.OddResidue R → ℕ) :
    (∏ z : Fin (r * TauArray.G R),
      Real.exp (-(tauPatternsIntensity pi hpi R hR r z : ℝ)) *
        (tauPatternsIntensity pi hpi R hR r z : ℝ) ^ (tauPatternsFlat R v z) /
          (Nat.factorial (tauPatternsFlat R v z) : ℝ)) = tauPatternsMass pi R v := by
  change (∏ z : Fin (r * TauArray.G R),
    Real.exp (-(pi R (TauArray.cellMark R z))) *
      (pi R (TauArray.cellMark R z)) ^
        (v (finProdFinEquiv.symm z).1 (TauArray.cellMark R z)) /
        (Nat.factorial (v (finProdFinEquiv.symm z).1 (TauArray.cellMark R z)) : ℝ)) = _
  exact prod_tau_patterns_coordinates R r (fun i gamma =>
    Real.exp (-(pi R gamma)) * (pi R gamma) ^ (v i gamma) /
      (Nat.factorial (v i gamma) : ℝ))

/-- Joint point probabilities with the original normalization 1/Y. -/
theorem tau_patterns_poisson_point_mass {pi : LambertDigits.Digits.Laws.MarkDensity}
    (hpi : LambertDigits.Digits.Laws.marksDensities pi) {Ys : Set ℝ}
    (h : hitsTauGeneralOn pi Ys) (R : ℕ) (hR : 1 ≤ R)
    {r : ℕ} (rho : Fin r → ℤ) (hrho : Function.Injective rho)
    (v : Fin r → LambertDigits.Digits.Laws.OddResidue R → ℕ) :
    Tendsto (LambertDigits.Digits.Laws.realScaleMean
      (fun m => if tauPatternsEvent R rho v m then 1 else 0))
      (atTop ⊓ 𝓟 Ys) (𝓝 (tauPatternsMass pi R v)) := by
  have hm := vector_point_mass_scales_of_weak (tauPatternsHits R rho)
    (tauPatternsIntensity pi hpi R hR r) inf_le_left
    (tau_patterns_poisson_weak hpi h R hR rho hrho) (tauPatternsFlat R v)
  simpa only [tau_patterns_hits_eq_iff, tau_patterns_mass_flat] using hm

/-- Joint logarithmic pattern frequencies at all real endpoints. -/
theorem tau_patterns_poisson_log_density {pi : LambertDigits.Digits.Laws.MarkDensity}
    (hpi : LambertDigits.Digits.Laws.marksDensities pi) {Ys : Set ℝ}
    (hYs : LambertDigits.Digits.Laws.LogFullScaleSet Ys) (h : hitsTauGeneralOn pi Ys)
    (R : ℕ) (hR : 1 ≤ R) {r : ℕ} (rho : Fin r → ℤ)
    (hrho : Function.Injective rho) (v : Fin r → LambertDigits.Digits.Laws.OddResidue R → ℕ) :
    Tendsto (fun X : ℝ =>
      (∑ m ∈ Icc 1 ⌊X⌋₊, if tauPatternsEvent R rho v m
        then (1 : ℝ) / m else 0) / Real.log X)
      atTop (𝓝 (tauPatternsMass pi R v)) := by
  have hm := vector_log_density_of_weak (tauPatternsHits R rho)
    (tauPatternsIntensity pi hpi R hR r) hYs
    (tau_patterns_poisson_weak hpi h R hR rho hrho) (tauPatternsFlat R v)
  simpa only [tau_patterns_hits_eq_iff, tau_patterns_mass_flat] using hm

/-- The empty pattern has product mass one. -/
@[simp] theorem tau_patterns_mass_empty (pi : LambertDigits.Digits.Laws.MarkDensity) (R : ℕ)
    (v : Fin 0 → LambertDigits.Digits.Laws.OddResidue R → ℕ) : tauPatternsMass pi R v = 1 := by
  simp [tauPatternsMass]

theorem tau_patterns_event_empty (R : ℕ) (rho : Fin 0 → ℤ)
    (v : Fin 0 → LambertDigits.Digits.Laws.OddResidue R → ℕ) (m : ℕ) :
    tauPatternsEvent R rho v m := by
  intro i
  exact Fin.elim0 i

/-- At zero intensity, the coordinate is deterministically zero. -/
theorem tau_poisson_mass_factor_zero (k : ℕ) :
    Real.exp (-(0 : ℝ)) * (0 : ℝ) ^ k / (Nat.factorial k : ℝ) =
      if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst k
    norm_num
  · simp [hk, zero_pow hk]

theorem tau_patterns_mass_zero_coordinate (pi : LambertDigits.Digits.Laws.MarkDensity)
    (R : ℕ) {r : ℕ} (v : Fin r → LambertDigits.Digits.Laws.OddResidue R → ℕ)
    (i : Fin r) (gamma : LambertDigits.Digits.Laws.OddResidue R)
    (hzero : pi R gamma = 0) (hk : v i gamma ≠ 0) :
    tauPatternsMass pi R v = 0 := by
  unfold tauPatternsMass
  apply prod_eq_zero (mem_univ i)
  apply prod_eq_zero (mem_univ gamma)
  simp [hzero, zero_pow hk]

/-- All additional measure, point-mass and logarithmic statements from
the stated hypotheses. The same original set of scales works
simultaneously for every fixed resolution, every finite injective height
family and every concrete hit-count pattern. -/
theorem excess_tau_imp_general_poisson_laws
    (h26 : LambertDigits.Arithmetic.Model.modelLemma26)
    (hV : LambertDigits.Arithmetic.Model.kernelContractEmpty) (hK : LambertDigits.Arithmetic.Model.kernelContractCollision)
    (hB : LambertDigits.Arithmetic.Model.kernelContractBudget) (hP : LambertDigits.Arithmetic.Model.kernelContractProjection)
    (hEx : LambertDigits.Sieve.Shared.hasVanishingTauExcess LambertDigits.Digits.Laws.elementaryMarkDensity) :
    ∃ Ys : Set ℝ, LambertDigits.Digits.Laws.LogFullScaleSet Ys ∧
      ∀ (R : ℕ) (hR : 1 ≤ R) (r : ℕ) (rho : Fin r → ℤ),
        Function.Injective rho →
        Tendsto (scalesVectorDistribution (tauPatternsHits R rho))
          (atTop ⊓ 𝓟 Ys)
          (𝓝 (LambertDigits.Probability.poissonVectorDistribution
            (tauPatternsIntensity LambertDigits.Digits.Laws.elementaryMarkDensity
              LambertDigits.Digits.Laws.elementaryMarkDensity_spec R hR r))) ∧
        ∀ v : Fin r → LambertDigits.Digits.Laws.OddResidue R → ℕ,
          Tendsto (LambertDigits.Digits.Laws.realScaleMean
            (fun m => if tauPatternsEvent R rho v m then 1 else 0))
            (atTop ⊓ 𝓟 Ys) (𝓝 (tauPatternsMass LambertDigits.Digits.Laws.elementaryMarkDensity R v)) ∧
          Tendsto (fun X : ℝ =>
            (∑ m ∈ Icc 1 ⌊X⌋₊, if tauPatternsEvent R rho v m
              then (1 : ℝ) / m else 0) / Real.log X) atTop
            (𝓝 (tauPatternsMass LambertDigits.Digits.Laws.elementaryMarkDensity R v)) := by
  obtain ⟨Ys, hYs, h⟩ :=
    excess_tau_imp_general_hitting_laws h26 hV hK hB hP hEx
  refine ⟨Ys, hYs, ?_⟩
  intro R hR r rho hrho
  refine ⟨tau_patterns_poisson_weak LambertDigits.Digits.Laws.elementaryMarkDensity_spec
    h R hR rho hrho, ?_⟩
  intro v
  exact ⟨tau_patterns_poisson_point_mass LambertDigits.Digits.Laws.elementaryMarkDensity_spec
    h R hR rho hrho v,
    tau_patterns_poisson_log_density LambertDigits.Digits.Laws.elementaryMarkDensity_spec
      hYs h R hR rho hrho v⟩

#print axioms tau_patterns_flat_unfold
#print axioms window_vector_test_tau_patterns
#print axioms poisson_vector_cf_tau_patterns
#print axioms tau_patterns_poisson_weak
#print axioms tau_patterns_poisson_point_mass
#print axioms tau_patterns_poisson_log_density
#print axioms tau_patterns_mass_empty
#print axioms tau_poisson_mass_factor_zero
#print axioms excess_tau_imp_general_poisson_laws

end LambertDigits.Poisson.Hits
