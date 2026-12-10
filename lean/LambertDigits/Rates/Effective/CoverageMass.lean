import LambertDigits.Rates.Effective.CoverageRate
import LambertDigits.Rates.Effective.Intensity

/-! # Actual coverage above one explicit mass threshold

`thm:rate`, condition Q3, Q5. The original finite
coefficient identity and the coupled mask are discharged at every scale
above the displayed mass threshold; no eventual witness is used.
-/
noncomputable section
open Finset Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Resonant
open LambertDigits.Resonance.Geometry.Converse LambertDigits.Normality.Divergence LambertDigits.Normality.Divergence.Exponential
open LambertDigits.Rates LambertDigits.Rates.Arithmetic
open scoped Classical Topology
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.Rates.Effective
variable {a : ℕ}

/-- The actual coefficient identity at one finite scale. This predicate
is proved below for the original encoded arithmetic source. -/
def coefficientIdentityAt {d : MStarDataDiv a} (C : ModelData d) (Y : ℕ) : Prop :=
  ∀ s ∈ range (C.Q Y), ∀ n ∈ apClass (C.scale Y) (C.Q Y) s,
    ∀ r : C.Dilation Y, ∀ j : ↥(Ioc 0 (C.J Y)),
      (d.coeff (ceilIndex (r : ℕ) n + (j : ℕ)) : ℝ) =
        (a : ℝ) ^ C.counts Y n (C.site Y s r j) *
          C.coefficient Y s (C.remainder Y s n) r j

/-- Finite decoding gives the coefficient identity without choosing a scale. -/
theorem withPaperRemainder_coefficient_identity_at {d : MStarDataDiv a}
    (C : ModelData d)
    (pivot : ∀ Y s, C.PaperProtocolValue Y s → C.Source Y → C.PivotRecord Y)
    (Y : ℕ) (hS : ∀ p ∈ d.S₀, p ≤ C.D Y) (hw : C.D Y ≤ C.w Y)
    (hQ : 0 < C.Q Y) (hdiv : ∀ r : C.Dilation Y, (r : ℕ) ∣ C.Q Y) :
    coefficientIdentityAt (C.withPaperRemainder pivot) Y := by
  intro s hs n hn r j
  change (d.coeff (ceilIndex (r : ℕ) n + (j : ℕ)) : ℝ) =
    (a : ℝ) ^ C.counts Y n (C.site Y s r j) *
      ((C.paperDecodeSite Y s ((C.paperProtocol Y s).encode n)
        (C.site Y s r j)).expand (C.Q Y) s
          (C.site Y s r j : ℕ)).value d (r : ℕ)
  rw [C.paperDecodeSite_encode Y s n hn r j]
  exact C.coeff_eq_count_mul_paperEcap Y s n r j hS hw (hdiv r) hQ hn

/-- `thm:rate`: the original encoded neutral source has its exact
coefficient identity at every larger active mass.
-/
theorem neutralData_coefficient_identity_of_mass (d : MStarDataDiv a)
    (B : ℕ) (theta : ℕ → ℝ) (Y : ℕ)
    (hmass : arithmeticMassThreshold d B ≤ lambda d Y) :
    coefficientIdentityAt (neutralData d B theta) Y := by
  unfold neutralData
  apply withPaperRemainder_coefficient_identity_at
  · exact exceptional_primes_le_dilation d B Y hmass
  · exact dilation_le_small_cutoff d B Y hmass
  · exact Q_pos d Y
  · intro r
    have hr := mem_Ioc.mp r.2
    exact dvd_dilationCRTModulus (by omega) hr.2

/-- Changing only the selection preserves the same finite coefficient identity. -/
theorem optimizedData_coefficient_identity_of_mass (d : MStarDataDiv a)
    (B : ℕ) (K κ : ℝ) (Y : ℕ)
    (hmass : arithmeticMassThreshold d B ≤ lambda d Y) :
    coefficientIdentityAt (optimizedData d B K κ) Y :=
  neutralData_coefficient_identity_of_mass d B _ Y hmass

/-- The actual coupled member mask has literal numerical constant `30`
at every larger mass, with all arithmetic tests discharged. -/
theorem neutralData_member_loss_of_mass (d : MStarDataDiv a)
    {B : ℕ} (hB : 2 ≤ B) (theta : ℕ → ℝ) {K : ℝ} (hK : 0 < K)
    (Y : ℕ) (hmass : arithmeticMassThreshold d B ≤ lambda d Y)
    (s : ℕ) (hs : s ∈ range (Q d Y)) (r : (neutralData d B theta).Dilation Y)
    (j : ↥(Ioc 0 (J d B Y)))
    (hR : RoughAt (D d Y) (ceilIndex (r : ℕ) s + (j : ℕ))) :
    weightedEventMass ((neutralData d B theta).coupling Y s)
      {z | ¬(neutralData d B theta).PaperMember Y s
        ((neutralData d B theta).remainder Y s z.1) (vbar d Y) (L0 d K Y) r j} ≤
      memberOutBound d 30 K Y := by
  have hn := nu_ge_198 d B Y hmass
  have hL : 0 < L0 d K Y := by
    apply Nat.ceil_pos.mpr
    exact mul_pos (mul_pos hK (rpow_pos_of_pos (activeNu_pos d (Y : ℝ)) _))
      (log_pos (by linarith))
  exact actual_member_loss_at (neutralData d B theta) (neutralData_parameters d B theta) Y K
    (mass_ge_4096 d B Y hmass) hn (variance_cut_size d B Y hmass)
    (offsets_le_sample d hB Y hmass) (variance_boundary_le_one d B Y hmass)
    (repeated_boundary_le_one d B Y hmass) (two_modulus_le_sample d B Y hmass)
    (exceptional_primes_le_dilation d B Y hmass) (dilation_le_small_cutoff d B Y hmass)
    hL (neutralData_coefficient_identity_of_mass d B theta Y hmass) s hs r j hR

/-- A single explicit mass threshold for the actual coverage construction.
The term `36 * angle^2` supplies every cell-window lower-length test. -/
def coverageMassThreshold (d : MStarDataDiv a) (B : ℕ) (K κ : ℝ) : ℝ :=
  max (arithmeticMassThreshold d B)
    (max (exp (coverageNuThreshold a K κ
      (paperAtomConstant (logRatio a B) κ (paperReserveConstant (logRatio a B)))))
        (36 * (logRatio a B)^2))

/-- Passing the common coverage mass implies the literal logarithmic
threshold used in all gain and numerical coverage estimates. -/
theorem coverage_nu_of_mass (d : MStarDataDiv a) (B : ℕ) (K κ : ℝ) (Y : ℕ)
    (hmass : coverageMassThreshold d B K κ ≤ lambda d Y) :
    coverageNuThreshold a K κ
      (paperAtomConstant (logRatio a B) κ (paperReserveConstant (logRatio a B))) ≤ nu d Y := by
  have hE := (le_max_left _ _).trans ((le_max_right _ _).trans hmass)
  have hh := log_le_log (exp_pos _) hE
  simpa only [log_exp, nu, activeNu] using hh

/-- The actual cell windows meet their finite length requirement at every
mass above the common coverage threshold. -/
theorem coverage_window_height_of_mass (d : MStarDataDiv a) {B : ℕ}
    (hB : 2 ≤ B) (K κ : ℝ) (Y : ℕ)
    (hmass : coverageMassThreshold d B K κ ≤ lambda d Y) :
    2 * logRatio a B ≤ (cellH d Y : ℝ) := by
  have ha := logRatio_pos d.two_le_a hB
  have harith : arithmeticMassThreshold d B ≤ lambda d Y := (le_max_left _ _).trans hmass
  have hnum : 36 * (logRatio a B)^2 ≤ lambda d Y :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hmass)
  have hroot : 6 * logRatio a B ≤ sqrt (lambda d Y) := by
    apply (le_sqrt (by positivity) (d.activeScale_pos (Y : ℝ)).le).mpr
    nlinarith
  have hH := (cell_height_bounds d B Y harith).1
  linarith

/-- `thm:rate`, Q5: explicit actual coverage for every scale whose
active mass exceeds one literal threshold. No extra scale tests remain.
-/
theorem optimizedData_coverage_rate_of_mass (d : MStarDataDiv a) {B : ℕ}
    (hB : 2 ≤ B) {K κ : ℝ} (hK : 0 < K) (hκ : 0 < κ)
    (hlarge : 6 ≤ (centralPoissonConstant / (4 * logRatio a B)) * K)
    (Y : ℕ) (hmass : coverageMassThreshold d B K κ ≤ lambda d Y) :
    (optimizedData d B K κ).coverageDeficit B Y ≤
      explicitCoverageConstant a B K κ * budgetWeight (nu d Y) := by
  have harith : arithmeticMassThreshold d B ≤ lambda d Y := (le_max_left _ _).trans hmass
  obtain ⟨_, hμhi, hμ, hv⟩ := intensity_center_bounds d B Y harith
  obtain ⟨hHlo, hHhi, _⟩ := cell_height_bounds d B Y harith
  exact optimizedData_coverage_rate_at d hB hK hκ hlarge Y
    (coverage_nu_of_mass d B K κ Y hmass) hμ hμhi hHlo hHhi
    (coverage_window_height_of_mass d hB K κ Y hmass)
    (two_modulus_le_sample d B Y harith) hv
    (fun s hs r j hR => neutralData_member_loss_of_mass d hB _ hK Y harith s hs r j hR)

/-- The same explicit coverage threshold puts the actual atom parameter
strictly between zero and one. -/
theorem optimizedData_theta_range_of_mass (d : MStarDataDiv a) {B : ℕ}
    (hB : 2 ≤ B) {K κ : ℝ} (hK : 0 < K) (hκ : 0 < κ)
    (Y : ℕ) (hmass : coverageMassThreshold d B K κ ≤ lambda d Y) :
    0 < (optimizedData d B K κ).theta Y ∧ (optimizedData d B K κ).theta Y < 1 := by
  have harith : arithmeticMassThreshold d B ≤ lambda d Y := (le_max_left _ _).trans hmass
  obtain ⟨hHlo, hHhi, _⟩ := cell_height_bounds d B Y harith
  have ha := logRatio_pos d.two_le_a hB
  have hC := paperAtomConstant_pos (κ := κ) ha (paperReserveConstant_pos ha)
  exact (coverage_gain_of_nu d hK.le hκ hC Y
    (coverage_nu_of_mass d B K κ Y hmass) hHlo hHhi).2.2.2

#print axioms withPaperRemainder_coefficient_identity_at
#print axioms neutralData_coefficient_identity_of_mass
#print axioms optimizedData_coefficient_identity_of_mass
#print axioms neutralData_member_loss_of_mass
#print axioms coverage_nu_of_mass
#print axioms coverage_window_height_of_mass
#print axioms optimizedData_coverage_rate_of_mass
#print axioms optimizedData_theta_range_of_mass
end LambertDigits.Rates.Effective
