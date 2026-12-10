import LambertDigits.Probability.InitialSubfamily
import LambertDigits.Probability.InitialCellArray
import LambertDigits.Probability.InitialArrayTailVoid
import LambertDigits.Probability.InitialArrayTailDistribution
import LambertDigits.Probability.AntipinningZero
import LambertDigits.Probability.InitialWindowDistribution
import LambertDigits.Probability.LogScalesPaper
import LambertDigits.Probability.InitialArrayWindow
import LambertDigits.Probability.LogarithmicFrequency
import LambertDigits.Probability.ResidueClassesBounds
import LambertDigits.Probability.WindowDistribution
import LambertDigits.Probability.Assumptions
import LambertDigits.Probability.VoidFinite
import LambertDigits.Probability.Collision
import LambertDigits.Probability.EndpointProduct
import LambertDigits.Probability.Budget
import LambertDigits.Probability.ProjectionData
import LambertDigits.Probability.WindowInterface
import LambertDigits.Probability.ArrayPaper
import LambertDigits.Probability.BudgetCountable
import LambertDigits.Probability.ProjectionCountable
import LambertDigits.Probability.CellRestriction
import LambertDigits.Probability.Subfamily
import LambertDigits.Probability.DilationBounds
import LambertDigits.Probability.LogarithmicLimit

/-! F1 and the finite paper form of the correlation proposition are exported
separately. The measurable adapters preserve the finite signatures.
The mean-value theorem states the required regularity assumption explicitly.
-/

noncomputable section
open scoped BigOperators Classical
namespace LambertDigits.Probability
variable {S : Type*} [Fintype S] {J k : ℕ} (F : ReadField S J k)

/-- Lemma / F1, a finite initial mixture.
-/
theorem lemma_3_6 {I c mStar : ℕ} {m : S → Fin k → ℕ}
    (G : Geometry F I c mStar m) {eta : ℝ}
    (heta : 0 < eta) (hsmall : eta ≤ Real.exp (-6)) (hq : F.smallReference eta) :
    F.S2 ≤ F.s2Star I mStar eta := F.antipinning G heta hsmall hq

/-- S-V: empty cells, without an arithmetic or additional probabilistic input. -/
theorem S_V {I c mStar : ℕ} {m : S → Fin k → ℕ}
    (G : Geometry F I c mStar m) (hJ : 0 < J) {eta : ℝ}
    (heta : 0 < eta) (hsmall : eta ≤ Real.exp (-6)) (hq : F.smallReference eta)
    {Bv : ℝ} (hBv : 4 < Bv)
    (halpha : 1 / 2 ≤ F.alphaV I c Bv (F.s2Star I mStar eta)) :
    Real.exp (-(F.kappaV I c Bv (F.s2Star I mStar eta) +
      binaryEntropy (F.alphaV I c Bv (F.s2Star I mStar eta))) /
      F.alphaV I c Bv (F.s2Star I mStar eta)) ≤ F.empty :=
  F.interface_sv G hJ heta hsmall hq hBv halpha

/-- Proposition / F5: the finite paper formulation with S₂ itself.
-/
theorem proposition311_finite {I c mStar : ℕ} {m : S → Fin k → ℕ}
    (G : Geometry F I c mStar m) (hJ : 0 < J) {Bv : ℝ} (hBv : 4 < Bv)
    (halpha : 1 / 2 ≤ F.alphaV I c Bv F.S2) :
    Real.exp (-(F.kappaV I c Bv F.S2 + binaryEntropy (F.alphaV I c Bv F.S2)) /
      F.alphaV I c Bv F.S2) ≤ F.empty :=
  F.proposition311_finite G hJ hBv halpha

/-- Proposition / F2 with every admissible θ.
-/
theorem proposition_3_7_theta {I c mStar : ℕ} {m : S → Fin k → ℕ}
    (G : Geometry F I c mStar m) {A theta : ℝ} (hA : 0 < A)
    (lam : S → Fin J → ℝ) (htheta : 0 < theta) (hcap : theta ≤ 1 / (c : ℝ)) :
    |∑ s, F.π s * ∑ a, expectation (F.P s) (fun x =>
      (F.Lambda s x a - lam s a) * F.mBefore A s x a)| ≤
      F.Kbar / theta + theta * c * A * I :=
  F.thinning_theta G hA lam htheta hcap

/-- Proposition / F3 with a fully established F2 connection.
-/
theorem proposition_3_8 {I c mStar : ℕ} {m : S → Fin k → ℕ}
    (G : Geometry F I c mStar m) (hJ : 0 < J) {A L : ℝ}
    (lam : S → Fin J → ℝ) (hlam0 : ∀ s a, 0 ≤ lam s a)
    (hlamL : ∀ s a, lam s a ≤ L) (hA : L + 1 < A) :
    F.stopError A L lam ≤ F.restA I c A F.S2 lam := by
  have hL := F.target_bound_nonneg hJ lam hlam0 hlamL
  exact F.stopped_cell_inequality G (by linarith) lam hlam0 hlamL hA

/-- F4: the finite collision lower value with S₂ itself. -/
theorem collision_lower_value_finite {I c mStar : ℕ} {m : S → Fin k → ℕ}
    (G : Geometry F I c mStar m) (hJ : 0 < J) {A L : ℝ}
    (lam : S → Fin J → ℝ) (hlam0 : ∀ s a, 0 ≤ lam s a)
    (hlamL : ∀ s a, lam s a ≤ L) (hA : L + 1 < A) :
    2 * F.Flambda lam - F.Qlambda lam - F.S2 - 2 * F.DV I c A ≤ F.P2 :=
  F.collision_lower_value G hJ lam hlam0 hlamL hA

/-- S-K: exactly the required interface with the explicit finite error terms. -/
theorem S_K {I c mStar : ℕ} {m : S → Fin k → ℕ}
    (G : Geometry F I c mStar m) (hJ : 0 < J) {eta : ℝ}
    (heta : 0 < eta) (hsmall : eta ≤ Real.exp (-6)) (hq : F.smallReference eta)
    {A L : ℝ} (lam : S → Fin J → ℝ)
    (hlam0 : ∀ s a, 0 ≤ lam s a) (hlamL : ∀ s a, lam s a ≤ L) (hA : L + 1 < A) :
    2 * F.Flambda lam - F.Qlambda lam - F.s2Star I mStar eta -
      2 * ((c : ℝ) * F.Kbar + 2 * Real.sqrt ((c : ℝ) * A * I * F.Kbar)) ≤ F.P2 :=
  F.interface_sk G hJ heta hsmall hq lam hlam0 hlamL hA

/-- Proposition / F2, optimized with the explicit finite constant.
-/
theorem proposition_3_7 {I c mStar : ℕ} {m : S → Fin k → ℕ}
    (G : Geometry F I c mStar m) {A : ℝ} (hA : 0 < A)
    (lam : S → Fin J → ℝ) :
    |∑ s, F.π s * ∑ a, expectation (F.P s) (fun x =>
      (F.Lambda s x a - lam s a) * F.mBefore A s x a)| ≤ F.DV I c A :=
  F.thinning G hA lam

/-- Lemma / F6, unchanged paper constants and an actual stopped product.
-/
theorem lemma_3_10 {α : Type*} [Fintype α] {P : (Fin k → α) → ℝ}
    (hP : ∀ x, 0 ≤ P x) (hP1 : ∑ x, P x = 1)
    (K : ℝ) (hK : 1 ≤ K) (g a : Fin k → (Fin k → α) → ℂ)
    (hg : ∀ i, predictable (i.val + 1) (g i))
    (ha : ∀ i, predictable i.val (a i))
    (hcond : ∀ i x, P x ≠ 0 → conditionalExpectationC P i.val (g i) x = a i x)
    (hunit : ∀ i x, P x ≠ 0 → ‖1 + g i x‖ = 1) (b : ℂ) :
    ‖expectationC P (fun x => ∏ i, (1 + g i x)) - Complex.exp b‖ ≤
      2 * Real.exp (3 * K + ‖b‖) * expectation P (fun x => min 1 (endpointEpsilon a b x)) +
      (1 + Real.exp (2 * K + ‖b‖)) *
        expectation P (fun x => if endpointGood K a x then 0 else 1) :=
  endpoint_product hP hP1 K hK g a hg ha hcond hunit b

/-- S-B / Lemma, finite alphabets and exactly the required factor two.
-/
theorem S_B {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    {α β γ : ι → Type*}
    [∀ i, Fintype (α i)] [∀ i, Fintype (β i)] [∀ i, Fintype (γ i)]
    (P : Law Ω) (p : ∀ i, Law (α i))
    (Z : Ω → ∀ i, α i) (W : Ω → ∀ i, β i)
    (f : ∀ i, α i → β i → γ i)
    (hZ : imageWeight P.mass Z = fun z => ∏ i, (p i).mass (z i))
    (hinjektiv : ∀ i w, Function.Injective (fun z => f i z w)) :
    kl (imageWeight P.mass (fun ω => fun i => f i (Z ω i) (W ω i)))
      (fun x => ∏ i, budgetReference (fun i => (p i).mass) (budgetRest P.mass W) f i (x i)) ≤
        2 * ∑ i, entropy (budgetRest P.mass W i) :=
  budget_finite P p Z W f hZ hinjektiv

/-- S-P / Lemma, the complete finite probabilistic contract.
The output `Q.projection` is the required reading field. Geometry and windows
transfer through `SourceField.projection_geometry` and
`SourceField.projectionWindowScheme` with no change in their bounds.
-/
theorem S_P {α : Type*} [Fintype α] (Q : SourceField S α J k) :
    (Q.projection.Kbar ≤ ∑ s, Q.pi s * kl (Q.P s) (fun x => ∏ i, Q.q s i (x i))) ∧
    (Q.projection.S2 ≤ ∑ s, Q.pi s * rawS2 (Q.P s) (Q.A s)) ∧
    (∀ s i a, Q.projection.referenceHits s i a =
      ∑ z, if a ∈ Q.A s i z then Q.q s i z else 0) ∧
    (∀ s (h : (Fin J → ℝ) → ℝ),
      expectation (Q.projection.P s) (fun y => h (N y)) =
      expectation (Q.P s) (fun x => h (Q.sourceN s x))) :=
  ⟨Q.projection_kbar_le, Q.projection_s2_mean_le,
    Q.projection_reference_hits, Q.projection_counter_law⟩

/-- S-W: δ is chosen before all field data, including the initial alphabet.
The error is the average of absolute window errors. -/
theorem S_W (r : ℕ) (L bw kappa epsilon : ℝ)
    (hr : 0 < r) (hL : 0 < L) (hbw : 0 < bw) (hkappa : 0 < kappa)
    (hepsilon : 0 < epsilon) :
    ∃ delta : ℝ, 0 < delta ∧
      ∀ (S : Type*) [Fintype S] (J k : ℕ) (F : ReadField S J k)
        (I c mStar : ℕ) (m : S → Fin k → ℕ),
        Geometry F I c mStar m → 0 < J →
        ∀ eta : ℝ, 0 < eta → eta ≤ Real.exp (-6) → F.smallReference eta →
        ∀ (W : WindowScheme F r kappa bw) (lam : S → Fin J → ℝ),
          (∀ s a, 0 ≤ lam s a) → (∀ s a, lam s a ≤ L) →
          F.restA I c (L + 2) (F.s2Star I mStar eta) lam ≤ delta * (J : ℝ) →
          F.s2Star I mStar eta ≤ delta * (J : ℝ) →
          ∀ theta : Fin r → ℝ, F.windowError W lam theta ≤ epsilon :=
  interface_sw r L bw kappa epsilon hr hL hbw hkappa hepsilon

/-- The finite paper form of the window conclusion with S₂ itself. -/
theorem poisson_window_finite (r : ℕ) (L bw kappa epsilon : ℝ)
    (hr : 0 < r) (hL : 0 < L) (hbw : 0 < bw) (hkappa : 0 < kappa)
    (hepsilon : 0 < epsilon) :
    ∃ delta : ℝ, 0 < delta ∧
      ∀ (S : Type*) [Fintype S] (J k : ℕ) (F : ReadField S J k)
        (I c mStar : ℕ) (m : S → Fin k → ℕ),
        Geometry F I c mStar m → 0 < J →
        ∀ (W : WindowScheme F r kappa bw) (lam : S → Fin J → ℝ),
          (∀ s a, 0 ≤ lam s a) → (∀ s a, lam s a ≤ L) →
          F.restA I c (L + 2) F.S2 lam ≤ delta * (J : ℝ) →
          F.S2 ≤ delta * (J : ℝ) →
          ∀ theta : Fin r → ℝ, F.windowError W lam theta ≤ epsilon :=
  window_uniform_finite r L bw kappa epsilon hr hL hbw hkappa hepsilon

/-- Theorem: the actual mean intensity, without an upper pair assumption.
-/
alias theorem391 := array_mean_collision_little_o
/-- Theorem, variable targets fixed in advance.
-/
alias theorem391_variable := array_variable_collision_little_o
/-- Theorem, convergent actual mean intensity.
-/
alias theorem392 := array_void_of_tendsto
/-- Theorem, the capped compensator error.
-/
alias theorem393_compensator := array_compensator_little_o
/-- Theorem, the averaged conditional absolute characteristic-function error.
-/
alias theorem393_window := array_window_little_o
/-- Proposition in the stronger limsup form with little-o hypotheses.
-/
alias proposition311_limit := array_void_liminf_littleO
/-- The first limit step is exported separately and visibly. -/
alias proposition311_fixed_b := array_void_fixed_b

#print axioms theorem391
#print axioms theorem391_variable
#print axioms theorem392
#print axioms theorem393_compensator
#print axioms theorem393_window
#print axioms proposition311_limit
#print axioms proposition311_fixed_b

#print axioms S_W
#print axioms poisson_window_finite

/-- S-B / Lemma, countable alphabets and finite Shannon entropies.
This is an exactly type-identical export of the measure contract, with explicit
identification with finite real KL in `kl_div_mass_of_law`.
-/
alias s_b_countable := budget_countable
/-- S-P / Lemma, countable alphabets without truncation. Both KL notions
are explicitly connected; the conditional square sum is recomputed in the
coarser filtration.
-/
theorem s_p_countable {E : S → Fin k → Type*}
    [∀ s i, MeasurableSpace (E s i)] [∀ s i, Countable (E s i)]
    [∀ s i, MeasurableSingletonClass (E s i)] (Q : MassSourceField S J k E)
    (hK : ∀ s, InformationTheory.klDiv (Q.P s) (MeasureTheory.Measure.pi (Q.q s)) ≠ ⊤) :
    (Q.projection.Kbar ≤ ∑ s, Q.pi s *
      (InformationTheory.klDiv (Q.P s) (MeasureTheory.Measure.pi (Q.q s))).toReal) ∧
    (Q.projection.S2 ≤ ∑ s, Q.pi s * Q.sourceS2At s) ∧
    (∀ s i a, Q.projection.referenceHits s i a =
      (Q.q s i).real {z | a ∈ Q.A s i z}) ∧
    (∀ s (x : ∀ i, E s i) a, N (Q.pathImage s x) a =
      ∑ i, if a ∈ Q.A s i (x i) then 1 else 0) :=
  ⟨Q.projection_kbar_le hK, Q.projection_s2_mean_le,
    Q.projection_reference_hits, Q.projection_n⟩

/-- Proposition also for every cell subfamily fixed in advance by s.
-/
alias proposition37_subfamily := ReadField.subfamily_thinning

/-- Proposition for a cell subfamily fixed in advance under the original
filtration, with the unchanged general target assumptions.
-/
theorem proposition38_subfamily {I c mStar : ℕ} {m : S → Fin k → ℕ}
    (G : Geometry F I c mStar m) (hJ : 0 < J)
    (T : S → targetList J) {A L : ℝ} (lam : S → Fin J → ℝ)
    (hlam0 : ∀ s a, 0 ≤ lam s a) (hlamL : ∀ s a, lam s a ≤ L) (hA : L + 1 < A) :
    F.partialStopError T A L lam ≤ F.partialP2 T - 2 * F.partialFlambda T lam +
      F.partialQlambda T lam + F.partialS2 T + 2 * F.DV I c A := by
  have hL := F.target_bound_nonneg hJ lam hlam0 hlamL
  exact F.subfamily_stopped_cell_inequality G T (by linarith) lam
    (fun s a _ => hlam0 s a) (fun s a _ => hlamL s a) hA

/-- Theorem: an explicit finite collision adapter for cell restriction,
with the unchanged original error and new cell count in the output type.
-/
alias collision_lower_value_cell_restriction := ReadField.cell_restriction_collision_lower_value

#print axioms proposition37_subfamily
#print axioms proposition38_subfamily
#print axioms collision_lower_value_cell_restriction

#print axioms s_p_countable

#print axioms s_b_countable

#print axioms S_B
#print axioms S_P

#print axioms proposition_3_7
#print axioms lemma_3_10

#print axioms proposition_3_7_theta
#print axioms proposition_3_8
#print axioms collision_lower_value_finite
#print axioms S_K

#print axioms lemma_3_6
#print axioms S_V
#print axioms proposition311_finite

/-- Lemma: absolute scale transfer along arbitrary prescribed filters.
-/
alias lemma314_absolute := dilation_absolute_limit
/-- Lemma: one-sided scale transfer with dilations restricted in advance.
-/
alias lemma314_one_sided := dilation_one_sided_limit

#print axioms lemma314_absolute
#print axioms lemma314_one_sided

/-- Complete countable KL data processing, also when the input KL is infinite. -/
alias s_p_countable_kl := projection_kl_div_countable
/-- Corollary: the already completed transfer from the logarithmic scale average.
-/
alias corollary316_transfer := logarithmic_frequency_of_scale_mean

#print axioms s_p_countable_kl
#print axioms corollary316_transfer

alias theorem39_weak_window := array_window_weak

#print axioms theorem39_weak_window

#print axioms lemma314_residue_classes_absolute
#print axioms lemma314_residue_classes_one_sided

#print axioms corollary316
#print axioms corollary316_paper

/-- Lemma: the unchanged common measurable scale set, at all endpoints.
-/
alias lemma_3_15 := lemma3_15_paper
/-- The final mean-value theorem with explicitly stated G-measurability; finding.
-/
alias lemma315_with_means := lemma315_paper_with_means

/-- Additional formulations over arbitrary measurable initial spaces. -/
alias lemma36_measurable := MeasurableReadField.antipinning_mean
alias proposition37_measurable_theta := MeasurableReadField.thinning_mean_theta
alias proposition37_measurable := MeasurableReadField.thinning_mean
alias proposition38_measurable := MeasurableReadField.proposition38_measurable
alias proposition311_measurable := MeasurableReadField.proposition311_measurable
alias s_v_measurable := MeasurableReadField.interface_sv_measurable
alias s_k_measurable := MeasurableReadField.interface_sk_measurable
alias s_w_measurable := interface_sw_measurable

alias proposition311_measurable_fixed_b := initial_array_void_fixed_b
alias proposition311_measurable_limit := initial_array_void_liminf_little_o
alias theorem391_measurable := initial_array_mean_collision
alias theorem391_measurable_variable := initial_array_variable_collision
alias theorem392_measurable := initial_array_void_of_tendsto
alias theorem393_measurable_compensator := initial_array_compensator_zero
alias theorem393_measurable_window := initial_array_window_little_o
alias theorem393_measurable_uniform := initial_array_window_uniform

#print axioms lemma_3_15
#print axioms lemma315_with_means
#print axioms lemma36_measurable
#print axioms proposition37_measurable_theta
#print axioms proposition37_measurable
#print axioms proposition38_measurable
#print axioms proposition311_measurable
#print axioms s_v_measurable
#print axioms s_k_measurable
#print axioms s_w_measurable
#print axioms proposition311_measurable_fixed_b
#print axioms proposition311_measurable_limit
#print axioms theorem391_measurable
#print axioms theorem391_measurable_variable
#print axioms theorem392_measurable
#print axioms theorem393_measurable_compensator
#print axioms theorem393_measurable_window
#print axioms theorem393_measurable_uniform

/-- Actual weak Poisson convergence also for arbitrary measurable initial spaces. -/
alias theorem39_measurable_weak_window := initial_array_window_weak_little_o
/-- The separate zero-reference boundary case uses no logarithmic convention. -/
alias lemma36_zero_reference := ReadField.s2_zero_of_zero_reference

#print axioms theorem39_measurable_weak_window
#print axioms lemma36_zero_reference

/-- Tail formulations: the numerical array assumptions of integrability
and J > 0 are required only eventually. For an everywhere defined sequence
of probability measures, J > 0 remains global while integrability is eventual. -/
alias proposition311_measurable_fixed_b_tail := initial_array_void_fixed_b_tail
alias proposition311_measurable_limit_tail := initial_array_void_liminf_little_o_tail
alias theorem391_measurable_tail := initial_array_mean_collision_tail
alias theorem391_measurable_variable_tail := initial_array_variable_collision_tail
alias theorem392_measurable_tail := initial_array_void_of_tendsto_tail
alias theorem393_measurable_compensator_tail := initial_array_compensator_zero_tail
alias theorem393_measurable_window_tail := initial_array_window_little_o_tail
alias theorem393_measurable_uniform_tail := initial_array_window_uniform_tail
alias theorem39_measurable_weak_window_tail := initial_array_window_weak_little_o_tail

#print axioms proposition311_measurable_fixed_b_tail
#print axioms proposition311_measurable_limit_tail
#print axioms theorem391_measurable_tail
#print axioms theorem391_measurable_variable_tail
#print axioms theorem392_measurable_tail
#print axioms theorem393_measurable_compensator_tail
#print axioms theorem393_measurable_window_tail
#print axioms theorem393_measurable_uniform_tail
#print axioms theorem39_measurable_weak_window_tail

/-- Subfamilies over an arbitrary measurable initial space, in the original filtration. -/
alias proposition37_measurable_subfamily_theta :=
  MeasurableReadField.subfamily_thinning_mean_theta
alias proposition37_measurable_subfamily := MeasurableReadField.subfamily_thinning_mean
alias proposition38_measurable_subfamily :=
  MeasurableReadField.subfamily_stopped_cell_inequality_mean
alias proposition38_measurable_subfamily_explicit :=
  MeasurableReadField.subfamily_stopped_cell_inequality_explicit
alias collision_lower_value_measurable_subfamily :=
  MeasurableReadField.subfamily_collision_lower_value_mean

/-- Actual cell projection over an arbitrary measurable initial space;
the new conditional rates belong to the projected list filtration. -/
alias cell_restriction_measurable_k := MeasurableReadField.cell_restriction_k_mean_le
alias cell_restriction_measurable_s2 := MeasurableReadField.cell_restriction_s2_mean_le
alias cell_restriction_measurable_count := MeasurableReadField.cell_restriction_count_mean
alias proposition311_measurable_cell_family_fixed_b := initial_cell_array_void_fixed_b
alias proposition311_measurable_cell_family_limit := initial_cell_array_void_little_o
alias theorem391_measurable_cell_family := initial_cell_array_mean_collision

#print axioms proposition37_measurable_subfamily_theta
#print axioms proposition37_measurable_subfamily
#print axioms proposition38_measurable_subfamily
#print axioms proposition38_measurable_subfamily_explicit
#print axioms collision_lower_value_measurable_subfamily
#print axioms cell_restriction_measurable_k
#print axioms cell_restriction_measurable_s2
#print axioms cell_restriction_measurable_count
#print axioms proposition311_measurable_cell_family_fixed_b
#print axioms proposition311_measurable_cell_family_limit
#print axioms theorem391_measurable_cell_family

end LambertDigits.Probability
