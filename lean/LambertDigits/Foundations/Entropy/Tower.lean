module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! # The local atom bound (paper Lemma)

`ConditionalBound` is the test-set form of a conditional probability
bound. The conversion from Mathlib conditional expectation is explicitly
established. The σ-algebras of the individual steps need not be nested.
-/

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Finset
open scoped ENNReal BigOperators MeasureTheory Classical

namespace LambertDigits.Foundations.Entropy

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- The conditional event bound, expressed through all measurable test sets. -/
def ConditionalBound (μ : Measure Ω) (G : MeasurableSpace Ω)
    (A : Set Ω) (θ : ℝ≥0∞) : Prop :=
  ∀ E : Set Ω, MeasurableSet[G] E → μ (E ∩ A) ≤ θ * μ E

/-- A bound on the conditional expectation of the indicator gives exactly
the test-set estimate needed for the tower induction. -/
theorem conditionalBound_of_condExp {μ : Measure Ω} [IsFiniteMeasure μ]
    {G : MeasurableSpace Ω} (hG : G ≤ mΩ) {A : Set Ω} (hA : MeasurableSet[mΩ] A)
    {θ : ℝ} (hθ : 0 ≤ θ)
    (hcond : ∀ᵐ ω ∂μ, (μ[A.indicator (fun _ => (1 : ℝ)) | G]) ω ≤ θ) :
    ConditionalBound (mΩ := mΩ) μ G A (ENNReal.ofReal θ) := by
  letI : MeasurableSpace Ω := mΩ
  intro E hE
  have hint : Integrable (A.indicator (fun _ => (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator hA
  have hle := setIntegral_mono_ae
    (integrable_condExp.integrableOn : IntegrableOn
      (μ[A.indicator (fun _ => (1 : ℝ)) | G]) E μ)
    (integrable_const θ).integrableOn hcond
  rw [setIntegral_condExp hG hint hE, integral_indicator hA,
    setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one] at hle
  have heq : μ.real (A ∩ E) ≤ θ * μ.real E := by
    simpa only [Measure.restrict_apply hA, measureReal_def, inter_comm, mul_comm] using hle
  have h := ENNReal.ofReal_le_ofReal heq
  rw [ENNReal.ofReal_mul hθ, ofReal_measureReal, ofReal_measureReal] at h
  simpa only [inter_comm] using h

/-- Conditional bounds can be combined over pairwise disjoint known selection
events. The target index set may be countable. -/
theorem conditionalBound_of_disjoint_selection {ι : Type*} [Countable ι]
    {μ : Measure Ω} {G : MeasurableSpace Ω} (hG : G ≤ mΩ)
    (A : Set Ω) (E J : ι → Set Ω) (θ : ℝ≥0∞)
    (hE : ∀ i, MeasurableSet[G] (E i))
    (hdisj : Pairwise (fun i j => Disjoint (E i) (E j)))
    (hcover : ∀ᵐ ω ∂μ, ω ∈ A → ω ∈ ⋃ i, E i ∩ J i)
    (hJ : ∀ i, ConditionalBound (mΩ := mΩ) μ G (J i) θ) : ConditionalBound (mΩ := mΩ) μ G A θ := by
  letI : MeasurableSpace Ω := mΩ
  intro F hF
  have hsub : ∀ᵐ ω ∂μ, ω ∈ F ∩ A → ω ∈ ⋃ i, (F ∩ E i) ∩ J i := by
    filter_upwards [hcover] with ω hω hmem
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hω hmem.2)
    exact mem_iUnion.mpr ⟨i, ⟨⟨hmem.1, hi.1⟩, hi.2⟩⟩
  have hpair : Pairwise (fun i j => Disjoint (F ∩ E i) (F ∩ E j)) := by
    intro i j hij
    exact (hdisj hij).mono inter_subset_right inter_subset_right
  calc
    μ (F ∩ A) ≤ μ (⋃ i, (F ∩ E i) ∩ J i) := measure_mono_ae hsub
    _ ≤ ∑' i, μ ((F ∩ E i) ∩ J i) := measure_iUnion_le _
    _ ≤ ∑' i, θ * μ (F ∩ E i) := ENNReal.tsum_le_tsum (fun i => hJ i _ (hF.inter (hE i)))
    _ = θ * ∑' i, μ (F ∩ E i) := ENNReal.tsum_mul_left
    _ = θ * μ (⋃ i, F ∩ E i) := by
      rw [measure_iUnion hpair (fun i => hG _ (hF.inter (hE i)))]
    _ ≤ θ * μ F := mul_le_mul_right (measure_mono (iUnion_subset fun _ => inter_subset_left)) θ

/-- An enlarged target-interval hit by the current pivot. -/
def pivotEvent {ι : Type*} (a b : ι → ℝ) (K Y : Ω → ℝ) (τ : ℝ) : Set Ω :=
  ⋃ i, {ω | a i - K ω - τ ≤ Y ω ∧ Y ω ≤ b i - K ω}

/-- Measurability depends only on K and Y, not on the chosen filtration. -/
theorem measurableSet_pivotEvent {ι : Type*} [Countable ι]
    {G : MeasurableSpace Ω} (a b : ι → ℝ) {K Y : Ω → ℝ} (τ : ℝ)
    (hK : Measurable[G] K) (hY : Measurable[G] Y) :
    MeasurableSet[G] (pivotEvent a b K Y τ) := by
  apply MeasurableSet.iUnion
  intro i
  exact (measurableSet_le ((measurable_const.sub hK).sub measurable_const) hY).inter
    (measurableSet_le hY (measurable_const.sub hK))

/-- The conditional range interval can intersect at most one enlarged target
interval. This is the entire geometric separation used in the tower proof. -/
theorem tower_interval_unique {ι : Type*} (a b : ι → ℝ) {g τ lo hi K : ℝ}
    (hg : 0 < g) (hτ : τ ≤ g / 4) (hwidth : hi ≤ lo + g / 2)
    (hsep : ∀ i j, i ≠ j → b i + g ≤ a j ∨ b j + g ≤ a i)
    {i j : ι} (hi0 : lo ≤ b i - K) (hi1 : a i - K - τ ≤ hi)
    (hj0 : lo ≤ b j - K) (hj1 : a j - K - τ ≤ hi) : i = j := by
  by_contra hij
  rcases hsep i j hij with hij | hji <;> linarith

/-- One tower step: T1 and T2 imply the conditional bound for hitting
any of the countably many periodic target intervals. -/
theorem tower_pivot_conditional_bound {ι : Type*} [Countable ι]
    {μ : Measure Ω} {G : MeasurableSpace Ω} (hG : G ≤ mΩ)
    (a b : ι → ℝ) {g ιlen τ : ℝ} (hg : 0 < g) (hτ0 : 0 ≤ τ) (hτ : τ ≤ g / 4)
    (hab : ∀ i, a i ≤ b i) (hlen : ∀ i, b i - a i ≤ ιlen)
    (hsep : ∀ i j, i ≠ j → b i + g ≤ a j ∨ b j + g ≤ a i)
    (K Y lo hi : Ω → ℝ) (hK : Measurable[G] K)
    (hlo : Measurable[G] lo) (hhi : Measurable[G] hi)
    (hrange : ∀ᵐ ω ∂μ, lo ω ≤ Y ω ∧ Y ω ≤ hi ω)
    (hwidth : ∀ᵐ ω ∂μ, lo ω ≤ hi ω ∧ hi ω ≤ lo ω + g / 2)
    (θ : ℝ≥0∞)
    (hT2 : ∀ L R : Ω → ℝ, Measurable[G] L → Measurable[G] R →
      (∀ ω, L ω ≤ R ω ∧ R ω ≤ L ω + ιlen + τ) →
      ConditionalBound (mΩ := mΩ) μ G {ω | L ω ≤ Y ω ∧ Y ω ≤ R ω} θ) :
    ConditionalBound (mΩ := mΩ) μ G (pivotEvent a b K Y τ) θ := by
  letI : MeasurableSpace Ω := mΩ
  let E : ι → Set Ω := fun i => {ω | lo ω ≤ hi ω ∧ hi ω ≤ lo ω + g / 2 ∧
    lo ω ≤ b i - K ω ∧ a i - K ω - τ ≤ hi ω}
  let J : ι → Set Ω := fun i => {ω | a i - K ω - τ ≤ Y ω ∧ Y ω ≤ b i - K ω}
  have hE (i : ι) : MeasurableSet[G] (E i) :=
    (measurableSet_le hlo hhi).inter
      ((measurableSet_le hhi (hlo.add measurable_const)).inter
        ((measurableSet_le hlo (measurable_const.sub hK)).inter
          (measurableSet_le ((measurable_const.sub hK).sub measurable_const) hhi)))
  have hdisj : Pairwise (fun i j => Disjoint (E i) (E j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro ω hiE hjE
    exact hij (tower_interval_unique a b hg hτ hiE.2.1 hsep
      hiE.2.2.1 hiE.2.2.2 hjE.2.2.1 hjE.2.2.2)
  have hcover : ∀ᵐ ω ∂μ, ω ∈ pivotEvent a b K Y τ → ω ∈ ⋃ i, E i ∩ J i := by
    filter_upwards [hrange, hwidth] with ω hr hw hA
    obtain ⟨i, hiI⟩ := mem_iUnion.mp hA
    exact mem_iUnion.mpr ⟨i, ⟨⟨hw.1, hw.2, hr.1.trans hiI.2, hiI.1.trans hr.2⟩, hiI⟩⟩
  apply conditionalBound_of_disjoint_selection hG _ E J θ hE hdisj hcover
  intro i
  exact hT2 (fun ω => a i - K ω - τ) (fun ω => b i - K ω)
    ((measurable_const.sub hK).sub measurable_const) (measurable_const.sub hK)
    (fun ω => ⟨by linarith [hab i], by linarith [hlen i]⟩)

/-- Finite prefix intersection; the definition explicitly displays
the tower induction without nested σ-algebras. -/
def eventPrefix (A : ℕ → Set Ω) : ℕ → Set Ω
  | 0 => Set.univ
  | n + 1 => eventPrefix A n ∩ A n

theorem measurableSet_eventPrefix {G : MeasurableSpace Ω} (A : ℕ → Set Ω)
    (n : ℕ) (hA : ∀ i < n, MeasurableSet[G] (A i)) :
    MeasurableSet[G] (eventPrefix A n) := by
  induction n with
  | zero => exact MeasurableSet.univ
  | succ n ih =>
    exact (ih (fun i hi => hA i (Nat.lt_trans hi (Nat.lt_succ_self n)))).inter
      (hA n (Nat.lt_succ_self n))

/-- Product estimate from conditional event bounds. Only earlier events
must be measurable in the σ-algebra of the current step. -/
theorem measure_tower {μ : Measure Ω} [IsProbabilityMeasure μ]
    (P : ℕ) (A : ℕ → Set Ω) (G : ℕ → MeasurableSpace Ω) (θ : ℕ → ℝ≥0∞)
    (hprev : ∀ m < P, ∀ i < m, MeasurableSet[G m] (A i))
    (hcond : ∀ m < P, ConditionalBound (mΩ := mΩ) μ (G m) (A m) (θ m)) :
    μ (eventPrefix A P) ≤ ∏ m ∈ Finset.range P, θ m := by
  have hstep : ∀ n ≤ P, μ (eventPrefix A n) ≤ ∏ m ∈ Finset.range n, θ m := by
    intro n
    induction n with
    | zero => intro _; simp [eventPrefix]
    | succ n ih =>
      intro hn
      have hnP : n < P := Nat.lt_of_succ_le hn
      have hm := measurableSet_eventPrefix A n (hprev n hnP)
      calc
        _ ≤ θ n * μ (eventPrefix A n) := hcond n hnP _ hm
        _ ≤ θ n * ∏ m ∈ Finset.range n, θ m :=
          mul_le_mul_right (ih (Nat.le_trans (Nat.le_succ n) hn)) _
        _ = _ := by rw [Finset.prod_range_succ, mul_comm]
  exact hstep P le_rfl

/-- An event satisfying every pivot test almost surely inherits the tower product. -/
theorem measure_tower_of_subset {μ : Measure Ω} [IsProbabilityMeasure μ]
    (P : ℕ) (A : ℕ → Set Ω) (G : ℕ → MeasurableSpace Ω) (θ : ℕ → ℝ≥0∞)
    (hprev : ∀ m < P, ∀ i < m, MeasurableSet[G m] (A i))
    (hcond : ∀ m < P, ConditionalBound (mΩ := mΩ) μ (G m) (A m) (θ m))
    (F : Set Ω) (hsub : ∀ m < P, ∀ᵐ ω ∂μ, ω ∈ F → ω ∈ A m) :
    μ F ≤ ∏ m ∈ Finset.range P, θ m := by
  have hf : ∀ n ≤ P, ∀ᵐ ω ∂μ, ω ∈ F → ω ∈ eventPrefix A n := by
    intro n
    induction n with
    | zero => intro _; exact Filter.Eventually.of_forall (fun _ _ => mem_univ _)
    | succ n ih =>
      intro hn
      filter_upwards [ih (Nat.le_trans (Nat.le_succ n) hn), hsub n (Nat.lt_of_succ_le hn)]
        with ω hprev hlast hF
      exact ⟨hprev hF, hlast hF⟩
  exact (measure_mono_ae (hf P le_rfl)).trans (measure_tower P A G θ hprev hcond)

/-- Complete geometric and measurability data for Lemma.
Indexing starts at zero; `m < P` corresponds to the (m+1)-st pivot.
-/
structure TowerGeometry (μ : Measure Ω) (ι : Type*) where
  P : ℕ
  a : ι → ℝ
  b : ι → ℝ
  gap : ℝ
  width : ℝ
  gap_pos : 0 < gap
  interval_nonempty : ∀ i, a i ≤ b i
  interval_width : ∀ i, b i - a i ≤ width
  interval_separated : ∀ i j, i ≠ j → b i + gap ≤ a j ∨ b j + gap ≤ a i
  U : Ω → ℝ
  G : ℕ → MeasurableSpace Ω
  K : ℕ → Ω → ℝ
  Y : ℕ → Ω → ℝ
  T : ℕ → Ω → ℝ
  lower : ℕ → Ω → ℝ
  upper : ℕ → Ω → ℝ
  tau : ℕ → ℝ
  theta : ℕ → ℝ
  sigma_le : ∀ m < P, G m ≤ mΩ
  tau_nonneg : ∀ m < P, 0 ≤ tau m
  tau_le : ∀ m < P, tau m ≤ gap / 4
  theta_nonneg : ∀ m < P, 0 ≤ theta m
  K_measurable : ∀ m < P, Measurable[G m] (K m)
  lower_measurable : ∀ m < P, Measurable[G m] (lower m)
  upper_measurable : ∀ m < P, Measurable[G m] (upper m)
  decomposition : ∀ m < P, ∀ᵐ ω ∂μ,
    U ω = K m ω + Y m ω + T m ω ∧ 0 ≤ T m ω ∧ T m ω ≤ tau m
  Y_range : ∀ m < P, ∀ᵐ ω ∂μ, lower m ω ≤ Y m ω ∧ Y m ω ≤ upper m ω
  Y_width : ∀ m < P, ∀ᵐ ω ∂μ,
    lower m ω ≤ upper m ω ∧ upper m ω ≤ lower m ω + gap / 2
  past_measurable : ∀ m < P, ∀ i < m, Measurable[G m] (K i) ∧ Measurable[G m] (Y i)

/-- The complete tower hypotheses, with T2 in test-set form. -/
structure TowerData (μ : Measure Ω) (ι : Type*) extends TowerGeometry μ ι where
  interval_bound : ∀ m < P, ∀ L R : Ω → ℝ,
    Measurable[G m] L → Measurable[G m] R →
    (∀ ω, L ω ≤ R ω ∧ R ω ≤ L ω + width + tau m) →
    ConditionalBound (mΩ := mΩ) μ (G m) {ω | L ω ≤ Y m ω ∧ Y m ω ≤ R ω}
      (ENNReal.ofReal (theta m))

/-- Lemma in test-set form, with countably many intervals, actual
almost-sure T1 conditions, and σ-algebras that need not be nested.
-/
theorem lem_tower {ι : Type*} [Countable ι] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (D : TowerData μ ι) :
    μ (D.U ⁻¹' ⋃ i, Set.Icc (D.a i) (D.b i)) ≤
      ENNReal.ofReal (∏ m ∈ Finset.range D.P, D.theta m) := by
  let A : ℕ → Set Ω := fun m => pivotEvent D.a D.b (D.K m) (D.Y m) (D.tau m)
  have hprev : ∀ m < D.P, ∀ i < m, MeasurableSet[D.G m] (A i) := by
    intro m hm i hi
    obtain ⟨hK, hY⟩ := D.past_measurable m hm i hi
    exact measurableSet_pivotEvent D.a D.b (D.tau i) hK hY
  have hcond : ∀ m < D.P,
      ConditionalBound (mΩ := mΩ) μ (D.G m) (A m) (ENNReal.ofReal (D.theta m)) := by
    intro m hm
    exact tower_pivot_conditional_bound (D.sigma_le m hm) D.a D.b D.gap_pos
      (D.tau_nonneg m hm) (D.tau_le m hm) D.interval_nonempty D.interval_width
      D.interval_separated (D.K m) (D.Y m) (D.lower m) (D.upper m)
      (D.K_measurable m hm) (D.lower_measurable m hm) (D.upper_measurable m hm)
      (D.Y_range m hm) (D.Y_width m hm) _ (D.interval_bound m hm)
  have hsub : ∀ m < D.P, ∀ᵐ ω ∂μ,
      ω ∈ D.U ⁻¹' ⋃ i, Set.Icc (D.a i) (D.b i) → ω ∈ A m := by
    intro m hm
    filter_upwards [D.decomposition m hm] with ω hω hF
    obtain ⟨i, hi⟩ := mem_iUnion.mp hF
    refine mem_iUnion.mpr ⟨i, ?_⟩
    change D.a i - D.K m ω - D.tau m ≤ D.Y m ω ∧ D.Y m ω ≤ D.b i - D.K m ω
    constructor <;> linarith [hi.1, hi.2, hω.1, hω.2.1, hω.2.2]
  have hh := measure_tower_of_subset D.P A D.G (fun m => ENNReal.ofReal (D.theta m))
    hprev hcond (D.U ⁻¹' ⋃ i, Set.Icc (D.a i) (D.b i)) hsub
  rwa [← ENNReal.ofReal_prod_of_nonneg
    (fun m hm => D.theta_nonneg m (Finset.mem_range.mp hm))] at hh

/-- The same statement as a real probability, with the product unchanged. -/
theorem lem_tower_real {ι : Type*} [Countable ι] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (D : TowerData μ ι) :
    μ.real (D.U ⁻¹' ⋃ i, Set.Icc (D.a i) (D.b i)) ≤
      ∏ m ∈ Finset.range D.P, D.theta m := by
  have h := ENNReal.toReal_mono (by finiteness) (lem_tower D)
  have hp : 0 ≤ ∏ m ∈ Finset.range D.P, D.theta m :=
    Finset.prod_nonneg (fun m hm => D.theta_nonneg m (Finset.mem_range.mp hm))
  simpa only [measureReal_def, ENNReal.toReal_ofReal hp] using h

/-- The literal conditional-probability form of T2: Mathlib conditional
expectation of the interval indicator. -/
structure TowerCondExpData (μ : Measure Ω) (ι : Type*) extends TowerGeometry μ ι where
  Y_measurable : ∀ m < P, Measurable (Y m)
  interval_condExp : ∀ m < P, ∀ L R : Ω → ℝ,
    Measurable[G m] L → Measurable[G m] R →
    (∀ᵐ ω ∂μ, L ω ≤ R ω ∧ R ω ≤ L ω + width + tau m) →
    ∀ᵐ ω ∂μ, (μ[({ω | L ω ≤ Y m ω ∧ Y m ω ≤ R ω}).indicator
      (fun _ => (1 : ℝ)) | G m]) ω ≤ theta m

/-- The passage from actual conditional expectation to test sets is derived,
not an additional tower input. -/
def TowerCondExpData.toTowerData {ι : Type*} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (D : TowerCondExpData μ ι) : TowerData μ ι where
  toTowerGeometry := D.toTowerGeometry
  interval_bound := by
    intro m hm L R hL hR hLR
    have hLa : Measurable L := hL.mono (D.sigma_le m hm) le_rfl
    have hRa : Measurable R := hR.mono (D.sigma_le m hm) le_rfl
    have hA : MeasurableSet {ω | L ω ≤ D.Y m ω ∧ D.Y m ω ≤ R ω} :=
      (measurableSet_le hLa (D.Y_measurable m hm)).inter
        (measurableSet_le (D.Y_measurable m hm) hRa)
    exact conditionalBound_of_condExp (D.sigma_le m hm) hA (D.theta_nonneg m hm)
      (D.interval_condExp m hm L R hL hR (Filter.Eventually.of_forall hLR))

/-- Lemma with actual conditional probability from Mathlib.
-/
theorem lem_tower_condexp {ι : Type*} [Countable ι] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (D : TowerCondExpData μ ι) :
    μ.real (D.U ⁻¹' ⋃ i, Set.Icc (D.a i) (D.b i)) ≤
      ∏ m ∈ Finset.range D.P, D.theta m := lem_tower_real D.toTowerData

/-- The final Borel-subset statement of the paper. Set inclusion alone
suffices; no additional measurability is required here. -/
theorem lem_tower_subset {ι : Type*} [Countable ι] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (D : TowerCondExpData μ ι) (S : Set ℝ) (hS : S ⊆ ⋃ i, Set.Icc (D.a i) (D.b i)) :
    μ.real (D.U ⁻¹' S) ≤ ∏ m ∈ Finset.range D.P, D.theta m :=
  (measureReal_mono (Set.preimage_mono hS)).trans (lem_tower_condexp D)

end LambertDigits.Foundations.Entropy

set_option pp.proofs false in
#print LambertDigits.Foundations.Entropy.lem_tower_condexp
#print axioms LambertDigits.Foundations.Entropy.lem_tower_condexp
set_option pp.proofs false in
#print LambertDigits.Foundations.Entropy.lem_tower_subset
#print axioms LambertDigits.Foundations.Entropy.lem_tower_subset

set_option pp.proofs false in
#print LambertDigits.Foundations.Entropy.TowerGeometry

set_option pp.proofs false in
#print LambertDigits.Foundations.Entropy.TowerCondExpData
