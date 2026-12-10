import LambertDigits.Additive.PhaseCells
import LambertDigits.Additive.PhaseDensity
import LambertDigits.Binary.FiniteSources

/-! # Exact periodic source-phase means on the original class space

The source phase is evaluated at the genuine ceiling source. All moduli are
free parameters. These are finite means before the later loss and tail bounds.
-/

noncomputable section
open Finset
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
Central incidences with the fixed periodic source phase, including their
genuine initial ceiling height. -/
def centralPhaseIncidences (w : ℕ → ℕ) (g P k : ℕ)
    (ds : Finset ℕ) (x₀ ell a : ℕ) (b : Fin g) : Finset (ℕ × ℕ) :=
  (LambertDigits.Arithmetic.Model.cells ds x₀ (ell - x₀)).filter fun dj =>
    periodicShiftResidue w g P k (LambertDigits.Arithmetic.Model.coverIndex dj.1 a + dj.2) = b.val

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The actual central incidences reading one specified common offset. -/
def centralPhaseFiber (w : ℕ → ℕ) (g P k : ℕ)
    (ds : Finset ℕ) (x₀ ell a t : ℕ) (b : Fin g) : Finset (ℕ × ℕ) :=
  (centralPhaseIncidences w g P k ds x₀ ell a b).filter fun dj =>
    LambertDigits.Arithmetic.Model.sourceShift dj.1 a dj.2 = t

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The original class average, normalized by the exact phase cell count. -/
def periodicCentralIntensity (w : ℕ → ℕ) (g P k Q : ℕ)
    (ds : Finset ℕ) (x₀ ell : ℕ) (b : Fin g) : ℝ :=
  LambertDigits.Arithmetic.Model.residueAverage Q
    (fun a => ((centralPhaseIncidences w g P k ds x₀ ell a b).card : ℝ)) /
      (ds.card * ((ell - x₀) / g) : ℕ)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
Central incidence membership records the unshortened source interval. -/
theorem memCentralPhaseIncidences (w : ℕ → ℕ) (g P k : ℕ)
    (ds : Finset ℕ) (x₀ ell a : ℕ) (b : Fin g) (d j : ℕ) :
    (d, j) ∈ centralPhaseIncidences w g P k ds x₀ ell a b ↔
      d ∈ ds ∧ x₀ < j ∧ j ≤ ell - x₀ ∧
        periodicShiftResidue w g P k (LambertDigits.Arithmetic.Model.coverIndex d a + j) = b.val := by
  simp only [centralPhaseIncidences, LambertDigits.Arithmetic.Model.cells, mem_filter, mem_product, mem_Ioc]
  tauto

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The periodic phase of an actual source is determined in its original class,
provided its fixed period divides the source quotient modulus. -/
theorem periodicSourcePhaseRestoration (w : ℕ → ℕ) (g P k j : ℕ)
    {Q d n a : ℕ} (hd : 0 < d) (hdQ : d ∣ Q)
    (hperiod : LambertDigits.Binary.typeModulus g P k ∣ Q / d) (hna : Nat.ModEq Q n a) :
    periodicShiftResidue w g P k (LambertDigits.Arithmetic.Model.coverIndex d n + j) =
      periodicShiftResidue w g P k (LambertDigits.Arithmetic.Model.coverIndex d a + j) :=
  LambertDigits.Binary.FiniteEncoding.periodicLabel_source_restoration hd hdQ hperiod hna
    (periodicShiftResidue w g P k) (periodicShiftResiduePeriodic w g P k) j

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
Every fixed source position has exactly the periodic phase density after
averaging over the original initial classes. -/
theorem periodicSourcePhaseMean (w : ℕ → ℕ) (P k j : ℕ)
    {g Q d : ℕ} (hg : 0 < g) (hQ : 0 < Q) (hd : 0 < d)
    (hdQ : d ∣ Q) (hperiod : LambertDigits.Binary.typeModulus g P k ∣ Q / d) (b : Fin g) :
    LambertDigits.Arithmetic.Model.residueAverage Q (fun a =>
      if periodicShiftResidue w g P k (LambertDigits.Arithmetic.Model.coverIndex d a + j) = b.val
      then 1 else 0) = periodicPhaseDensity w g P k b := by
  let F : ℕ → ℝ := fun n => if periodicShiftResidue w g P k n = b.val then 1 else 0
  have hF : Function.Periodic F (LambertDigits.Binary.typeModulus g P k) := by
    intro n
    simp only [F, periodicShiftResiduePeriodic w g P k n]
  have hFM : Function.Periodic F (Q / d) := by
    obtain ⟨m, hm⟩ := hperiod
    rw [hm]
    simpa only [Nat.cast_id, Nat.mul_comm] using hF.nat_mul m
  have hM : 0 < Q / d := Nat.div_pos (Nat.le_of_dvd hQ hdQ) hd
  change LambertDigits.Arithmetic.Model.residueAverage Q (fun a => F (LambertDigits.Arithmetic.Model.coverIndex d a + j)) = _
  rw [LambertDigits.Poisson.Hits.residue_average_cover_index hQ hd hdQ F hFM j]
  calc
    _ = LambertDigits.Arithmetic.Model.residueAverage (LambertDigits.Binary.typeModulus g P k) F := by
      simpa only [Nat.add_zero] using LambertDigits.Arithmetic.Model.residueAverage_period_dvd
        (LambertDigits.Binary.typeModulus_pos hg P k) hM hperiod F hF 0
    _ = periodicPhaseDensity w g P k b := by
      unfold periodicPhaseDensity
      rw [LambertDigits.Resonance.ZeroBlocks.predicateResidueDensity_eq_average]
      congr 1
      funext n
      dsimp only [F]
      split_ifs <;> rfl

private theorem residueAverageFiniteSum {A : Type*} (Q : ℕ) (s : Finset A)
    (f : A → ℕ → ℝ) :
    LambertDigits.Arithmetic.Model.residueAverage Q (fun a => ∑ i ∈ s, f i a) =
      ∑ i ∈ s, LambertDigits.Arithmetic.Model.residueAverage Q (f i) := by
  unfold LambertDigits.Arithmetic.Model.residueAverage
  rw [sum_comm, sum_div]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The central phase count is the sum of its literal source indicators. -/
theorem centralPhaseIncidencesCardSum (w : ℕ → ℕ) (g P k : ℕ)
    (ds : Finset ℕ) (x₀ ell a : ℕ) (b : Fin g) :
    ((centralPhaseIncidences w g P k ds x₀ ell a b).card : ℝ) =
      ∑ d ∈ ds, ∑ j ∈ Ioc x₀ (ell - x₀),
        if periodicShiftResidue w g P k (LambertDigits.Arithmetic.Model.coverIndex d a + j) = b.val
        then 1 else 0 := by
  simp only [centralPhaseIncidences, LambertDigits.Arithmetic.Model.cells, card_filter, Nat.cast_sum,
    Nat.cast_ite, Nat.cast_one, Nat.cast_zero, sum_product]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The exact original-class central incidence mean, with both boundary margins
still visible in the central source length. -/
theorem centralPhaseIncidenceMean (w : ℕ → ℕ) (P k x₀ ell : ℕ)
    {g Q : ℕ} (hg : 0 < g) (hQ : 0 < Q)
    (ds : Finset ℕ) (hd : ∀ d ∈ ds, 0 < d) (hdQ : ∀ d ∈ ds, d ∣ Q)
    (hperiod : ∀ d ∈ ds, LambertDigits.Binary.typeModulus g P k ∣ Q / d) (b : Fin g) :
    LambertDigits.Arithmetic.Model.residueAverage Q
      (fun a => ((centralPhaseIncidences w g P k ds x₀ ell a b).card : ℝ)) =
      (ds.card : ℝ) * (((ell - x₀) - x₀ : ℕ) : ℝ) * periodicPhaseDensity w g P k b := by
  simp_rw [centralPhaseIncidencesCardSum, residueAverageFiniteSum]
  calc
    _ = ∑ d ∈ ds, ∑ _j ∈ Ioc x₀ (ell - x₀), periodicPhaseDensity w g P k b := by
      apply sum_congr rfl
      intro d hds
      apply sum_congr rfl
      intro j hj
      exact periodicSourcePhaseMean w P k j hg hQ (hd d hds) (hdQ d hds)
        (hperiod d hds) b
    _ = _ := by simp [mul_assoc]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The genuine offset fibers partition the central phase incidences exactly. -/
theorem centralPhaseFiberSum (w : ℕ → ℕ) (g P k : ℕ)
    (ds : Finset ℕ) (x₀ ell a D : ℕ) (b : Fin g)
    (hds : ∀ d ∈ ds, 0 < d ∧ d ≤ D) :
    (∑ t : Fin (D * (ell + 1)),
      (centralPhaseFiber w g P k ds x₀ ell a t.val b).card) =
      (centralPhaseIncidences w g P k ds x₀ ell a b).card := by
  rw [Fin.sum_univ_eq_sum_range
    (fun t => (centralPhaseFiber w g P k ds x₀ ell a t b).card)]
  symm
  apply card_eq_sum_card_fiberwise
  intro dj hdj
  have hmem := (memCentralPhaseIncidences w g P k ds x₀ ell a b dj.1 dj.2).mp hdj
  apply mem_range.mpr
  exact LambertDigits.Arithmetic.Model.source_shift_lt (hds dj.1 hmem.1).1 (hds dj.1 hmem.1).2
    (hmem.2.2.1.trans (Nat.sub_le ell x₀)) a

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
Grouping by the actual common offsets leaves the original class mean unchanged. -/
theorem centralPhaseFiberMean (w : ℕ → ℕ) (P k x₀ ell D : ℕ)
    {g Q : ℕ} (hg : 0 < g) (hQ : 0 < Q) (ds : Finset ℕ)
    (hds : ∀ d ∈ ds, 0 < d ∧ d ≤ D) (hdQ : ∀ d ∈ ds, d ∣ Q)
    (hperiod : ∀ d ∈ ds, LambertDigits.Binary.typeModulus g P k ∣ Q / d) (b : Fin g) :
    LambertDigits.Arithmetic.Model.residueAverage Q (fun a =>
      ∑ t : Fin (D * (ell + 1)),
        ((centralPhaseFiber w g P k ds x₀ ell a t.val b).card : ℝ)) =
      (ds.card : ℝ) * (((ell - x₀) - x₀ : ℕ) : ℝ) * periodicPhaseDensity w g P k b := by
  have hfiber (a : ℕ) :
      (∑ t : Fin (D * (ell + 1)),
        ((centralPhaseFiber w g P k ds x₀ ell a t.val b).card : ℝ)) =
        ((centralPhaseIncidences w g P k ds x₀ ell a b).card : ℝ) := by
    exact_mod_cast centralPhaseFiberSum w g P k ds x₀ ell a D b hds
  simp_rw [hfiber]
  exact centralPhaseIncidenceMean w P k x₀ ell hg hQ ds
    (fun d hd => (hds d hd).1) hdQ hperiod b

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The exact central mean per phase cell is g times the periodic source density,
multiplied by the explicitly retained two-margin boundary factor. -/
theorem periodicCentralIntensityEq (w : ℕ → ℕ) (P k x₀ ell : ℕ)
    {g Q : ℕ} (hg : 0 < g) (hQ : 0 < Q) (ds : Finset ℕ)
    (hne : ds.Nonempty) (hx : x₀ < ell) (hgL : g ∣ ell - x₀)
    (hd : ∀ d ∈ ds, 0 < d) (hdQ : ∀ d ∈ ds, d ∣ Q)
    (hperiod : ∀ d ∈ ds, LambertDigits.Binary.typeModulus g P k ∣ Q / d) (b : Fin g) :
    periodicCentralIntensity w g P k Q ds x₀ ell b =
      (g : ℝ) * (((ell - x₀) - x₀ : ℕ) : ℝ) / ((ell - x₀ : ℕ) : ℝ) *
        periodicPhaseDensity w g P k b := by
  have hL : 0 < ell - x₀ := Nat.sub_pos_of_lt hx
  have hdiv : 0 < (ell - x₀) / g := Nat.div_pos (Nat.le_of_dvd hL hgL) hg
  have hds0 : (ds.card : ℝ) ≠ 0 := by exact_mod_cast card_ne_zero.mpr hne
  have hg0 : (g : ℝ) ≠ 0 := by exact_mod_cast hg.ne'
  have hdiv0 : (((ell - x₀) / g : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hdiv.ne'
  have hproduct : (g : ℝ) * (((ell - x₀) / g : ℕ) : ℝ) = ((ell - x₀ : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_div_cancel' hgL
  unfold periodicCentralIntensity
  rw [centralPhaseIncidenceMean w P k x₀ ell hg hQ ds hd hdQ hperiod b, Nat.cast_mul]
  rw [← hproduct]
  field_simp [hds0, hg0, hdiv0]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The same central rate normalized by the literal cell set in any initial class;
its cardinality is not supplied as a probabilistic hypothesis. -/
theorem centralPhaseMeanPerCell (w : ℕ → ℕ) (P k x₀ ell a : ℕ)
    {g Q : ℕ} (hg : 0 < g) (hQ : 0 < Q) (ds : Finset ℕ)
    (hne : ds.Nonempty) (hx : x₀ < ell) (hgL : g ∣ ell - x₀)
    (hd : ∀ d ∈ ds, 0 < d) (hdQ : ∀ d ∈ ds, d ∣ Q)
    (hperiod : ∀ d ∈ ds, LambertDigits.Binary.typeModulus g P k ∣ Q / d) (b : Fin g) :
    LambertDigits.Arithmetic.Model.residueAverage Q
      (fun a' => ((centralPhaseIncidences w g P k ds x₀ ell a' b).card : ℝ)) /
        ((phaseCells ds x₀ ell a g b).card : ℝ) =
      (g : ℝ) * (((ell - x₀) - x₀ : ℕ) : ℝ) / ((ell - x₀ : ℕ) : ℝ) *
        periodicPhaseDensity w g P k b := by
  rw [phaseCellsCard ds x₀ ell a hg hx.le hgL b]
  exact periodicCentralIntensityEq w P k x₀ ell hg hQ ds hne hx hgL hd hdQ hperiod b

end LambertDigits.Additive
