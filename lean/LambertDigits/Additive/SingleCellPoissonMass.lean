import LambertDigits.Additive.SingleCellPoisson
import LambertDigits.Poisson.Hits.MomentsVectorMass
import LambertDigits.Poisson.Hits.VectorPointMasses

/-! # The actual single-cell atom laws, including zero Poisson intensity

The existing Levy and lattice-cell results are applied to the literal
mixed single-cell experiment.  The original source weights and all J
cells are retained.  A harmless Poisson fallback only defines a probability
measure at scales with no cells; it disappears under eventual positivity.
-/
noncomputable section
open Filter Finset MeasureTheory LambertDigits.Arithmetic.Model
open scoped Classical BigOperators Topology ENNReal NNReal
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.Additive

/-- The actual mean proportion of cells with exactly v hits. -/
def singleCellAtomMean {S : Type} [Fintype S] {J k : ℕ}
    (F : ReadField S J k) (v : ℕ) : ℝ :=
  (∑ s, F.π s * ∑ a : Fin J,
    F.expectation s (fun x => if ReadField.hits x a = v then 1 else 0)) / J

/-- The actual mixed one-cell law on the one-dimensional Euclidean space. -/
def singleCellDistribution {S : Type} [Fintype S] {J k : ℕ}
    (F : ReadField S J k) (hJ : 0 < J) :
    ProbabilityMeasure (EuclideanSpace ℝ (Fin 1)) :=
  (LambertDigits.Poisson.Hits.arithToKernel F).windowDistribution (singleCellSchema _) hJ (by norm_num)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The mass of the isolated integer cell is exactly the original weighted
single-cell atom frequency, with no change of probability law. -/
theorem singleCellDistributionAtom {S : Type} [Fintype S] {J k : ℕ}
    (F : ReadField S J k) (hJ : 0 < J) (v : ℕ) :
    (singleCellDistribution F hJ : Measure (EuclideanSpace ℝ (Fin 1))).real
      (LambertDigits.Poisson.Hits.poissonVectorCell (fun _ => v)) = singleCellAtomMean F v := by
  let K := LambertDigits.Poisson.Hits.arithToKernel F
  let W := singleCellSchema K
  letI : MeasurableSpace (LambertDigits.Probability.windowSpace S 1 J k) := ⊤
  let E := LambertDigits.Poisson.Hits.poissonVectorCell (fun _ : Fin 1 => v)
  have hE : MeasurableSet E := measurableSet_ball
  have hvec (u : LambertDigits.Probability.windowSpace S 1 J k) :
      LambertDigits.Probability.windowCountVector u =
        LambertDigits.Poisson.Hits.natCountVector (fun j => ReadField.hits u.2.2 (u.2.1 j)) := by
    ext j
    exact LambertDigits.Poisson.Hits.kernel_n_eq_arith_hits _ _
  have hmass : (singleCellDistribution F hJ : Measure (EuclideanSpace ℝ (Fin 1))).real E =
      LambertDigits.Probability.expectation (K.windowWeight W)
        (fun u => if LambertDigits.Probability.windowCountVector u ∈ E then 1 else 0) := by
    have hi := integral_indicator_const
      (μ := (singleCellDistribution F hJ : Measure (EuclideanSpace ℝ (Fin 1))))
      (1 : ℝ) (s := E) hE
    simp only [smul_eq_mul,mul_one] at hi
    rw [← hi]
    change (∫ x, E.indicator (fun _ => (1 : ℝ)) x
      ∂(LambertDigits.Probability.massOfLaw (K.windowLaw W hJ (by norm_num))).map
        LambertDigits.Probability.windowCountVector) = _
    rw [integral_map .of_discrete (measurable_const.indicator hE).aestronglyMeasurable,
      LambertDigits.Probability.integral_mass_of_law]
    rfl
  rw [hmass,K.expectation_window_weight]
  change (∑ s, F.π s * ((∑ w ∈ singleCellWindows J,
    LambertDigits.Probability.expectation (K.P s)
      (fun x => if LambertDigits.Probability.windowCountVector (s,w,x) ∈ E then 1 else 0)) /
        (singleCellWindows J).card)) = _
  simp only [singleCellWindowsCard]
  unfold singleCellAtomMean
  rw [sum_div]
  apply sum_congr rfl
  intro s hs
  rw [mul_div_assoc]
  congr 2
  rw [singleCellWindows,sum_image]
  · apply sum_congr rfl
    intro a ha
    apply congrArg (LambertDigits.Probability.expectation (K.P s))
    funext x
    rw [hvec]
    simp [E,LambertDigits.Poisson.Hits.nat_count_vector_mem_poisson_vector_cell_iff,
      singleCellWindow,funext_iff]
  · intro a ha b hb hab
    exact singleCellWindowInjective hab

/-- A total probability-measure family at the finitely irrelevant empty scales. -/
def singleCellDistributionOrPoisson {S : Type} [Fintype S] {J k : ℕ}
    (F : ReadField S J k) (β : ℝ) (hβ : 0 ≤ β) :
    ProbabilityMeasure (EuclideanSpace ℝ (Fin 1)) :=
  if hJ : 0 < J then singleCellDistribution F hJ
  else LambertDigits.Probability.poissonVectorDistribution (fun _ => ⟨β,hβ⟩)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The proved characteristic error yields weak convergence of the actual
one-cell experiment on every countably generated scale filter. -/
theorem singleCellDistributionTendsto {α : Type*} {l : Filter α}
    [l.IsCountablyGenerated] {S : α → Type} [∀ a, Fintype (S a)]
    {J k : α → ℕ} (F : ∀ a, ReadField (S a) (J a) (k a))
    (β : ℝ) (hβ : 0 ≤ β) (hJ : ∀ᶠ a in l, 0 < J a)
    (hchar : ∀ theta : ℝ,
      Tendsto (fun a => singleCellPoissonError (F a) β theta) l (𝓝 0)) :
    Tendsto (fun a => singleCellDistributionOrPoisson (F a) β hβ) l
      (𝓝 (LambertDigits.Probability.poissonVectorDistribution (fun _ : Fin 1 => ⟨β,hβ⟩))) := by
  apply LambertDigits.Poisson.Hits.vector_weak_of_characteristic
  intro theta
  rw [← LambertDigits.Poisson.Hits.poisson_vector_distribution_char_fun]
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ (hchar (theta 0))
  filter_upwards [hJ] with a ha
  simp only [singleCellDistributionOrPoisson,dif_pos ha]
  have h := (LambertDigits.Poisson.Hits.arithToKernel (F a)).window_counting_mass_poisson_error_le
    (singleCellSchema _) ha (by norm_num) (fun _ _ => β)
    (fun _ : Fin 1 => (⟨β,hβ⟩ : ℝ≥0)) (fun _ _ _ _ => rfl) theta
  have ht : (fun j : Fin 1 => theta j) = (fun _ => theta 0) := by
    funext j
    exact congrArg (fun i : Fin 1 => theta i) (Subsingleton.elim j 0)
  rw [ht] at h
  exact h

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
Every actual single-cell atom has its literal Poisson limit, including
beta=0; the original unit-intensity specialization is not used. -/
theorem singleCellAtomTendsto {α : Type*} {l : Filter α}
    [l.IsCountablyGenerated] {S : α → Type} [∀ a, Fintype (S a)]
    {J k : α → ℕ} (F : ∀ a, ReadField (S a) (J a) (k a))
    (β : ℝ) (hβ : 0 ≤ β) (hJ : ∀ᶠ a in l, 0 < J a)
    (hchar : ∀ theta : ℝ,
      Tendsto (fun a => singleCellPoissonError (F a) β theta) l (𝓝 0)) (v : ℕ) :
    Tendsto (fun a => singleCellAtomMean (F a) v) l
      (𝓝 (Real.exp (-β)*β^v/(Nat.factorial v : ℝ))) := by
  have h := LambertDigits.Poisson.Hits.poisson_vector_cell_tendsto_of_weak
    (fun a => singleCellDistributionOrPoisson (F a) β hβ)
    (fun _ : Fin 1 => (⟨β,hβ⟩ : ℝ≥0)) (fun _ => v)
    (singleCellDistributionTendsto F β hβ hJ hchar)
  simp only [Fin.prod_univ_one,NNReal.coe_mk] at h
  apply h.congr'
  filter_upwards [hJ] with a ha
  simp only [singleCellDistributionOrPoisson,dif_pos ha,singleCellDistributionAtom]

end LambertDigits.Additive
