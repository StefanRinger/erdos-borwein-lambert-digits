import LambertDigits.Rates.Pisot.PartitionKernel
import LambertDigits.Rates.Parry.ConditionalObservation
import LambertDigits.Rates.Parry.ObservedMixing

/-! # The finite Markov presentation of the actual greedy Pisot digits -/
noncomputable section
open Finset Set LambertDigits.Pisot.Geometry LambertDigits.Pisot.Parry MeasureTheory Matrix LambertDigits.Rates.Parry
open scoped Classical ENNReal
namespace LambertDigits.Rates.Pisot
variable {β : ℝ} (hβ : IsPisot β)

/-- The actual Parry probability law inside one concrete interval cell. -/
def parryCellLaw (i : (pisotPartition hβ).Cell) : Measure ℝ :=
  conditionalCell (parryMeasure β) (pisotPartition hβ).cell (stationaryMass hβ) i

instance parryCellLaw_probability (i : (pisotPartition hβ).Cell) :
    IsProbabilityMeasure (parryCellLaw hβ i) := by
  letI : IsProbabilityMeasure (parryMeasure β) := parryMeasure_isProbabilityMeasure hβ.1
  exact conditionalCell_probability (parryMeasure β) (pisotPartition hβ).cell
    (stationaryMass_pos hβ) (fun _ => rfl) i

/-- The original Parry measure is exactly its finite cell mixture. -/
theorem parryMeasure_eq_cellMixture :
    parryMeasure β = cellMixture (parryCellLaw hβ) (stationaryMass hβ) := by
  exact measure_eq_cell_mixture (parryMeasure β) (pisotPartition hβ).cell
    (stationaryMass_pos hβ) (pisotPartition hβ).measurable_cell
    (pisotPartition hβ).pairwise_disjoint (by
      rw [(pisotPartition hβ).iUnion_cell, parryMeasure_restrict_unitInterval])

/-- The actual normalized cell laws evolve by the concrete transition matrix. -/
theorem parryCellLaw_map (i : (pisotPartition hβ).Cell) :
    (parryCellLaw hβ i).map (betaMap β) =
      cellMixture (parryCellLaw hβ) (transitionMatrix hβ i) :=
  conditionalCell_map (parryMeasure β) (pisotPartition hβ).cell
    (stationaryMass_pos hβ) (transitionMatrix_nonneg hβ) (measurable_betaMap β)
    (map_parry_cell_transition hβ) i

/-- The actual nonnegative digit carried by a concrete interval atom. -/
def cellNatDigit (i : (pisotPartition hβ).Cell) : ℕ := (cellDigit hβ i).toNat

/-- The state label is the genuine first greedy digit everywhere in its cell. -/
theorem firstDigit_eq_cellNatDigit (i : (pisotPartition hβ).Cell) {x : ℝ}
    (hx : x ∈ (pisotPartition hβ).cell i) : greedyDigit β x 0 = cellNatDigit hβ i := by
  change ⌊β*x⌋₊ = (cellDigit hβ i).toNat
  rw [← Int.floor_toNat, cell_floor_constant hβ i hx]

/-- The actual digit label filters the normalized state law exactly. -/
theorem parryCellLaw_observation (i : (pisotPartition hβ).Cell) (b : ℕ) :
    (parryCellLaw hβ i).restrict {x | greedyDigit β x 0 = b} =
      if cellNatDigit hβ i = b then parryCellLaw hβ i else 0 :=
  conditionalCell_observation (parryMeasure β) (pisotPartition hβ).cell (stationaryMass hβ)
    (cellNatDigit hβ) (fun x => greedyDigit β x 0)
    (fun b => measurableSet_eq_fun (measurable_greedyDigit β 0) measurable_const)
    (fun i x hx => firstDigit_eq_cellNatDigit hβ i hx) i b

/-- A finite word is extended only to feed the finite-cylinder recursion;
the extension does not alter any of its original positions. -/
def extendGreedyWord {r : ℕ} (w : Fin r → ℕ) (n : ℕ) : ℕ :=
  if h : n < r then w ⟨n,h⟩ else 0

/-- The observed Markov event is exactly the original greedy cylinder
inside the unit interval. -/
theorem greedyCylinder_eq_observed {r : ℕ} (w : Fin r → ℕ) :
    greedyCylinder β r w = Ico (0:ℝ) 1 ∩
      observedCylinder (betaMap β) (fun x => greedyDigit β x 0) (extendGreedyWord w) r := by
  ext x
  rw [Set.mem_inter_iff, mem_observedCylinder_iff]
  constructor
  · rintro ⟨hx,hw⟩
    refine ⟨hx,fun k hk => ?_⟩
    have he := congrFun hw ⟨k,hk⟩
    simpa only [greedyWord,greedyDigit,Nat.zero_add,Function.iterate_zero_apply,
      extendGreedyWord,dif_pos hk] using he
  · rintro ⟨hx,hw⟩
    refine ⟨hx,funext (fun k => ?_)⟩
    have he := hw k.val k.isLt
    simpa only [greedyWord,greedyDigit,Nat.zero_add,Function.iterate_zero_apply,
      extendGreedyWord,dif_pos k.isLt] using he

/-- The genuine cylinder and the Markov observation event have exactly the
same restricted Parry measure, not merely the same total mass. -/
theorem parry_restrict_greedyCylinder {r : ℕ} (w : Fin r → ℕ) :
    (parryMeasure β).restrict (greedyCylinder β r w) =
      (parryMeasure β).restrict
        (observedCylinder (betaMap β) (fun x => greedyDigit β x 0) (extendGreedyWord w) r) := by
  have hmeas := observedCylinder_measurable (measurable_betaMap β)
    (fun b => measurableSet_eq_fun (measurable_greedyDigit β 0) measurable_const)
    (extendGreedyWord w) r
  rw [greedyCylinder_eq_observed, Set.inter_comm, ← Measure.restrict_restrict hmeas,
    parryMeasure_restrict_unitInterval]

/-- The actual greedy-word probability is the total of the actual
recursively constructed terminal state weights. -/
theorem greedyCylinder_mass_eq_terminal {r : ℕ} (w : Fin r → ℕ) :
    (parryMeasure β).real (greedyCylinder β r w) =
      ∑ i, observedWeights (transitionMatrix hβ) (stationaryMass hβ) (cellNatDigit hβ)
        (extendGreedyWord w) r i := by
  have he := congrArg (fun μ : Measure ℝ => μ.real Set.univ)
    (parry_restrict_greedyCylinder (β := β) w)
  simp only [measureReal_restrict_apply_univ] at he
  rw [he]
  exact observedCylinder_mass (parryMeasure β) (parryCellLaw hβ)
    (transitionMatrix_stochastic hβ) (fun i => (stationaryMass_pos hβ i).le)
    (parryMeasure_eq_cellMixture hβ) (measurable_betaMap β) (parryCellLaw_map hβ)
    (cellNatDigit hβ) (fun x => greedyDigit β x 0) (parryCellLaw_observation hβ)
    (fun b => measurableSet_eq_fun (measurable_greedyDigit β 0) measurable_const)
    (extendGreedyWord w) r

end LambertDigits.Rates.Pisot

#print axioms LambertDigits.Rates.Pisot.parryCellLaw_map
#print axioms LambertDigits.Rates.Pisot.greedyCylinder_mass_eq_terminal
