import LambertDigits.Pisot.Parry.EmpiricalMass
import LambertDigits.Pisot.Parry.MassDomination
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-!
# Compact empirical laws, domination, and invariant limit identification

These are measure-theoretic implications with their hypotheses visible. The
Pisot geometry supplies the interval estimate; uniqueness of an absolutely
continuous invariant probability then identifies every subsequential limit.
-/

noncomputable section
open Filter MeasureTheory Set Finset
open scoped Topology ENNReal NNReal Classical

namespace LambertDigits.Pisot.Parry

def unitSupportedProbabilities : Set (ProbabilityMeasure ℝ) :=
  {μ | (μ : Measure ℝ) (Icc (0 : ℝ) 1)ᶜ = 0}

theorem isCompact_unitSupportedProbabilities : IsCompact unitSupportedProbabilities := by
  have h := isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le
    (E := ℝ) (u := fun _ : ℕ => (0 : ℝ≥0))
    (K := fun _ : ℕ => Icc (0 : ℝ) 1) tendsto_const_nhds
    (fun _ => isCompact_Icc) (Or.inl inferInstance)
  simpa only [unitSupportedProbabilities, nonpos_iff_eq_zero,
    ProbabilityMeasure.null_iff_toMeasure_null, forall_const] using h

theorem empiricalLaw_mem_unitSupportedProbabilities (x : ℕ → ℝ)
    (hx : ∀ n, x n ∈ Icc (0 : ℝ) 1) (N : ℕ) :
    empiricalLaw x N ∈ unitSupportedProbabilities := by
  change ((((N + 1 : ℕ) : ℝ≥0∞)⁻¹ •
    ∑ n ∈ range (N + 1), Measure.dirac (x n)) (Icc (0 : ℝ) 1)ᶜ) = 0
  rw [Measure.smul_apply, Measure.finsetSum_apply]
  have hd : ∀ n, Measure.dirac (x n) (Icc (0 : ℝ) 1)ᶜ = 0 :=
    fun n => by simp [Measure.dirac_apply, hx n]
  simp only [hd, sum_const_zero, smul_zero]

/-- Correct Portmanteau bounds imply domination of each weak subsequential
    limit. In particular the argument does not presuppose null endpoints. -/
theorem weakLimit_dominated_of_limsup_closedInterval
    (μs : ℕ → ProbabilityMeasure ℝ) (C : ℝ≥0)
    (hb : ∀ a b : ℝ, atTop.limsup (fun N => (μs N : Measure ℝ) (Icc a b)) ≤
      (C : ℝ≥0∞) * ENNReal.ofReal (b - a))
    (Ns : ℕ → ℕ) (hNs : Tendsto Ns atTop atTop)
    (μ : ProbabilityMeasure ℝ)
    (hlim : Tendsto (μs ∘ Ns) atTop (𝓝 μ)) :
    (μ : Measure ℝ) ≤ C • (volume : Measure ℝ) := by
  apply measure_le_smul_volume_of_Ioo
  intro a b
  calc
    (μ : Measure ℝ) (Ioo a b) ≤
        atTop.limsup (fun j => (μs (Ns j) : Measure ℝ) (Icc a b)) :=
      openInterval_mass_le_limsup_closedInterval (μs ∘ Ns) μ hlim a b
    _ ≤ atTop.limsup (fun N => (μs N : Measure ℝ) (Icc a b)) :=
      hNs.limsup_comp_le_limsup
        (u := fun N => (μs N : Measure ℝ) (Icc a b))
    _ ≤ _ := hb a b

/-- A finite interval estimate and uniqueness of the AC invariant probability
    imply weak convergence of the full empirical sequence. -/
theorem empiricalLaw_tendsto_of_acip_unique {β : ℝ} (hβ : β ≠ 0)
    (x : ℕ → ℝ) (hx : ∀ n, x (n + 1) = LambertDigits.Pisot.Geometry.betaMap β (x n))
    (hxI : ∀ n, x n ∈ Icc (0 : ℝ) 1) (C : ℝ≥0)
    (hb : ∀ a b : ℝ,
      atTop.limsup (fun N => (empiricalLaw x N : Measure ℝ) (Icc a b)) ≤
        (C : ℝ≥0∞) * ENNReal.ofReal (b - a))
    (μ : ProbabilityMeasure ℝ)
    (huniq : ∀ ν : ProbabilityMeasure ℝ, (ν : Measure ℝ) ≪ volume →
      MeasurePreserving (LambertDigits.Pisot.Geometry.betaMap β) (ν : Measure ℝ) (ν : Measure ℝ) → ν = μ) :
    Tendsto (empiricalLaw x) atTop (𝓝 μ) := by
  apply isCompact_unitSupportedProbabilities.tendsto_nhds_of_unique_mapClusterPt
    (Eventually.of_forall (empiricalLaw_mem_unitSupportedProbabilities x hxI))
  intro ν _ hν
  rcases hν.exists_seq_tendsto with ⟨Ns, hlim, hNs⟩
  have hdom := weakLimit_dominated_of_limsup_closedInterval
    (empiricalLaw x) C hb Ns hNs ν hlim
  have hac : (ν : Measure ℝ) ≪ volume := by
    intro s hs
    apply le_antisymm _ bot_le
    calc
      (ν : Measure ℝ) s ≤ (C • (volume : Measure ℝ)) s := hdom s
      _ = 0 := by simp [Measure.smul_apply, hs]
  apply huniq ν hac
  exact betaMap_measurePreserving_of_empirical_limit hβ x hx Ns hNs ν hlim hac

end LambertDigits.Pisot.Parry

#print axioms LambertDigits.Pisot.Parry.isCompact_unitSupportedProbabilities
#print axioms LambertDigits.Pisot.Parry.weakLimit_dominated_of_limsup_closedInterval
#print axioms LambertDigits.Pisot.Parry.empiricalLaw_tendsto_of_acip_unique
