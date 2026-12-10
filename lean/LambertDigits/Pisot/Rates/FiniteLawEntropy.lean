import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Entropy.Basic
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-! # Entropy of arbitrary laws with finite observable ranges

An arbitrary probability law on a countable sample space can be
compressed to a finite weighted sample without changing either of two
finite-valued observables. This transfers the itinerary comparison
from finite samples to every probability law of the starting index.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Finset Real LambertDigits.Averages
open scoped Classical

namespace LambertDigits.Pisot.Rates

variable {ι α β : Type*}
variable [DecidableEq ι] [DecidableEq α] [DecidableEq β]

/-- Shannon entropy in bits of a probability mass function.
It is used below only when the distribution has finite support. -/
def pmfEntropy (p : PMF α) : ℝ :=
  (∑' a, negMulLog (p a).toReal) / log 2

/-- Entropy in bits of the actual pushforward law of an observable. -/
def observableEntropy (μ : PMF ι) (X : ι → α) : ℝ :=
  pmfEntropy (μ.map X)

/-- A finitely supported probability mass function gives the
finite weighted sample used by the existing entropy lemmas. -/
def sampleOfFinitePMF (p : PMF ι) (hp : p.support.Finite) : Sample ι where
  s := hp.toFinset
  w := fun i => (p i).toReal
  w_nonneg := fun _ _ => ENNReal.toReal_nonneg
  sum_w := by
    rw [← ENNReal.toReal_sum (fun i _ => p.apply_ne_top i)]
    have hsum : ∑ i ∈ hp.toFinset, p i = 1 := by
      rw [← p.tsum_coe]
      symm
      apply tsum_eq_sum
      intro i hi
      exact (p.apply_eq_zero_iff i).mpr (by simpa using hi)
    rw [hsum, ENNReal.toReal_one]

/-- The finite sample preserves every observable's actual law. -/
theorem sampleOfFinitePMF_law (p : PMF ι) (hp : p.support.Finite)
    (X : ι → α) (a : α) :
    (sampleOfFinitePMF p hp).law X a = ((p.map X) a).toReal := by
  cases Subsingleton.elim (inferInstance : DecidableEq α) (Classical.decEq α)
  rw [PMF.map_apply]
  have hsum : (∑' i, if a = X i then p i else 0) =
      ∑ i ∈ hp.toFinset, if a = X i then p i else 0 := by
    apply tsum_eq_sum
    intro i hi
    have hz : p i = 0 := (p.apply_eq_zero_iff i).mpr (by simpa using hi)
    simp [hz]
  rw [hsum, ENNReal.toReal_sum]
  · simp [Sample.law, sampleOfFinitePMF, sum_filter, apply_ite, eq_comm]
  · intro i hi
    split_ifs
    · exact p.apply_ne_top i
    · exact ENNReal.zero_ne_top

/-- The finite sample preserves Shannon entropy of every observable. -/
theorem sampleOfFinitePMF_H (p : PMF ι) (hp : p.support.Finite)
    (X : ι → α) :
    (sampleOfFinitePMF p hp).H X = observableEntropy p X := by
  unfold observableEntropy pmfEntropy Sample.H
  congr 1
  have hsum : (∑' a, negMulLog ((p.map X) a).toReal) =
      ∑ a ∈ hp.toFinset.image X, negMulLog ((p.map X) a).toReal := by
    apply tsum_eq_sum
    intro a ha
    have hz : (p.map X) a = 0 := by
      apply ((p.map X).apply_eq_zero_iff a).mpr
      rw [PMF.support_map]
      rintro ⟨i, hi, rfl⟩
      exact ha (mem_image.mpr ⟨i, by simpa using hi, rfl⟩)
    simp [hz]
  rw [hsum]
  apply sum_congr rfl
  intro a ha
  rw [sampleOfFinitePMF_law]

/-- Two finite-valued observables under an arbitrary law on the
natural numbers have the same entropies as on one finite sample. -/
theorem exists_sample_preserving_two_entropies (μ : PMF ℕ)
    (U : ℕ → α) (V : ℕ → β)
    (hU : (Set.range U).Finite) (hV : (Set.range V).Finite) :
    ∃ S : Sample ℕ,
      S.H U = observableEntropy μ U ∧ S.H V = observableEntropy μ V := by
  let W : ℕ → α × β := fun n => (U n, V n)
  have hW : (Set.range W).Finite :=
    (hU.prod hV).subset (by rintro _ ⟨n, rfl⟩; exact ⟨⟨n, rfl⟩, ⟨n, rfl⟩⟩)
  let rep : α × β → ℕ := fun z =>
    if h : z ∈ Set.range W then Classical.choose h else 0
  have hrep (n : ℕ) : W (rep (W n)) = W n := by
    have hn : W n ∈ Set.range W := ⟨n, rfl⟩
    simp only [rep, dif_pos hn]
    exact Classical.choose_spec hn
  let p := μ.map (rep ∘ W)
  have hp : p.support.Finite := by
    apply (hW.image rep).subset
    rw [PMF.support_map]
    rintro z ⟨n, hn, rfl⟩
    exact ⟨W n, ⟨n, rfl⟩, rfl⟩
  have hmapU : p.map U = μ.map U := by
    rw [show p = μ.map (rep ∘ W) from rfl, PMF.map_comp]
    congr 1
    funext n
    exact congrArg Prod.fst (hrep n)
  have hmapV : p.map V = μ.map V := by
    rw [show p = μ.map (rep ∘ W) from rfl, PMF.map_comp]
    congr 1
    funext n
    exact congrArg Prod.snd (hrep n)
  refine ⟨sampleOfFinitePMF p hp, ?_, ?_⟩
  · rw [sampleOfFinitePMF_H, observableEntropy, hmapU]
    rfl
  · rw [sampleOfFinitePMF_H, observableEntropy, hmapV]
    rfl

/-- `lem:itinerary-digits`: a comparison for every finite
weighted sample holds for every law of the starting index, provided
both observables have finite ranges.
-/
theorem entropy_comparison_for_all_laws (U : ℕ → α) (V : ℕ → β)
    (hU : (Set.range U).Finite) (hV : (Set.range V).Finite) (C : ℝ)
    (h : ∀ S : Sample ℕ, S.H U ≤ S.H V + C) (μ : PMF ℕ) :
    observableEntropy μ U ≤ observableEntropy μ V + C := by
  obtain ⟨S, hSU, hSV⟩ := exists_sample_preserving_two_entropies μ U V hU hV
  simpa only [hSU, hSV] using h S

end LambertDigits.Pisot.Rates

#print axioms LambertDigits.Pisot.Rates.sampleOfFinitePMF_law
#print axioms LambertDigits.Pisot.Rates.sampleOfFinitePMF_H
#print axioms LambertDigits.Pisot.Rates.exists_sample_preserving_two_entropies
#print axioms LambertDigits.Pisot.Rates.entropy_comparison_for_all_laws
