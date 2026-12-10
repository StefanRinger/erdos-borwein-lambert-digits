import LambertDigits.Pisot.Transfer.ActiveSource
import LambertDigits.Pisot.Transfer.ActiveRemainderRates
import LambertDigits.Foundations.Canonical.LambertDigits.Examples.Poisson.RemainderConnection

/-! # The actual finite remainder record on the same coupled source -/

noncomputable section
open Finset Filter LambertDigits.Foundations.Entropy LambertDigits.Arithmetic.Model.ModelImport
open scoped BigOperators Classical Topology

namespace LambertDigits.Pisot.Transfer

set_option backward.isDefEq.respectTransparency false

def activeRemainderCode (f : ℕ → ℤ) (c Y : ℝ) :
    SourcesCode (↥(activeShifts f c Y) → ℤ) := natSourcesCode _

def activeRemainderSource (f : ℕ → ℤ) (C c Y : ℝ)
    (s : Fin (frameworkModulus (activeD f Y))) (ω : ℕ) : ℕ :=
  if activeSourceNat f C c Y s ω ∈ probe (activeN f Y) (frameworkModulus (activeD f Y)) s
  then activeSourceNat f C c Y s ω else 0

def activeWNat (f : ℕ → ℤ) (C c Y : ℝ)
    (s : Fin (frameworkModulus (activeD f Y))) (ω : ℕ) : ℕ :=
  (activeRemainderCode f c Y).code (activeRemainderRecord f c Y s (activeRemainderSource f C c Y s ω))

def activeRemainderAlphabet (f : ℕ → ℤ) (c Y : ℝ) : Finset ℕ :=
  Finset.univ.biUnion fun s : Fin (frameworkModulus (activeD f Y)) =>
    (insert 0 (probe (activeN f Y) (frameworkModulus (activeD f Y)) s)).image
      (fun n => (activeRemainderCode f c Y).code (activeRemainderRecord f c Y s n))

theorem active_w_nat_mem (f : ℕ → ℤ) (C c Y : ℝ)
    (s : Fin (frameworkModulus (activeD f Y))) (ω : ℕ) :
    activeWNat f C c Y s ω ∈ activeRemainderAlphabet f c Y := by
  apply mem_biUnion.mpr
  refine ⟨s, mem_univ _, mem_image.mpr ⟨activeRemainderSource f C c Y s ω, ?_, rfl⟩⟩
  unfold activeRemainderSource
  split_ifs with h
  · exact mem_insert_of_mem h
  · exact mem_insert_self _ _

/-- Positivity of the original coupled mass forces the genuine AP source. -/
theorem active_source_nat_mem_of_mass {f : ℕ → ℤ} {C c Y : ℝ}
    {hbound : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C}
    {s : Fin (frameworkModulus (activeD f Y))}
    (hK : Nonempty (activeCoupling f C c hbound Y s)) {ω : ℕ}
    (hω : activeMassNat f C c hbound Y s ω ≠ 0) :
    activeSourceNat f C c Y s ω ∈ probe (activeN f Y) (frameworkModulus (activeD f Y)) s := by
  by_contra hn
  have hn' : activeSourceNat f C c Y s ω ∉
      residueClassesSample (activeN f Y) (frameworkModulus (activeD f Y)) s := by
    rwa [← LambertDigits.Examples.Poisson.sieve_sample_eq_framework_sample]
  let E := {q : ℕ | activeSourceNat f C c Y s q = activeSourceNat f C c Y s ω}
  have hs := (active_mass_nat_has_sum f C c hbound Y s).summable.indicator E
  have hh := hs.le_tsum ω (fun q _ => Set.indicator_nonneg
    (fun r _ => active_mass_nat_nonneg f C c hbound Y s r) q)
  have hle : activeMassNat f C c hbound Y s ω ≤
      imageMass (activeMassNat f C c hbound Y s) (activeSourceNat f C c Y s)
        (activeSourceNat f C c Y s ω) := by
    simp only [E, Set.indicator_apply, Set.mem_setOf_eq, if_true] at hh
    apply hh.trans_eq
    unfold imageMass
    apply tsum_congr
    intro q
    split_ifs <;> rfl
  rw [active_source_nat_uniform f C c hbound Y s hK, uniformMass, if_neg hn'] at hle
  exact hω (le_antisymm hle (active_mass_nat_nonneg f C c hbound Y s ω))

theorem active_w_nat_decode_at_source {f : ℕ → ℤ} {C c Y : ℝ}
    {s : Fin (frameworkModulus (activeD f Y))} {ω : ℕ}
    (hω : activeSourceNat f C c Y s ω ∈ probe (activeN f Y) (frameworkModulus (activeD f Y)) s) :
    (activeRemainderCode f c Y).decode (activeWNat f C c Y s ω) =
      activeRemainderRecord f c Y s (activeSourceNat f C c Y s ω) := by
  simp only [activeWNat, activeRemainderSource, if_pos hω,
    LambertDigits.Examples.Poisson.sources_code_decode_code]

/-- The coded record entropy is exactly its original arithmetic sample entropy. -/
theorem active_w_nat_entropy_eq {f : ℕ → ℤ} {C c Y : ℝ}
    (hbound : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C)
    (s : Fin (frameworkModulus (activeD f Y)))
    (hK : Nonempty (activeCoupling f C c hbound Y s))
    (hS : (probe (activeN f Y) (frameworkModulus (activeD f Y)) s).Nonempty) :
    discreteEntropyBit (activeMassNat f C c hbound Y s) (activeWNat f C c Y s) =
      (activeAPSample (activeN f Y) (frameworkModulus (activeD f Y)) s hS).H
        (activeRemainderRecord f c Y s) := by
  let S := activeAPSample (activeN f Y) (frameworkModulus (activeD f Y)) s hS
  let U (n : ℕ) : ℕ := (activeRemainderCode f c Y).code (activeRemainderRecord f c Y s
    (if n ∈ probe (activeN f Y) (frameworkModulus (activeD f Y)) s then n else 0))
  have hsource : imageMass (activeMassNat f C c hbound Y s) (activeSourceNat f C c Y s) =
      samplesMass S := by
    rw [active_source_nat_uniform f C c hbound Y s hK, ← LambertDigits.Examples.Poisson.sieve_sample_eq_framework_sample,
      uniform_mass_eq_sample _ hS]
    rfl
  have hW : discreteEntropyBit (activeMassNat f C c hbound Y s) (activeWNat f C c Y s) =
      S.H U := by
    change discreteEntropyBit (activeMassNat f C c hbound Y s)
      (fun ω => U (activeSourceNat f C c Y s ω)) = _
    exact LambertDigits.Examples.Poisson.discrete_entropy_bit_source_law (active_mass_nat_has_sum f C c hbound Y s).summable
      (activeSourceNat f C c Y s) S hsource U
  rw [hW]
  apply le_antisymm
  · apply S.H_le_of_determined U (activeRemainderRecord f c Y s)
    intro n hn m hm heq
    have hnS : n ∈ probe (activeN f Y) (frameworkModulus (activeD f Y)) s := hn
    have hmS : m ∈ probe (activeN f Y) (frameworkModulus (activeD f Y)) s := hm
    simpa only [U, if_pos hmS, if_pos hnS] using congrArg (activeRemainderCode f c Y).code heq
  · apply S.H_le_of_determined (activeRemainderRecord f c Y s) U
    intro n hn m hm heq
    have hnS : n ∈ probe (activeN f Y) (frameworkModulus (activeD f Y)) s := hn
    have hmS : m ∈ probe (activeN f Y) (frameworkModulus (activeD f Y)) s := hm
    exact (activeRemainderCode f c Y).leftInverse.injective
      (by simpa only [U, if_pos hmS, if_pos hnS] using heq)

def activeMeanRemainderEntropy (f : ℕ → ℤ) (C c : ℝ)
    (hbound : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C) (Y : ℝ) : ℝ :=
  (∑ s : Fin (frameworkModulus (activeD f Y)),
    discreteEntropyBit (activeMassNat f C c hbound Y s) (activeWNat f C c Y s)) /
      (frameworkModulus (activeD f Y) : ℝ)

theorem eventually_active_mean_remainder_entropy_bounds {f : ℕ → ℤ} {C c : ℝ}
    (hC : 0 ≤ C) (hc : 0 < c)
    (hbound : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C)
    (hdiv : LambertDigits.Pisot.Geometry.ActivePrimeDivergence f) :
    ∀ᶠ Y : ℝ in atTop, 0 ≤ activeMeanRemainderEntropy f C c hbound Y ∧
      activeMeanRemainderEntropy f C c hbound Y ≤
        ((activeShifts f c Y).card : ℝ) * LambertDigits.Arithmetic.Model.divisorDensity (activeD f Y) *
          (Real.logb 2 (1 + activeRemainderBudget f C Y) + 3) := by
  filter_upwards [eventually_active_model hc hbound hdiv,
    eventually_four_active_modulus_le hdiv, eventually_active_remainder_mean hC hc hbound hdiv]
    with Y hK hsize hmean
  have hQN : (frameworkModulus (activeD f Y) : ℝ) ≤ activeN f Y := by
    linarith [Nat.cast_nonneg (α := ℝ) (frameworkModulus (activeD f Y))]
  have hS (s : Fin (frameworkModulus (activeD f Y))) :
      (probe (activeN f Y) (frameworkModulus (activeD f Y)) s).Nonempty :=
    initial_class_nonempty_sharp (activeN f Y) (frameworkModulus (activeD f Y)) s.val
      (framework_modulus_pos _) hQN
  unfold activeMeanRemainderEntropy
  simp_rw [active_w_nat_entropy_eq hbound _ (hK _) (hS _)]
  refine ⟨div_nonneg (sum_nonneg (fun s _ => LambertDigits.Averages.Sample.H_nonneg _ _))
    (Nat.cast_nonneg _), active_remainder_record_averaged_budget hS hmean⟩

theorem active_mean_remainder_entropy_tendsto {f : ℕ → ℤ} {C c : ℝ}
    (hC : 0 ≤ C) (hc : 0 < c)
    (hbound : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C)
    (hdiv : LambertDigits.Pisot.Geometry.ActivePrimeDivergence f) :
    Tendsto (fun Y => activeMeanRemainderEntropy f C c hbound Y /
      (((dilations (activeD f Y)).card : ℝ) * (activeEll f Y : ℝ))) atTop (𝓝 0) := by
  apply squeeze_zero' _ _ (active_remainder_budget_normalized_tendsto hC hc hdiv)
  · filter_upwards [eventually_active_mean_remainder_entropy_bounds hC hc hbound hdiv] with Y hY
    exact div_nonneg hY.1 (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  · filter_upwards [eventually_active_mean_remainder_entropy_bounds hC hc hbound hdiv] with Y hY
    exact div_le_div_of_nonneg_right hY.2 (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

#print axioms active_w_nat_entropy_eq
#print axioms active_mean_remainder_entropy_tendsto

end LambertDigits.Pisot.Transfer
