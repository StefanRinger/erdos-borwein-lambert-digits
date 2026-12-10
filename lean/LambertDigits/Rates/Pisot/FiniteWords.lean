import LambertDigits.Rates.Pisot.GappedBlocks

/-! Literal finite-alphabet laws of the actual greedy Pisot words. -/
noncomputable section
open Finset Set MeasureTheory LambertDigits.Pisot.Geometry LambertDigits.Pisot.Parry LambertDigits.Rates.Parry LambertDigits.Probability
open scoped Classical
namespace LambertDigits.Rates.Pisot
variable {β : ℝ}

abbrev FiniteGreedyWord (β : ℝ) (r : ℕ) := Fin r → Fin (⌊β⌋₊+1)

/-- The actual word, made total on the real line by reduction to its finite alphabet. -/
def finiteGreedyWord (β : ℝ) (r n : ℕ) (x : ℝ) : FiniteGreedyWord β r :=
  fun i => ⟨greedyDigit β x (n+i.val) % (⌊β⌋₊+1), Nat.mod_lt _ (Nat.zero_lt_succ _)⟩

theorem measurable_finiteGreedyWord (β : ℝ) (r n : ℕ) :
    Measurable (finiteGreedyWord β r n) := by
  apply Measurable.of_eval
  intro i
  exact (measurable_of_countable (fun k : ℕ =>
    (⟨k % (⌊β⌋₊+1), Nat.mod_lt _ (Nat.zero_lt_succ _)⟩ : Fin (⌊β⌋₊+1)))).comp
      (measurable_greedyDigit β (n+i.val))

theorem finiteGreedyWord_val {x : ℝ} (hβ : 0 ≤ β) (hx : x ∈ Ico (0:ℝ) 1)
    (r n : ℕ) (i : Fin r) :
    (finiteGreedyWord β r n x i).val = greedyWord β x r n i := by
  exact Nat.mod_eq_of_lt (Nat.lt_succ_of_le
    (greedyDigit_le_floor hβ ⟨hx.1,hx.2.le⟩ (n+i.val)))

theorem finiteGreedyWord_fiber_iff {x : ℝ} (hβ : 0 ≤ β)
    (hx : x ∈ Ico (0:ℝ) 1) (r n : ℕ) (w : FiniteGreedyWord β r) :
    finiteGreedyWord β r n x = w ↔ greedyWord β x r n = fun i => (w i).val := by
  constructor
  · intro h
    funext i
    rw [← finiteGreedyWord_val hβ hx r n i, h]
  · intro h
    funext i
    apply Fin.ext
    rw [finiteGreedyWord_val hβ hx r n i, h]

def parryWordLaw (hβ : IsPisot β) (r : ℕ) : Law (FiniteGreedyWord β r) := by
  letI : IsProbabilityMeasure (parryMeasure β) := parryMeasure_isProbabilityMeasure hβ.1
  exact finiteObservationLaw (parryMeasure β) (finiteGreedyWord β r 0)
    (fun w => measurableSet_eq_fun (measurable_finiteGreedyWord β r 0) measurable_const)

theorem parryWordLaw_mass (hβ : IsPisot β) (r : ℕ) (w : FiniteGreedyWord β r) :
    (parryWordLaw hβ r).mass w =
      (parryMeasure β).real (greedyCylinder β r (fun i => (w i).val)) := by
  apply measureReal_congr
  filter_upwards [ae_mem_unitInterval_parryMeasure β] with x hx
  apply propext
  change (finiteGreedyWord β r 0 x = w) ↔ (x ∈ Ico (0:ℝ) 1 ∧ _)
  rw [finiteGreedyWord_fiber_iff (le_trans zero_le_one hβ.1.le) hx, and_iff_right hx]

/-- Every actual admissible finite word satisfies the concrete Gibbs estimate. -/
theorem parryWordLaw_gibbs (hβ : IsPisot β) (r : ℕ) (w : FiniteGreedyWord β r)
    (hw : (greedyCylinder β r (fun i => (w i).val)).Nonempty) :
    gibbsConstant hβ/β^r ≤ (parryWordLaw hβ r).mass w := by
  rw [parryWordLaw_mass]
  exact parry_gibbs_lower hβ _ hw

#print axioms parryWordLaw_mass
end LambertDigits.Rates.Pisot
