import LambertDigits.Primes.Shifted.Definitions
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Squaring shells for logarithmic divisor rates

`lem:ew`: the natural cutoffs `Y^(2^i)` give a genuinely disjoint
cover and a geometric sum in their logarithms.
-/

noncomputable section
open Finset Real
open scoped Classical

namespace LambertDigits.Primes.Shifted

/-- The natural squaring cutoffs for `lem:ew`.
-/
def logShell (Y i : ℕ) : ℕ := Y ^ (2 ^ i)

@[simp] theorem logShell_zero (Y : ℕ) : logShell Y 0 = Y := by simp [logShell]

theorem logShell_succ (Y i : ℕ) : logShell Y (i + 1) = logShell Y i ^ 2 := by
  simp only [logShell, pow_succ, pow_mul]

theorem logShell_ge {Y : ℕ} (hY : 1 ≤ Y) (i : ℕ) : Y ≤ logShell Y i :=
  Nat.le_pow (by positivity)

theorem index_lt_logShell {Y : ℕ} (hY : 2 ≤ Y) (i : ℕ) : i < logShell Y i := by
  induction i with
  | zero => simpa using (lt_of_lt_of_le (by decide : 0 < 2) hY)
  | succ i ih =>
    rw [logShell_succ]
    have hb : 2 ≤ logShell Y i := hY.trans (logShell_ge (by omega) i)
    nlinarith

/-- `lem:ew`: every index above the initial cutoff lies in a squaring shell.
-/
theorem exists_logShell_index {Y a : ℕ} (hY : 2 ≤ Y) (ha : Y < a) :
    ∃ i : ℕ, logShell Y i < a ∧ a ≤ logShell Y (i + 1) := by
  have hex : ∃ i : ℕ, a ≤ logShell Y (i + 1) :=
    ⟨a, (Nat.le_succ a).trans (index_lt_logShell hY (a + 1)).le⟩
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  cases hi : Nat.find hex with
  | zero => simpa using ha
  | succ i =>
    have hh := Nat.find_min hex (show i < Nat.find hex by omega)
    simpa only [hi] using lt_of_not_ge hh

/-- The logarithms of the shell cutoffs double exactly. -/
theorem log_logShell (Y i : ℕ) :
    Real.log (logShell Y i : ℝ) = (2 : ℝ) ^ i * Real.log (Y : ℝ) := by
  simp [logShell, Real.log_pow]

/-- `lem:ew`: logarithmic power decay becomes geometric across the shells.
-/
theorem logShell_rpow {Y : ℕ} (hY : 2 ≤ Y) (i : ℕ) (δ : ℝ) :
    (Real.log (logShell Y i : ℝ)) ^ (-δ) =
      (Real.log (Y : ℝ)) ^ (-δ) * ((2 : ℝ) ^ (-δ)) ^ i := by
  rw [log_logShell, Real.mul_rpow (by positivity) (Real.log_nonneg (by exact_mod_cast (show 1 ≤ Y by omega))),
    ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm (i : ℝ) (-δ),
    Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
  ring

/-- Finite counting by a countable cover; every event is an actual finite set. -/
theorem card_le_tsum_of_cover {α : Type*} [DecidableEq α] (s : Finset α)
    (E : ℕ → Finset α) (hcover : ∀ a ∈ s, ∃ i, a ∈ E i)
    (hE : Summable (fun i => ((E i).card : ℝ))) :
    (s.card : ℝ) ≤ ∑' i : ℕ, ((E i).card : ℝ) := by
  let k : α → ℕ := fun a => if ha : a ∈ s then Nat.find (hcover a ha) else 0
  let J : Finset ℕ := s.image k
  have hsub : s ⊆ J.biUnion E := by
    intro a ha
    apply mem_biUnion.mpr
    refine ⟨k a, mem_image.mpr ⟨a, ha, rfl⟩, ?_⟩
    simp only [k, dif_pos ha]
    exact Nat.find_spec (hcover a ha)
  have hc : s.card ≤ ∑ i ∈ J, (E i).card :=
    (card_le_card hsub).trans (card_biUnion_le)
  calc
    (s.card : ℝ) ≤ ∑ i ∈ J, ((E i).card : ℝ) := by exact_mod_cast hc
    _ ≤ _ := hE.sum_le_tsum J (fun i hi => Nat.cast_nonneg _)

end LambertDigits.Primes.Shifted

#print axioms LambertDigits.Primes.Shifted.exists_logShell_index
#print axioms LambertDigits.Primes.Shifted.logShell_rpow
#print axioms LambertDigits.Primes.Shifted.card_le_tsum_of_cover
