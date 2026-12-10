import LambertDigits.NumberFields.Galois.TruncatedPeriods
import LambertDigits.NumberFields.Galois.ResonanceCompletion
import LambertDigits.Resonance.ZeroBlocks.SupportDensityLimit

/-! # The actual CAP mark densities as a finite residue-class sum -/

noncomputable section
open Finset Filter
open scoped BigOperators Topology Classical

namespace LambertDigits.NumberFields.Galois.PartiallyActiveData
variable {c t : ℕ} (d : PartiallyActiveData c t)

theorem local_height_correction_phase (r n : ℕ) :
    (d.localHeightCorrection n - (r : ℤ) * n) % t =
      ((d.exponent n : ℤ) - (r : ℤ) * n) % t := by
  simp [localHeightCorrection, Int.sub_emod, Int.mul_emod]

theorem markDensity_eq_periodic_sum (r L : ℕ) (hL : 0 < L) (htL : t ∣ L)
    (U δ : ℕ → ℤ) (hU : Function.Periodic U L) (hδ : Function.Periodic δ L)
    (hmarks : ∀ n : ℕ, 0 < n → U n = d.unitMark n ∧ δ n = d.localHeightCorrection n)
    (u φ : ℤ) :
    d.markDensity r u φ = (1 / (L : ℝ)) *
      ∑ ξ : Fin L, if U ξ.val = u ∧ (δ ξ.val - (r : ℤ) * ξ.val) % t = φ % t
        then (1 : ℝ) else 0 := by
  let P : ℕ → Prop := fun n => U n = u ∧ (δ n - (r : ℤ) * n) % t = φ % t
  have hper : ∀ n, P (n + L) ↔ P n := by
    intro n
    have hLt : (L : ℤ) % (t : ℤ) = 0 := Int.emod_eq_zero_of_dvd (by exact_mod_cast htL)
    simp only [P, hU n, hδ n, Nat.cast_add, Int.sub_emod, Int.mul_emod, Int.add_emod,
      hLt, mul_zero, add_zero, Int.emod_emod]
  have heq (N : ℕ) : LambertDigits.Resonance.ZeroBlocks.supportProportion (fun n =>
      if d.unitMark n = u ∧ ((d.exponent n : ℤ) - (r : ℤ) * n) % t = φ % t then 1 else 0) N =
      LambertDigits.Resonance.ZeroBlocks.predicateProportion P N := by
    unfold LambertDigits.Resonance.ZeroBlocks.supportProportion LambertDigits.Resonance.ZeroBlocks.predicateProportion
    congr 3
    ext n
    by_cases hn : n ∈ Ioc 0 N
    · obtain ⟨hUn, hδn⟩ := hmarks n (mem_Ioc.mp hn).1
      simp [hn, P, hUn, hδn, d.local_height_correction_phase]
    · simp [hn]
  have hlim := LambertDigits.Resonance.ZeroBlocks.predicateProportion_tendsto_of_periodic P hL hper
  have hd := LambertDigits.Resonance.ZeroBlocks.supportDensity_eq_of_tendsto
    (hlim.congr' (Eventually.of_forall (fun N => (heq N).symm)))
  change d.markDensity r u φ = _ at hd
  rw [hd, LambertDigits.Resonance.ZeroBlocks.predicateResidueDensity_eq_average]
  unfold LambertDigits.Arithmetic.Model.residueAverage
  have hf := Fin.sum_univ_eq_sum_range (f := fun n : ℕ => if P n then (1 : ℝ) else 0) L
  dsimp only [P] at hf ⊢
  rw [hf, div_eq_mul_inv, one_div, mul_comm]
  congr 1
  apply sum_congr rfl
  intro n hn
  split_ifs <;> rfl

theorem cut_markDensity_eq_periodic_sum (sites : Finset ℕ)
    (hprime : ∀ p ∈ sites, Nat.Prime p) (k : ℕ) (hk : 1 ≤ k)
    (r L : ℕ) (hL : 0 < L) (hperiod : d.cutPeriod sites k ∣ L) (u φ : ℤ) :
    (d.cut sites k hk).markDensity r u φ = (1 / (L : ℝ)) *
      ∑ ξ : Fin L, if d.periodicCutUnit sites k hk ξ.val = u ∧
        (d.periodicCutCorrection sites k hk ξ.val - (r : ℤ) * ξ.val) % t = φ % t
        then (1 : ℝ) else 0 := by
  obtain ⟨a, ha⟩ := hperiod
  apply (d.cut sites k hk).markDensity_eq_periodic_sum r L hL
    ((d.t_dvd_cutPeriod sites k).trans ⟨a, ha⟩)
  · intro n
    simp [periodicCutUnit, cutRepresentative, ha, Nat.add_mod]
  · intro n
    simp [periodicCutCorrection, cutRepresentative, ha, Nat.add_mod]
  · intro n hn
    exact (d.periodicCut_marks_eq sites hprime k hk hn).symm

end LambertDigits.NumberFields.Galois.PartiallyActiveData

#print axioms LambertDigits.NumberFields.Galois.PartiallyActiveData.markDensity_eq_periodic_sum
#print axioms LambertDigits.NumberFields.Galois.PartiallyActiveData.cut_markDensity_eq_periodic_sum
