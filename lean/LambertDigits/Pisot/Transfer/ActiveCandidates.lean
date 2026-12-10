import LambertDigits.Pisot.Transfer.ActiveStructure
import LambertDigits.Pisot.Transfer.ActivePivotRates
import LambertDigits.Pisot.Transfer.ActiveRemainderScale

/-! # The actual rough candidates in the torus window truncated on both sides -/

noncomputable section
open Finset Filter LambertDigits.Foundations.Entropy
open scoped BigOperators Classical Topology

namespace LambertDigits.Pisot.Transfer

def activeBlockCount (f : ℕ → ℤ) (C : ℝ) (hC : 1 ≤ C) (β Y : ℝ) : ℕ :=
  (activeEll f Y - 2 * activeK f C hC β Y) /
    (activeK f C hC β Y + activeL0 f Y)

def activeCandidates (f : ℕ → ℤ) (C : ℝ) (hC : 1 ≤ C) (β Y : ℝ)
    (s : Fin (frameworkModulus (activeD f Y))) :
    Finset (↥(dilations (activeD f Y)) × ℕ) :=
  candidatesRowsField (activeD f Y) (activeK f C hC β Y) (activeK f C hC β Y)
    (activeL0 f Y) (activeBlockCount f C hC β Y) s.val

theorem active_block_count_fits (f : ℕ → ℤ) (C : ℝ) (hC : 1 ≤ C) (β Y : ℝ)
    (hfit : 2 * activeK f C hC β Y ≤ activeEll f Y) :
    activeK f C hC β Y + activeBlockCount f C hC β Y *
        (activeK f C hC β Y + activeL0 f Y) + activeL0 f Y ≤
      activeEll f Y - activeK f C hC β Y + activeL0 f Y := by
  have hh := Nat.div_mul_le_self (activeEll f Y - 2 * activeK f C hC β Y)
    (activeK f C hC β Y + activeL0 f Y)
  change activeBlockCount f C hC β Y * _ ≤ _ at hh
  omega

theorem active_candidates_positions {f : ℕ → ℤ} {C β Y : ℝ} {hC : 1 ≤ C}
    {s : Fin (frameworkModulus (activeD f Y))}
    (hL : 0 < activeL0 f Y) (hfit : 2 * activeK f C hC β Y ≤ activeEll f Y)
    {dj : ↥(dilations (activeD f Y)) × ℕ} (hj : dj ∈ activeCandidates f C hC β Y s) :
    activeK f C hC β Y ≤ dj.2 ∧ dj.2 + activeK f C hC β Y ≤ activeEll f Y := by
  have hh := candidates_field_positions hL (active_block_count_fits f C hC β Y hfit)
    (mem_candidates_rows_field.mp hj)
  omega

theorem active_candidates_distance {f : ℕ → ℤ} {C β Y : ℝ} {hC : 1 ≤ C}
    {s : Fin (frameworkModulus (activeD f Y))} (hL : 0 < activeL0 f Y)
    {d : ↥(dilations (activeD f Y))} {j t : ℕ}
    (hj : (d,j) ∈ activeCandidates f C hC β Y s)
    (ht : (d,t) ∈ activeCandidates f C hC β Y s) (hjt : j < t) :
    j + activeK f C hC β Y < t :=
  candidates_field_distance hL (mem_candidates_rows_field.mp hj)
    (mem_candidates_rows_field.mp ht) hjt

theorem active_rows_offset_nat {d : ℕ} (hd : 0 < d) (s j : ℕ) :
    activeRowsOffset d s (j : ℤ) = (candidatesOffset d s j : ℤ) := by
  rw [candidates_offset_step hd s j]
  simp only [activeRowsOffset, Nat.cast_add, Nat.cast_mul]

/-- Unsharedness also excludes negative positions in every other row. -/
theorem candidates_offset_unique_against_signed_row {D H0 k L0 B s e j d : ℕ}
    (hj : (e,j) ∈ candidatesField D H0 k L0 B s)
    (hd : LambertDigits.Digits.Foundation.Pivot.InOctave D d) (u : ℤ)
    (heq : activeRowsOffset d s u = (candidatesOffset e s j : ℤ)) :
    e = d ∧ (j : ℤ) = u := by
  obtain ⟨he,hu⟩ := candidates_field_unpartitioned hj
  have he0 : 0 < e := by have := he.1; omega
  have hd0 : 0 < d := by have := hd.1; omega
  have hsource := active_rows_offset_source_identity hd0 hd.2
    (Nat.ModEq.refl s : Nat.ModEq (frameworkModulus D) s s) u
  rw [heq] at hsource
  have headd : (s : ℤ) + (candidatesOffset e s j : ℤ) =
      (candidatesSite e s j : ℤ) := by exact_mod_cast candidates_offset_add he0 s j
  rw [headd] at hsource
  have hed : e = d := by
    by_contra hne
    apply hu d hd (fun hde => hne hde.symm)
    have hdz : (d : ℤ) ∣ (candidatesSite e s j : ℤ) := by
      rw [hsource]
      exact dvd_mul_right _ _
    exact_mod_cast hdz
  subst d
  refine ⟨rfl, ?_⟩
  have hnat := active_rows_offset_nat he0 s j
  rw [← hnat] at heq
  have heR : (e : ℤ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt he0
  have hmul : (e : ℤ) * u = (e : ℤ) * (j : ℤ) := by
    dsimp only [activeRowsOffset] at heq
    omega
  exact (mul_left_cancel₀ heR hmul).symm

/-- One total original signed coordinate map; the fallback is never used on P. -/
def activeCandidatesOffset (f : ℕ → ℤ) (c Y : ℝ)
    (s : Fin (frameworkModulus (activeD f Y)))
    (dj : ↥(dilations (activeD f Y)) × ℕ) : ↥(activeShifts f c Y) :=
  if h : activeRowsOffset dj.1.val s.val (dj.2 : ℤ) ∈ activeShifts f c Y then
    ⟨activeRowsOffset dj.1.val s.val (dj.2 : ℤ), h⟩
  else ⟨0, active_shifts_zero_mem f c Y⟩

theorem active_candidates_offset_value {f : ℕ → ℤ} {C c β Y : ℝ} {hC : 1 ≤ C}
    {s : Fin (frameworkModulus (activeD f Y))}
    (hL : 0 < activeL0 f Y) (hfit : 2 * activeK f C hC β Y ≤ activeEll f Y)
    {dj : ↥(dilations (activeD f Y)) × ℕ} (hj : dj ∈ activeCandidates f C hC β Y s) :
    (activeCandidatesOffset f c Y s dj).val = activeRowsOffset dj.1.val s.val (dj.2 : ℤ) := by
  have hpos := active_candidates_positions hL hfit hj
  have hmem := active_rows_offset_mem (s := s.val) (dilatation_pos dj.1.property)
    (dilatation_le dj.1.property) (dj.2 : ℤ)
    (by have := Int.natCast_nonneg dj.2; have := Int.natCast_nonneg (activeH f c Y); omega)
    (by exact_mod_cast (show dj.2 ≤ activeEll f Y + activeH f c Y by omega))
  simp only [activeCandidatesOffset, dif_pos hmem]

theorem active_candidates_offset_unique {f : ℕ → ℤ} {C c β Y : ℝ} {hC : 1 ≤ C}
    {s : Fin (frameworkModulus (activeD f Y))}
    (hL : 0 < activeL0 f Y) (hfit : 2 * activeK f C hC β Y ≤ activeEll f Y)
    {ej : ↥(dilations (activeD f Y)) × ℕ} (hj : ej ∈ activeCandidates f C hC β Y s)
    (d : ↥(dilations (activeD f Y))) (u : ℤ)
    (heq : activeRowsOffset d.val s.val u = (activeCandidatesOffset f c Y s ej).val) :
    ej.1 = d ∧ (ej.2 : ℤ) = u := by
  rw [active_candidates_offset_value hL hfit hj,
    active_rows_offset_nat (dilatation_pos ej.1.property)] at heq
  have hh := candidates_offset_unique_against_signed_row
    (mem_candidates_rows_field.mp hj) (show LambertDigits.Digits.Foundation.Pivot.InOctave (activeD f Y) d.val from
      ⟨by have := (mem_Ioc.mp d.property).1; omega, dilatation_le d.property⟩) u heq
  exact ⟨Subtype.ext hh.1, hh.2⟩

theorem active_candidates_offset_inj_on {f : ℕ → ℤ} {C c β Y : ℝ} {hC : 1 ≤ C}
    {s : Fin (frameworkModulus (activeD f Y))}
    (hL : 0 < activeL0 f Y) (hfit : 2 * activeK f C hC β Y ≤ activeEll f Y) :
    Set.InjOn (activeCandidatesOffset f c Y s) (activeCandidates f C hC β Y s) := by
  intro a ha b hb hab
  have hh := congrArg Subtype.val hab
  rw [active_candidates_offset_value hL hfit ha] at hh
  have hu := active_candidates_offset_unique hL hfit hb a.1 (a.2 : ℤ) hh
  apply Prod.ext
  · exact hu.1.symm
  · exact_mod_cast hu.2.symm

theorem active_candidates_expectation {f : ℕ → ℤ} {C β Y : ℝ} {hC : 1 ≤ C}
    (hL : 0 < activeL0 f Y) :
    ((dilations (activeD f Y)).card : ℝ) * (activeBlockCount f C hC β Y : ℝ) *
      (1 - 1 / ((activeL0 f Y : ℝ) * Roughness.rho (frameworkPrimes (activeD f Y)))) ≤
    (∑ s : Fin (frameworkModulus (activeD f Y)),
      ((activeCandidates f C hC β Y s).card : ℝ)) / (frameworkModulus (activeD f Y) : ℝ) := by
  have hh := candidates_offsets_expectation (activeD f Y) (activeK f C hC β Y)
    (activeK f C hC β Y) (activeBlockCount f C hC β Y) hL
  simpa only [activeCandidates, candidates_rows_field_card, candidates_offsets_card] using hh

#print axioms candidates_offset_unique_against_signed_row
#print axioms active_candidates_offset_inj_on
#print axioms active_candidates_expectation

end LambertDigits.Pisot.Transfer
