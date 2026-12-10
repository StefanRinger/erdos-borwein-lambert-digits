import LambertDigits.Foundations.Canonical.Foundations_Entropy.ExampleScalesAssembly

/-! # Section: the actual candidates in the Poisson atom bound

The coefficients read exactly the offsets of the arithmetic rows. The
candidate set, its injective offsets, and all retained positions are
obtained from the first rough positions in the complete blocks. The
remainder appears only as an arbitrary fixed translation; independence
from the remainder is not assumed anywhere.
-/

noncomputable section
open Finset Real Filter LambertDigits.Foundations.Entropy
open scoped Classical Topology

namespace LambertDigits.Examples.Poisson.Poisson

set_option backward.isDefEq.respectTransparency false

/-- A joint model marginal transports every atom bound to the
actual coupling. The remaining source coordinates are arbitrary. -/
theorem atom_bound_source_law {Ω I A E : Type*}
    (p : Ω → ℝ) (hs : Summable p) (Z : Ω → I) (q : I → ℝ)
    (hZ : LambertDigits.Digits.Foundation.EntropyTransfer.weightedPushforward p Z = q)
    (X : I → A) (η : I → E) (G : E → ℝ)
    (hatom : ∀ a e,
      (∑' z, if X z = a ∧ η z = e then q z else 0) ≤
        (∑' z, if η z = e then q z else 0) * (2 : ℝ) ^ (-G e)) :
    ∀ a e,
      (∑' ω, if X (Z ω) = a ∧ η (Z ω) = e then p ω else 0) ≤
        (∑' ω, if η (Z ω) = e then p ω else 0) * (2 : ℝ) ^ (-G e) := by
  intro a e
  have hjoint := LambertDigits.Digits.Foundation.EntropyTransfer.weightedEventMass_pushforward hs Z
    {z | X z = a ∧ η z = e}
  have hrecord := LambertDigits.Digits.Foundation.EntropyTransfer.weightedEventMass_pushforward hs Z
    {z | η z = e}
  rw [hZ] at hjoint hrecord
  simp only [LambertDigits.Digits.Foundation.EntropyTransfer.weightedEventMass, Set.indicator,
    Set.mem_preimage, Set.mem_setOf_eq] at hjoint hrecord
  rw [← hjoint, ← hrecord]
  exact hatom a e

/-- Lossless record encoding, including every natural-number code
outside the image. Both event masses vanish for these codes. -/
theorem atom_bound_recordcode {Ω A E J : Type*}
    (p : Ω → ℝ) (X : Ω → A) (η : Ω → E)
    (code : E → J) (decode : J → E) (hdecode : Function.LeftInverse decode code)
    (G : E → ℝ)
    (hatom : ∀ a e,
      (∑' ω, if X ω = a ∧ η ω = e then p ω else 0) ≤
        (∑' ω, if η ω = e then p ω else 0) * (2 : ℝ) ^ (-G e)) :
    ∀ a j,
      (∑' ω, if X ω = a ∧ code (η ω) = j then p ω else 0) ≤
        (∑' ω, if code (η ω) = j then p ω else 0) *
          (2 : ℝ) ^ (-G (decode j)) := by
  intro a j
  by_cases hj : ∃ e, code e = j
  · obtain ⟨e, rfl⟩ := hj
    simpa only [hdecode e, hdecode.injective.eq_iff] using hatom a e
  · have hn (ω : Ω) : code (η ω) ≠ j := fun h => hj ⟨η ω, h⟩
    simp only [hn, and_false, if_false, tsum_zero, zero_mul, le_refl]

/-- The actual reading matrix of the truncated rows. -/
def readCoeff (D L C s : ℕ) (d : ↥(dilations D)) (i : Fin C) : ℝ :=
  candidatesReadCoeff binaryWeight L d.val s i.val

/-- Every row offset actually read belongs to the model alphabet.
No candidate or roughness assumption is needed here. -/
theorem read_offset_lt {D L C s : ℕ} (hC : D * (L + 1) ≤ C)
    (d : ↥(dilations D)) {j : ℕ} (hj : j ≤ L) :
    candidatesOffset d.val s j < C := by
  have hd := mem_Ioc.mp d.property
  have hd0 : 0 < d.val := by omega
  exact (candidates_offset_lt hd0 s j).trans_le
    ((Nat.mul_le_mul hd.2 (by omega)).trans hC)

/-- The matrix sum is exactly the direct row sum at its original
offsets, including positions read more than once. -/
theorem read_coeff_sum {D L C s : ℕ} (hC0 : 0 < C)
    (hC : D * (L + 1) ≤ C) (d : ↥(dilations D)) (z : Fin C → ℕ) :
    (∑ i, readCoeff D L C s d i * (z i : ℝ)) =
      ∑ j ∈ Ioc 0 L, binaryWeight j *
        (z (candidatesOffsetFin hC0 s (d, j)) : ℝ) := by
  unfold readCoeff candidatesReadCoeff
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro j hj
  have hjL := (mem_Ioc.mp hj).2
  have hoff : candidatesOffset d.val s j < C := read_offset_lt hC d hjL
  have hv : (candidatesOffsetFin hC0 s (d, j)).val = candidatesOffset d.val s j := by
    simp only [candidatesOffsetFin, dif_pos hoff]
  rw [Finset.sum_eq_single (candidatesOffsetFin hC0 s (d, j))]
  · rw [hv, if_pos rfl]
  · intro i _ hne
    have hne' : candidatesOffset d.val s j ≠ i.val := by
      intro heq
      apply hne
      apply Fin.ext
      exact heq.symm.trans hv.symm
    rw [if_neg hne', zero_mul]
  · intro hnot
    exact False.elim (hnot (mem_univ _))

/-- The joint count is the number of original candidates;
no row and no repeatedly read offset is counted twice. -/
theorem candidates_mean {D H0 k L0 B ell C : ℕ}
    (hL : 0 < L0) (hfit : H0 + B * (k + L0) + L0 ≤ ell)
    (hC0 : 0 < C) (hC : D * (ell + 1) ≤ C) :
    ((dilations D).card : ℝ) * (B : ℝ) *
        (1 - 1 / ((L0 : ℝ) * Roughness.rho (frameworkPrimes D))) ≤
      (∑ s : Fin (frameworkModulus D),
        ((candidatesModelField (D := D) hC0 H0 k L0 B s.val).card : ℝ)) /
        (frameworkModulus D : ℝ) := by
  simp_rw [candidates_model_field_card hL hfit hC0 hC]
  rw [Fin.sum_univ_eq_sum_range
    (fun s : ℕ => ((candidatesField D H0 k L0 B s).card : ℝ))]
  exact candidates_field_expectation D H0 k B hL

/-- At an actual candidate, the reading matrix is exactly the
binary coefficient of that candidate's own row and is zero otherwise. -/
theorem read_coeff_candidate {D H0 k L0 B ell C L s : ℕ}
    (hL : 0 < L0) (hfit : H0 + B * (k + L0) + L0 ≤ ell)
    (hC0 : 0 < C) (hC : D * (ell + 1) ≤ C)
    (hH0 : 0 < H0) (hell : ell ≤ L)
    (d e : ↥(dilations D)) (j : ℕ)
    (hj : (e, j) ∈ candidatesRowsField D H0 k L0 B s) :
    readCoeff D L C s d (candidatesOffsetFin hC0 s (e, j)) =
      if e = d then binaryWeight j else 0 := by
  have hj' := mem_candidates_rows_field.mp hj
  have hpos := candidates_field_positions hL hfit hj'
  have hd : LambertDigits.Digits.Foundation.Pivot.InOctave D d.val := by
    have hmem := mem_Ioc.mp d.property
    exact ⟨by omega, hmem.2⟩
  unfold readCoeff
  rw [candidates_offset_fin_value hL hfit hC0 hC hj]
  rw [candidates_read_coeff_at_candidate binaryWeight hj' hd (by omega) (by omega)]
  by_cases hed : e = d
  · subst e
    simp
  · have hv : e.val ≠ d.val := fun h => hed (Subtype.ext h)
    simp only [hv, hed, if_false]

/-- Complete atom bound for the literal candidates and reading
coefficients. The index bijection is an established result of the construction. -/
theorem candidates_word_atom {D H0 k L0 B ell C L s : ℕ} {W : Type}
    (hL : 0 < L0) (hfit : H0 + B * (k + L0) + L0 ≤ ell)
    (hC0 : 0 < C) (hC : D * (ell + 1) ≤ C)
    (hH0 : 0 < H0) (hell : 1 ≤ ell) (hread : ell ≤ L)
    {μ ν : ℝ} (hμ : 1 ≤ μ) (hν : 2 ≤ ν)
    (hnum : binaryWeight L0 + 2 * (2 * ν * sqrt μ) * binaryWeight k < 1)
    (hsize : 2 * (2 * ν * sqrt μ) * binaryWeight H0 < 1 / 2)
    (V : W → ↥(dilations D) → ℝ) (w : W)
    (x : ↥(dilations D) → ℕ) (e : Fin C → Option ℕ) :
    LambertDigits.Digits.Foundation.EntropyTransfer.weightedEventMass
      (poissonReferenceProduct (I := Fin C) μ (by linarith)).mass
      {z | linearPoissonWords ell V (readCoeff D L C s) w z = x ∧
        poissonCoarseRecord μ ν (candidatesModelField (D := D) hC0 H0 k L0 B s) z = e} ≤
    LambertDigits.Digits.Foundation.EntropyTransfer.weightedEventMass
      (poissonReferenceProduct (I := Fin C) μ (by linarith)).mass
      {z | poissonCoarseRecord μ ν
        (candidatesModelField (D := D) hC0 H0 k L0 B s) z = e} *
      (2 : ℝ) ^ (-poissonRecordGain μ e) := by
  let P := candidatesRowsField D H0 k L0 B s
  let offset := candidatesOffsetFin (D := D) hC0 s
  let K := candidatesModelField (D := D) hC0 H0 k L0 B s
  by_cases he : poissonCoarseRecordAdmissible μ ν K e
  · let js := retainedRowsList P offset e
    have hoffset : Set.InjOn offset (↑P : Set (↥(dilations D) × ℕ)) :=
      candidates_offset_fin_inj_on hL hfit hC0 hC
    have hnone : ∀ i, e i = none → i ∈ P.image offset :=
      fun i hi => poisson_coarse_record_none_mem K e he i hi
    have hlist : ∀ d j, j ∈ js d ↔ (d, j) ∈ P ∧ e (offset (d, j)) = none :=
      mem_retained_rows_list P offset e
    have hnodup : ∀ d, (js d).Nodup := retained_rows_list_nodup P offset e
    let κ := poissonPivotIndexEquiv P offset hoffset e hnone js hlist hnodup
    have hc : ∀ d d' (i : Fin (js d').length),
        readCoeff D L C s d (κ.symm ⟨d', i⟩).1 =
          if d' = d then binaryWeight ((js d').get i) else 0 := by
      intro d d' i
      change readCoeff D L C s d (offset (d', (js d').get i)) = _
      exact read_coeff_candidate hL hfit hC0 hC hH0 hread d d' _
        ((hlist d' _).mp (List.get_mem _ _)).1
    have hsep : ∀ d, (js d).Pairwise (fun j t => j + k < t) := by
      intro d
      apply retained_rows_list_distance P offset e k
      intro d' j t hj ht hjt
      exact candidates_field_distance hL (mem_candidates_rows_field.mp hj)
        (mem_candidates_rows_field.mp ht) hjt
    have hpos : ∀ d j, j ∈ js d → H0 ≤ j ∧ j + L0 ≤ ell := by
      intro d j hj
      exact candidates_field_positions hL hfit
        (mem_candidates_rows_field.mp ((hlist d j).mp hj).1)
    exact poisson_linear_word_atom hμ hν K V (readCoeff D L C s) w x e js κ hc hell
      hsep (fun d j hj => (hpos d j hj).1) (fun d j hj => (hpos d j hj).2) hnum hsize
  · exact poisson_coarse_record_atom_inadmissible (by linarith) K
      (linearPoissonWords ell V (readCoeff D L C s)) w x e
      ((2 : ℝ) ^ (-poissonRecordGain μ e)) he

/-- The same atom gain for the canonical digit tuples of the model rows. -/
theorem candidates_digit_atom {D H0 k L0 B ell C L s : ℕ} {W : Type}
    (hL : 0 < L0) (hfit : H0 + B * (k + L0) + L0 ≤ ell)
    (hC0 : 0 < C) (hC : D * (ell + 1) ≤ C)
    (hH0 : 0 < H0) (hell : 1 ≤ ell) (hread : ell ≤ L)
    {μ ν : ℝ} (hμ : 1 ≤ μ) (hν : 2 ≤ ν)
    (hnum : binaryWeight L0 + 2 * (2 * ν * sqrt μ) * binaryWeight k < 1)
    (hsize : 2 * (2 * ν * sqrt μ) * binaryWeight H0 < 1 / 2)
    (V : W → ↥(dilations D) → ℝ) (w : W)
    (x : ↥(dilations D) → Fin ell → ℕ) (e : Fin C → Option ℕ) :
    imageMass (poissonReferenceProduct (I := Fin C) μ (by linarith)).mass
      (fun z => ((fun d => modelDigitsName 2 ell
        (V w d + ∑ i, readCoeff D L C s d i * (z i : ℝ))),
        poissonCoarseRecord μ ν (candidatesModelField (D := D) hC0 H0 k L0 B s) z)) (x, e) ≤
    LambertDigits.Digits.Foundation.EntropyTransfer.weightedEventMass
      (poissonReferenceProduct (I := Fin C) μ (by linarith)).mass
      {z | poissonCoarseRecord μ ν
        (candidatesModelField (D := D) hC0 H0 k L0 B s) z = e} *
      (2 : ℝ) ^ (-poissonRecordGain μ e) := by
  let p := (poissonReferenceProduct (I := Fin C) μ (by linarith)).mass
  let K := candidatesModelField (D := D) hC0 H0 k L0 B s
  let U := fun z : Fin C → ℕ => fun d : ↥(dilations D) =>
    V w d + ∑ i, readCoeff D L C s d i * (z i : ℝ)
  let η := poissonCoarseRecord μ ν K
  let bound := fun e : Fin C → Option ℕ =>
    LambertDigits.Digits.Foundation.EntropyTransfer.weightedEventMass p {z | η z = e} *
      (2 : ℝ) ^ (-poissonRecordGain μ e)
  have hb : ∀ e, 0 ≤ bound e := by
    intro e
    exact mul_nonneg (LambertDigits.Digits.Foundation.EntropyTransfer.weightedEventMass_nonneg
      (poissonReferenceProduct (I := Fin C) μ (by linarith)).nonneg _) (by positivity)
  apply model_digits_atom_from_code (by norm_num : 0 < (2 : ℕ)) ell p U η bound hb
  intro c e
  have h := candidates_word_atom (s := s) hL hfit hC0 hC hH0 hell hread
    hμ hν hnum hsize V w c e
  have hwords : linearPoissonWords ell V (readCoeff D L C s) w =
      (fun z d => modelWordCode 2 ell (U z d)) := by
    funext z d
    simp only [linearPoissonWords, binaryModelWord, modelWordCode, U, Nat.cast_ofNat]
  rw [hwords] at h
  simpa only [imageMass, Prod.mk.injEq, LambertDigits.Digits.Foundation.EntropyTransfer.weightedEventMass,
    Set.indicator, Set.mem_setOf_eq, p, U, η, K, bound] using h

#print axioms candidates_mean
#print axioms atom_bound_source_law
#print axioms atom_bound_recordcode
#print axioms read_offset_lt
#print axioms read_coeff_sum
#print axioms read_coeff_candidate
#print axioms candidates_word_atom
#print axioms candidates_digit_atom

set_option pp.proofs false in
#print read_coeff_sum
set_option pp.proofs false in
#print atom_bound_recordcode

end LambertDigits.Examples.Poisson.Poisson
