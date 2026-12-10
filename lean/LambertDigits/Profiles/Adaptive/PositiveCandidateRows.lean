import LambertDigits.Profiles.Adaptive.PositiveCandidateOffsets
import Mathlib.Data.Finset.Sort

/-! Selective actual candidate row and retained-list identities. -/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace LambertDigits.Profiles.Adaptive.PositiveCandidates
open LambertDigits.Foundations.Entropy

/-- Paper: prop:positive (Proposition F.32), exact retained candidate rows and finite model coordinates.
-/
def candidateReadCoefficient (w : ℕ → ℝ) (L d s t : ℕ) : ℝ :=
  ∑ j ∈ Ioc 0 L, if candidateOffset d s j = t then w j else 0

/-- Paper: prop:positive (Proposition F.32), exact retained candidate rows and finite model coordinates.
-/
theorem candidateReadCoefficientAtCandidate {D H0 k L0 B s e j d L : ℕ}
    (w : ℕ → ℝ) (hj : (e,j) ∈ candidateField D H0 k L0 B s)
    (hd : LambertDigits.Digits.Foundation.Pivot.InOctave D d) (hj0 : 0 < j) (hjL : j ≤ L) :
    candidateReadCoefficient w L d s (candidateOffset e s j) =
      if e = d then w j else 0 := by
  unfold candidateReadCoefficient
  by_cases he : e = d
  · subst e
    rw [if_pos rfl]
    calc
      _ = if candidateOffset d s j = candidateOffset d s j then w j else 0 := by
        apply sum_eq_single j
        · intro u _ hu
          apply if_neg
          intro hoff
          have hpos := (candidateOffsetUniqueAgainstRow hj hd hoff).2
          exact hu hpos.symm
        · intro hnot
          exact False.elim (hnot (mem_Ioc.mpr ⟨hj0,hjL⟩))
      _ = w j := if_pos rfl
  · rw [if_neg he]
    apply sum_eq_zero
    intro u _
    apply if_neg
    intro hoff
    exact he (candidateOffsetUniqueAgainstRow hj hd hoff).1

/-- Paper: prop:positive (Proposition F.32), exact retained candidate rows and finite model coordinates.
-/
def candidateRowField (D H0 k L0 B s : ℕ) :
    Finset ((↥(dilations D)) × ℕ) :=
  (candidateField D H0 k L0 B s).attach.image fun dj =>
    (⟨dj.val.1,(memCandidateField.mp dj.property).1⟩,dj.val.2)

/-- Paper: prop:positive (Proposition F.32), exact retained candidate rows and finite model coordinates.
-/
theorem memCandidateRowField {D H0 k L0 B s j : ℕ} {d : ↥(dilations D)} :
    (d,j) ∈ candidateRowField D H0 k L0 B s ↔
      (d.val,j) ∈ candidateField D H0 k L0 B s := by
  constructor
  · intro h
    obtain ⟨a,_,ha⟩ := mem_image.mp h
    have he := congrArg (fun dj : (↥(dilations D)) × ℕ => (dj.1.val,dj.2)) ha
    exact he ▸ a.property
  · intro h
    refine mem_image.mpr ⟨⟨(d.val,j),h⟩,mem_attach _ _,?_⟩
    apply Prod.ext
    · apply Subtype.ext
      rfl
    · rfl

/-- Paper: prop:positive (Proposition F.32), exact retained candidate rows and finite model coordinates.
-/
theorem candidateRowsForgetInjective (D : ℕ) :
    Function.Injective (fun dj : (↥(dilations D)) × ℕ => (dj.1.val,dj.2)) := by
  intro a b h
  apply Prod.ext
  · apply Subtype.ext
    exact congrArg Prod.fst h
  · exact congrArg (fun p : ℕ × ℕ => p.2) h

/-- Paper: prop:positive (Proposition F.32), exact retained candidate rows and finite model coordinates.
-/
theorem candidateRowFieldCard (D H0 k L0 B s : ℕ) :
    (candidateRowField D H0 k L0 B s).card =
      (candidateField D H0 k L0 B s).card := by
  have he : (candidateRowField D H0 k L0 B s).image
      (fun dj : (↥(dilations D)) × ℕ => (dj.1.val,dj.2)) =
      candidateField D H0 k L0 B s := by
    ext dj
    constructor
    · intro h
      obtain ⟨a,ha,he⟩ := mem_image.mp h
      rw [← he]
      exact memCandidateRowField.mp ha
    · intro h
      have hd := (memCandidateField.mp h).1
      exact mem_image.mpr ⟨(⟨dj.1,hd⟩,dj.2),memCandidateRowField.mpr h,rfl⟩
  rw [← he,card_image_of_injective _ (candidateRowsForgetInjective D)]

/-- Paper: prop:positive (Proposition F.32), exact retained candidate rows and finite model coordinates.
-/
def candidateOffsetFin {D C : ℕ} (hC : 0 < C) (s : ℕ)
    (dj : (↥(dilations D)) × ℕ) : Fin C :=
  if h : candidateOffset dj.1.val s dj.2 < C then
    ⟨candidateOffset dj.1.val s dj.2,h⟩ else ⟨0,hC⟩

/-- Paper: prop:positive (Proposition F.32), exact retained candidate rows and finite model coordinates.
-/
theorem candidateOffsetFinValue {D H0 k L0 B s ell C : ℕ}
    (hL : 0 < L0) (hfit : H0+B*(k+L0)+L0 ≤ ell)
    (hC0 : 0 < C) (hC : D*(ell+1) ≤ C)
    {dj : (↥(dilations D)) × ℕ}
    (hj : dj ∈ candidateRowField D H0 k L0 B s) :
    (candidateOffsetFin hC0 s dj).val = candidateOffset dj.1.val s dj.2 := by
  have hb := (candidateOffsetLtWindow hL hfit
    (memCandidateRowField.mp hj)).trans_le hC
  simp only [candidateOffsetFin,dif_pos hb]

/-- Paper: prop:positive (Proposition F.32), exact retained candidate rows and finite model coordinates.
-/
theorem candidateOffsetFinInjective {D H0 k L0 B s ell C : ℕ}
    (hL : 0 < L0) (hfit : H0+B*(k+L0)+L0 ≤ ell)
    (hC0 : 0 < C) (hC : D*(ell+1) ≤ C) :
    Set.InjOn (candidateOffsetFin (D := D) hC0 s)
      (↑(candidateRowField D H0 k L0 B s) : Set ((↥(dilations D)) × ℕ)) := by
  intro a ha b hb he
  have hv := congrArg Fin.val he
  rw [candidateOffsetFinValue hL hfit hC0 hC ha,
    candidateOffsetFinValue hL hfit hC0 hC hb] at hv
  apply candidateRowsForgetInjective D
  exact candidateOffsetInjective D H0 k L0 B s
    (memCandidateRowField.mp ha) (memCandidateRowField.mp hb) hv

/-- Paper: prop:positive (Proposition F.32), exact retained candidate rows and finite model coordinates.
-/
def candidateModelField {D C : ℕ} (hC : 0 < C) (H0 k L0 B s : ℕ) : Finset (Fin C) :=
  (candidateRowField D H0 k L0 B s).image (candidateOffsetFin hC s)

/-- Paper: prop:positive (Proposition F.32), exact retained candidate rows and finite model coordinates.
-/
theorem candidateModelFieldCard {D H0 k L0 B s ell C : ℕ}
    (hL : 0 < L0) (hfit : H0+B*(k+L0)+L0 ≤ ell)
    (hC0 : 0 < C) (hC : D*(ell+1) ≤ C) :
    (candidateModelField (D := D) hC0 H0 k L0 B s).card =
      (candidateField D H0 k L0 B s).card := by
  rw [candidateModelField,
    card_image_iff.mpr (candidateOffsetFinInjective hL hfit hC0 hC),
    candidateRowFieldCard]

/-- Paper: prop:positive (Proposition F.32), exact retained candidate rows and finite model coordinates.
-/
def retainedRowPositions {A I : Type*} [DecidableEq A]
    (P : Finset (A × ℕ)) (offset : A × ℕ → I) (e : I → Option ℕ) (d : A) : Finset ℕ :=
  (P.filter fun dj => dj.1 = d ∧ e (offset dj) = none).image Prod.snd

/-- Paper: prop:positive (Proposition F.32), exact retained candidate rows and finite model coordinates.
-/
def retainedRowList {A I : Type*} [DecidableEq A]
    (P : Finset (A × ℕ)) (offset : A × ℕ → I) (e : I → Option ℕ) (d : A) : List ℕ :=
  (retainedRowPositions P offset e d).sort (· ≤ ·)

/-- Paper: prop:positive (Proposition F.32), exact retained candidate rows and finite model coordinates.
-/
theorem memRetainedRowList {A I : Type*} [DecidableEq A]
    (P : Finset (A × ℕ)) (offset : A × ℕ → I) (e : I → Option ℕ) (d : A) (j : ℕ) :
    j ∈ retainedRowList P offset e d ↔ (d,j) ∈ P ∧ e (offset (d,j)) = none := by
  unfold retainedRowList
  rw [Finset.mem_sort]
  constructor
  · intro h
    obtain ⟨⟨d',j'⟩,hmem,heq⟩ := mem_image.mp h
    obtain ⟨hp,hd,hnone⟩ := mem_filter.mp hmem
    dsimp only [Prod.fst,Prod.snd] at hd heq
    subst d'
    subst j'
    exact ⟨hp,hnone⟩
  · rintro ⟨hp,he⟩
    exact mem_image.mpr ⟨(d,j),mem_filter.mpr ⟨hp,rfl,he⟩,rfl⟩

/-- Paper: prop:positive (Proposition F.32), exact retained candidate rows and finite model coordinates.
-/
theorem retainedRowListNodup {A I : Type*} [DecidableEq A]
    (P : Finset (A × ℕ)) (offset : A × ℕ → I) (e : I → Option ℕ) (d : A) :
    (retainedRowList P offset e d).Nodup :=
  (retainedRowPositions P offset e d).sort_nodup (· ≤ ·)

/-- Paper: prop:positive (Proposition F.32), exact retained candidate rows and finite model coordinates.
-/
theorem retainedRowListSeparation {A I : Type*} [DecidableEq A]
    (P : Finset (A × ℕ)) (offset : A × ℕ → I) (e : I → Option ℕ) (k : ℕ)
    (hsep : ∀ d j t, (d,j) ∈ P → (d,t) ∈ P → j < t → j+k < t) (d : A) :
    (retainedRowList P offset e d).Pairwise (fun j t => j+k < t) := by
  apply List.pairwise_iff_get.mpr
  intro i j hij
  have hi := ((memRetainedRowList P offset e d _).mp
    (List.get_mem (retainedRowList P offset e d) i)).1
  have hj := ((memRetainedRowList P offset e d _).mp
    (List.get_mem (retainedRowList P offset e d) j)).1
  have hlt : (retainedRowList P offset e d).get i <
      (retainedRowList P offset e d).get j :=
    (retainedRowPositions P offset e d).sortedLT_sort.strictMono_get hij
  exact hsep d _ _ hi hj hlt

/-- Paper: prop:positive (Proposition F.32), exact retained candidate rows and finite model coordinates.
-/
theorem retainedRowListPositions {A I : Type*} [DecidableEq A]
    (P : Finset (A × ℕ)) (offset : A × ℕ → I) (e : I → Option ℕ)
    (H0 L0 ell : ℕ)
    (hpos : ∀ d j, (d,j) ∈ P → H0 ≤ j ∧ j+L0 ≤ ell)
    {d : A} {j : ℕ} (hj : j ∈ retainedRowList P offset e d) :
    H0 ≤ j ∧ j+L0 ≤ ell :=
  hpos d j ((memRetainedRowList P offset e d j).mp hj).1

end LambertDigits.Profiles.Adaptive.PositiveCandidates

#print axioms LambertDigits.Profiles.Adaptive.PositiveCandidates.candidateModelFieldCard
#print axioms LambertDigits.Profiles.Adaptive.PositiveCandidates.retainedRowListSeparation
