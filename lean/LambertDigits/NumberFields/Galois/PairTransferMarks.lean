import LambertDigits.NumberFields.Galois.PairTransferLists

/-! # Exact pair decomposition of a single jointly marked field -/

noncomputable section
open Finset LambertDigits.Arithmetic.Model LambertDigits.Poisson.Hits
open scoped BigOperators Classical

namespace LambertDigits.NumberFields.Galois.PairTransfer

theorem mem_marked_cell {J G : ℕ} (label : Fin J → Fin G)
    (z : Finset (Fin J)) (b : Fin J) (g : Fin G) :
    finProdFinEquiv (b, g) ∈ marksListLift label z ↔ b ∈ z ∧ label b = g := by
  constructor
  · intro h
    obtain ⟨a, ha, he⟩ := mem_image.mp h
    have hp : (a, label a) = (b, g) := finProdFinEquiv.injective he
    have hab : a = b := congrArg Prod.fst hp
    subst a
    exact ⟨ha, congrArg Prod.snd hp⟩
  · rintro ⟨hb, hg⟩
    exact mem_image.mpr ⟨b, hb, by simp only [marksCellLift, hg]⟩

theorem marked_hits_eq {J G k : ℕ}
    (x : Fin k → Finset (Fin J)) (label : Fin k → Fin J → Fin G)
    (b : Fin J) (g : Fin G) :
    ReadField.hits (fun i => marksListLift (label i) (x i)) (finProdFinEquiv (b, g)) =
      ReadField.hits (fun i => (x i).filter (fun a => label i a = g)) b := by
  unfold ReadField.hits
  congr 1
  ext i
  simp only [mem_filter, mem_univ, true_and, mem_marked_cell]

/-- This is a finite identity, not a claim of independence of marks. -/
theorem marked_pairStatistic_eq {J G k : ℕ}
    (x : Fin k → Finset (Fin J)) (label : Fin k → Fin J → Fin G) :
    pairStatistic (fun i => marksListLift (label i) (x i)) =
      ∑ g : Fin G, pairStatistic (fun i => (x i).filter (fun a => label i a = g)) := by
  unfold pairStatistic
  calc
    _ = ∑ bg : Fin J × Fin G,
        (ReadField.hits (fun i => marksListLift (label i) (x i)) (finProdFinEquiv bg) : ℝ) *
        ((ReadField.hits (fun i => marksListLift (label i) (x i)) (finProdFinEquiv bg) : ℝ) - 1) :=
      (Fintype.sum_equiv finProdFinEquiv _ _ (fun _ => rfl)).symm
    _ = _ := by
      rw [Fintype.sum_prod_type, sum_comm]
      simp only [marked_hits_eq]

end LambertDigits.NumberFields.Galois.PairTransfer

#print axioms LambertDigits.NumberFields.Galois.PairTransfer.marked_pairStatistic_eq
