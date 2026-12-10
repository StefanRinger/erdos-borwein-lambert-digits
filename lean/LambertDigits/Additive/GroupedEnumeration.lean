import LambertDigits.Additive.GroupedCells

/-! # Exact enumeration of original grouped starting positions -/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace LambertDigits.Additive

theorem groupedFinCastVal {m n : ℕ} (h : m=n) (x : Fin m) :
    ((Equiv.cast (congrArg Fin h)) x).val=x.val := by
  cases h
  rfl

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), the
uniform residue and block index enumerate the literal consecutive starts. -/
theorem groupedStartRangeEquivVal (F : Finset ℕ) (K : ℕ)
    (r : Fin (patternSpan F)) (u : Fin K) :
    (groupedStartRangeEquiv F K (r,u)).val=r.val+patternSpan F*u.val := by
  change ((Equiv.cast (congrArg Fin (Nat.mul_comm K (patternSpan F))))
    (finProdFinEquiv (u,r))).val=_
  exact groupedFinCastVal (Nat.mul_comm K (patternSpan F)) (finProdFinEquiv (u,r))

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), every
test on actual group starts has exactly the original consecutive finite sum. -/
theorem sumGroupedStarts (F : Finset ℕ) (x₀ K : ℕ) (test : ℕ → ℝ) :
    (∑r : Fin (patternSpan F),∑u : Fin K,test (groupedStart F x₀ r u.val))=
      ∑v : Fin (patternSpan F*K),test (x₀+1+v.val) := by
  calc
    _ = ∑ru : Fin (patternSpan F)×Fin K,test (groupedStart F x₀ ru.1 ru.2.val) :=
      (Fintype.sum_prod_type (f := fun ru : Fin (patternSpan F)×Fin K =>
        test (groupedStart F x₀ ru.1 ru.2.val))).symm
    _ = _ := by
      apply Fintype.sum_equiv (groupedStartRangeEquiv F K)
      intro ru
      rw [groupedStartRangeEquivVal]
      congr 1
      unfold groupedStart
      omega

end LambertDigits.Additive
