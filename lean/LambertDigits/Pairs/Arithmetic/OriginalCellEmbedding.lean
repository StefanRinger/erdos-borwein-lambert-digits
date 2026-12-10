import LambertDigits.Pairs.Arithmetic.OriginalCellCounts
import LambertDigits.Pairs.Arithmetic.CountingWindowDefinitions

/-! # The original positive height cells inside the centered physical vector -/
noncomputable section
open scoped Classical NNReal
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.Pairs.Arithmetic
open LambertDigits.NumberFields.Galois

/-- Paper: prop:arith-interface (Proposition 3.3(ii)).
The positive physical coordinate for height j+1 and exponent subcell rho. -/
def paperCellPosition (r R : ℕ) (j : Fin R) (ρ : Fin r) : Fin (2 * (r * R)) :=
  (Fin.natAdd (r * R) (finProdFinEquiv (j, ρ.rev))).cast
    (by have h := Nat.mul_comm R r; omega)

/-- Paper: prop:arith-interface (Proposition 3.3(ii)). -/
theorem paperCellPositionVal (r R : ℕ) (j : Fin R) (ρ : Fin r) :
    (paperCellPosition r R j ρ).val = r * R + r * (j.val + 1) - ρ.val - 1 := by
  change r * R + ((ρ.rev).val + r * j.val) = _
  rw [Fin.val_rev, Nat.mul_add, Nat.mul_one]
  have hρ := ρ.isLt
  omega

/-- Paper: prop:arith-interface (Proposition 3.3(ii)). -/
theorem paperCellPositionOffset (r R : ℕ) (j : Fin R) (ρ : Fin r) :
    CAPWindow.offset (r * R) (paperCellPosition r R j ρ) =
      (r : ℤ) * (j.val + 1) - ρ.val := by
  have hrev : ρ.rev.val + ρ.val + 1 = r := by
    rw [Fin.val_rev]
    have hρ := ρ.isLt
    omega
  have hrevZ : (ρ.rev.val : ℤ) + (ρ.val : ℤ) + 1 = r := by exact_mod_cast hrev
  change ((r * R + (ρ.rev.val + r * j.val) : ℕ) : ℤ) + 1 -
    (r * R : ℕ) = _
  push_cast
  nlinarith

/-- Paper: prop:arith-interface (Proposition 3.3(ii)). -/
theorem paperCellPositionInjective (r R : ℕ) {j j' : Fin R} {ρ ρ' : Fin r}
    (h : paperCellPosition r R j ρ = paperCellPosition r R j' ρ') :
    j = j' ∧ ρ = ρ' := by
  have hv := congrArg Fin.val h
  change r * R + (finProdFinEquiv (j, ρ.rev)).val =
    r * R + (finProdFinEquiv (j', ρ'.rev)).val at hv
  have hp : finProdFinEquiv (j, ρ.rev) = finProdFinEquiv (j', ρ'.rev) :=
    Fin.ext (Nat.add_left_cancel hv)
  have he := finProdFinEquiv.injective hp
  exact ⟨congrArg Prod.fst he, Fin.rev_injective (congrArg Prod.snd he)⟩

/-- Paper: prop:arith-interface (Proposition 3.3(ii)).
Every original (j,rho,gamma) cell is a distinct centered physical cell. -/
def paperCellEmbedding (r R G : ℕ) :
    Fin (R * (r * G)) ↪ Fin ((2 * (r * R)) * G) where
  toFun i := finProdFinEquiv
    (paperCellPosition r R (finProdFinEquiv.symm i).1
      (finProdFinEquiv.symm (finProdFinEquiv.symm i).2).1,
      (finProdFinEquiv.symm (finProdFinEquiv.symm i).2).2)
  inj' := by
    intro i i' h
    have hp := finProdFinEquiv.injective h
    have hx := paperCellPositionInjective r R (congrArg Prod.fst hp)
    have hγ := congrArg (fun x : Fin (2 * (r * R)) × Fin G => x.2) hp
    apply finProdFinEquiv.symm.injective
    apply Prod.ext hx.1
    apply finProdFinEquiv.symm.injective
    exact Prod.ext hx.2 hγ

/-- Paper: prop:arith-interface (Proposition 3.3(ii)).
The literal N_{j+1,rho,gamma}(m), jointly indexed by all original cells. -/
def paperCellCounts {c t : ℕ} (d : PartiallyActiveData c t) (r R m : ℕ)
    (i : Fin (R * (r * ((c ^ r) ^ R)))) : ℕ :=
  paperCellCount d r R m (finProdFinEquiv.symm i).1.val
    (finProdFinEquiv.symm (finProdFinEquiv.symm i).2).1
    (finProdFinEquiv.symm (finProdFinEquiv.symm i).2).2

/-- Paper: prop:arith-interface (Proposition 3.3(ii)).
The original cells have the literal phase-dependent Poisson rates. -/
def paperCellRates {c t : ℕ} (d : PartiallyActiveData c t) (r R ψ : ℕ)
    (i : Fin (R * (r * ((c ^ r) ^ R)))) : ℝ≥0 :=
  ⟨(t : ℝ) / r * d.classDensity r R
    (finProdFinEquiv.symm (finProdFinEquiv.symm i).2).2.val
    (d.phaseIndex ((finProdFinEquiv.symm (finProdFinEquiv.symm i).2).1.val -
      (r : ℤ) * (ψ + (finProdFinEquiv.symm i).1.val + 1))),
    (PartiallyActiveClassField.limitRate_bounds d r R _ _).1⟩

/-- Paper: prop:arith-interface (Proposition 3.3(ii)).
This pointwise identity identifies the selected centered vector with
the actual original height/subcell counts before any probabilistic limit. -/
theorem paperCellSelectedCount {c t : ℕ} (d : PartiallyActiveData c t)
    (r R : ℕ) (hr : 0 < r) (m : ℕ)
    (i : Fin (R * (r * ((c ^ r) ^ R)))) :
    centeredMarkedCounts d r R R m (paperCellEmbedding r R ((c ^ r) ^ R) i) =
      paperCellCounts d r R m i := by
  unfold paperCellCounts
  rw [paperCellCount_eq_physical d r R m _ hr]
  simp only [centeredMarkedCounts, paperCellEmbedding,
    Function.Embedding.coeFn_mk, Equiv.symm_apply_apply, paperCellPositionOffset]
  congr 1
  push_cast
  ring

/-- Paper: prop:arith-interface (Proposition 3.3(ii)).
The selected independent Poisson coordinates have exactly the original
rates lambda_{rho,gamma}(psi+j+1), with the original phase retained. -/
theorem paperCellSelectedRate {c t : ℕ} (d : PartiallyActiveData c t)
    (r R ψ : ℕ) (i : Fin (R * (r * ((c ^ r) ^ R)))) :
    centeredMarkedRates d r R R ψ (paperCellEmbedding r R ((c ^ r) ^ R) i) =
      paperCellRates d r R ψ i := by
  apply Subtype.ext
  simp only [centeredMarkedRates, paperCellEmbedding,
    Function.Embedding.coeFn_mk, Equiv.symm_apply_apply,
    paperCellPositionOffset, paperCellRates]
  congr 2
  ring

end LambertDigits.Pairs.Arithmetic

#print axioms LambertDigits.Pairs.Arithmetic.paperCellSelectedCount
#print axioms LambertDigits.Pairs.Arithmetic.paperCellSelectedRate
