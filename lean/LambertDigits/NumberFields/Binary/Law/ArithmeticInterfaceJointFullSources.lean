import LambertDigits.Pairs.Arithmetic.FiniteClassLimits
import LambertDigits.NumberFields.Binary.Law.SourceComparison

import LambertDigits.NumberFields.Binary.Law.ArithmeticInterfaceJointSources
import LambertDigits.NumberFields.Binary.Law.UnitSourceWindows

/-! # Finite complete U-fibers and a common source prefix -/
noncomputable section
open LambertDigits.NumberFields.Galois LambertDigits.Pairs.Arithmetic
open Finset Filter LambertDigits.Arithmetic.Model LambertDigits.Poisson.Hits
open scoped BigOperators Classical Topology
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.NumberFields.Binary.Law.PartiallyActiveUWindowTransfer
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Additive.Model.TameModel LambertDigits.NumberFields.Binary.Law.PartiallyActiveField
variable {c t : ℕ} (d : PartiallyActiveData c t)

theorem finite_physical_height_fiber (r:ℕ) (hr:0<r) (z:ℤ) :
    Set.Finite {n:ℕ | 0<n ∧ physicalHeight d r n=z} := by
  obtain ⟨C,hC⟩ := exists_nat_gt d.C
  obtain ⟨n₀,hhalf⟩ := d.eventually_twice_exponent_le C hC.le
  apply (Set.finite_Iic (max n₀ (2*z.toNat))).subset
  intro n hn
  by_cases h:n<n₀
  · exact h.le.trans (le_max_left _ _)
  · have hh:(2:ℤ)*d.exponent n≤n := by exact_mod_cast hhalf n (by omega)
    have hrI:(1:ℤ)≤r := by exact_mod_cast hr
    have hmul:(n:ℤ)≤(r:ℤ)*n := le_mul_of_one_le_left (Int.natCast_nonneg _) hrI
    have hhgt:=hn.2
    unfold physicalHeight at hhgt
    have ht:=Int.self_le_toNat z
    have hb:(n:ℤ)≤2*(z.toNat:ℤ) := by nlinarith
    have hbN:n≤2*z.toNat := by exact_mod_cast hb
    exact hbN.trans (le_max_right _ _)

theorem physical_window_sources_eventually (r:ℕ) (hr:0<r) (J:ℕ) :
    ∀ᶠ Y:ℝ in atTop,∀m:ℕ,(m:ℝ)≤2*Y→∀j:ℤ,j≤(J:ℤ)→∀n:ℕ,
      physicalHeight d r n=((r*m:ℕ):ℤ)+j→n≤⌊6*(r:ℝ)*Y⌋₊ :=
  d.physical_window_sources_eventually r hr J

theorem prefixCount_eq_allCount (r R N:ℕ) (z:ℤ) (γ:Fin ((c^r)^R))
    (h:∀q:ℕ,0<q→d.unitMark q≠0→physicalHeight d r q=z→q≤N) :
    prefixCount d r R N z γ=allCount d r R z γ := by
  let T := (Ioc 0 N).filter (fun q=>d.unitMark q≠0 ∧ physicalHeight d r q=z ∧
    d.unitMark q%((c^r)^R:ℕ)=(γ.val:ℤ))
  have hs (q:ℕ):q∈T ↔ 0<q ∧ d.unitMark q≠0 ∧ physicalHeight d r q=z ∧
      d.unitMark q%((c^r)^R:ℕ)=(γ.val:ℤ) := by
    simp only [T,mem_filter,mem_Ioc]
    constructor
    · rintro ⟨⟨hq,_⟩,hU,hh,hγ⟩; exact ⟨hq,hU,hh,hγ⟩
    · rintro ⟨hq,hU,hh,hγ⟩; exact ⟨⟨hq,h q hq hU hh⟩,hU,hh,hγ⟩
  change T.card=Nat.card {q:ℕ // 0<q ∧ d.unitMark q≠0 ∧ physicalHeight d r q=z ∧
    d.unitMark q%((c^r)^R:ℕ)=(γ.val:ℤ)}
  rw [←Nat.card_eq_finsetCard]
  exact Nat.card_congr (Equiv.subtypeEquivRight hs)

theorem fullCellCount_at_window (r C R:ℕ) (Y η:ℝ) {W:ℕ} (n:ℕ)
    (v:{v // v∈windowStarts (words Y η) (r*LambertDigits.Additive.Model.TameParameters.x0 C Y) (r*ell Y) W})
    (j:Fin (W*((c^r)^R))) :
    fullCellCount d r C R Y η n
      (windowWithMarks (encodedWindow (words Y η)
        (r*LambertDigits.Additive.Model.TameParameters.x0 C Y) (r*ell Y) W v) j) =
      allCount d r R ((r:ℤ)*coverIndex v.val.1 n+v.val.2+
        (finProdFinEquiv.symm j).1.val+1) (finProdFinEquiv.symm j).2 := by
  simp only [fullCellCount,physicalCell,windowWithMarks,
    Equiv.symm_apply_apply,encodedWindow,windowCell,Nat.cast_add,Nat.cast_one]
  congr 1 <;> omega

theorem full_path_hits_eq_full_cell_count (r C R:ℕ) (Y η:ℝ) (s:Fin (Q Y)) (n:ℕ)
    (hn:n%Q Y=s.val) (hdQ:∀a∈words Y η,a∣Q Y)
    (b:Fin (cellCount r C Y η)) (γ:Fin ((c^r)^R))
    (h:∀q:ℕ,0<q→d.unitMark q≠0→physicalHeight d r q=
      (r:ℤ)*coverIndex (physicalCell r C Y η b).1 n+(physicalCell r C Y η b).2→
      q∈Ioc (coverIndex (physicalCell r C Y η b).1 n)
        (coverIndex (physicalCell r C Y η b).1 n+LambertDigits.Additive.Model.TameParameters.LPrime C Y)) :
    ReadField.hits (fullPath d r C R Y η s n) (finProdFinEquiv (b,γ)) =
      fullCellCount d r C R Y η n (finProdFinEquiv (b,γ)) := by
  rw [full_path_hits_eq_inner_count d r C R Y η s n hn hdQ b γ]
  simpa only [fullCellCount,Equiv.symm_apply_apply] using
    innerCount_eq_allCount d r R _ _ _ γ h

end LambertDigits.NumberFields.Binary.Law.PartiallyActiveUWindowTransfer
