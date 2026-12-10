import LambertDigits.Pairs.Arithmetic.FiniteClassLimits
import LambertDigits.NumberFields.Binary.Law.SourceComparison

import LambertDigits.NumberFields.Binary.Law.ResonanceUMoments
import LambertDigits.NumberFields.Binary.Law.ArithmeticInterfaceWindowFullSources

/-! # Complete actual U-height fibers

The counters use physical height r*n-E(n), exclude U=0, and carry
U modulo (c^r)^R. They assume no distribution of n modulo L.
-/
noncomputable section
open LambertDigits.NumberFields.Galois LambertDigits.Pairs.Arithmetic
open Finset LambertDigits.Arithmetic.Model LambertDigits.Poisson.Hits
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.NumberFields.Binary.Law.PartiallyActiveUWindowTransfer
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Additive.Model.TameModel LambertDigits.NumberFields.Binary.Law.PartiallyActiveField
open PartiallyActiveWindowTransfer
variable {c t : ℕ} (d : PartiallyActiveData c t)

def allCount (r R : ℕ) (z : ℤ) (γ : Fin ((c^r)^R)) : ℕ :=
  Nat.card {q : ℕ // 0<q ∧ d.unitMark q ≠ 0 ∧ physicalHeight d r q=z ∧
    d.unitMark q % ((c^r)^R : ℕ) = (γ.val : ℤ)}

def prefixCount (r R N : ℕ) (z : ℤ) (γ : Fin ((c^r)^R)) : ℕ :=
  ((Ioc 0 N).filter (fun q => d.unitMark q ≠ 0 ∧ physicalHeight d r q=z ∧
    d.unitMark q % ((c^r)^R : ℕ) = (γ.val : ℤ))).card

def innerCount (r R m len : ℕ) (z : ℤ) (γ : Fin ((c^r)^R)) : ℕ :=
  ((Ioc m (m+len)).filter (fun q => d.unitMark q ≠ 0 ∧
    physicalHeight d r q=(r:ℤ)*m+z ∧
    d.unitMark q % ((c^r)^R : ℕ) = (γ.val:ℤ))).card

def actualUnit (r C : ℕ) (Y η : ℝ) (n : ℕ) (i : Fin (k C Y))
    (b : Fin (cellCount r C Y η)) : ℤ :=
  d.unitMark ((n+i.val)/(PartiallyActiveClassField.physicalCell r C Y η b).1)

def actualLabel (r C R : ℕ) (Y η : ℝ) (n : ℕ) (i : Fin (k C Y))
    (b : Fin (cellCount r C Y η)) : Fin ((c^r)^R) :=
  ⟨(actualUnit d r C Y η n i b % ((c^r)^R : ℕ)).toNat, by
    have hm : (0:ℤ)<((c^r)^R : ℕ) := by exact_mod_cast PartiallyActiveUField.modulus_pos d r R
    have hnon := Int.emod_nonneg (actualUnit d r C Y η n i b) (ne_of_gt hm)
    have hlt := Int.emod_lt_of_pos (actualUnit d r C Y η n i b) hm
    exact_mod_cast (show ((actualUnit d r C Y η n i b % ((c^r)^R : ℕ)).toNat:ℤ)<
      ((c^r)^R : ℕ) by rw [Int.toNat_of_nonneg hnon]; exact hlt)⟩

theorem actualLabel_eq (r C R : ℕ) (Y η : ℝ) (n : ℕ) (i : Fin (k C Y))
    (b : Fin (cellCount r C Y η)) (γ : Fin ((c^r)^R)) :
    actualLabel d r C R Y η n i b=γ ↔
      actualUnit d r C Y η n i b % ((c^r)^R : ℕ)=(γ.val:ℤ) := by
  have hm : ((c^r)^R : ℤ)≠0 := by exact_mod_cast (PartiallyActiveUField.modulus_pos d r R).ne'
  have hc : ((actualLabel d r C R Y η n i b).val:ℤ)=
      actualUnit d r C Y η n i b % ((c^r)^R : ℕ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hm)
  constructor
  · intro h; rw [h] at hc; exact hc.symm
  · intro h; apply Fin.ext; exact_mod_cast hc.trans h

def fullPath (r C R : ℕ) (Y η : ℝ) (s : Fin (Q Y)) (n : ℕ)
    (i : Fin (k C Y)) : Finset (Fin (cellCount r C Y η*((c^r)^R))) :=
  marksListLift (actualLabel d r C R Y η n i)
    ((fullHeightPath d r C Y η s n i).filter (fun b => actualUnit d r C Y η n i b ≠ 0))

theorem fullPath_mem_iff (r C R : ℕ) (Y η : ℝ) (s : Fin (Q Y)) (n : ℕ)
    (hn : n % Q Y=s.val) (hdQ : ∀ a∈words Y η,a∣Q Y)
    (i : Fin (k C Y)) (b : Fin (cellCount r C Y η)) (γ : Fin ((c^r)^R)) :
    finProdFinEquiv (b,γ) ∈ fullPath d r C R Y η s n i ↔
      ∃ j, 1≤j ∧ j≤LambertDigits.Additive.Model.TameParameters.LPrime C Y ∧
        sourceShift (physicalCell r C Y η b).1 s.val j=i.val ∧
        d.unitMark (coverIndex (physicalCell r C Y η b).1 n+j)≠0 ∧
        physicalHeight d r (coverIndex (physicalCell r C Y η b).1 n+j)=
          (r:ℤ)*coverIndex (physicalCell r C Y η b).1 n+(physicalCell r C Y η b).2 ∧
        d.unitMark (coverIndex (physicalCell r C Y η b).1 n+j) % ((c^r)^R:ℕ)=(γ.val:ℤ) := by
  have ha : (physicalCell r C Y η b).1∈words Y η :=
    (mem_product.mp ((cellsEncoding (words Y η) (r*LambertDigits.Additive.Model.TameParameters.x0 C Y)
      (r*ell Y)).symm b).property).1
  rw [fullPath,PairTransfer.mem_marked_cell,mem_filter,
    fullHeightPath_mem_iff d r C Y η s n hn hdQ,actualLabel_eq]
  constructor
  · rintro ⟨⟨⟨j,hj0,hj1,hji,hh⟩,hU⟩,hγ⟩
    have he := PartiallyActiveEmptyField.source_quotient Y s hn (dilations_pos ha) (hdQ _ ha) hji
    change d.unitMark ((n+i.val)/(physicalCell r C Y η b).1)≠0 at hU
    change d.unitMark ((n+i.val)/(physicalCell r C Y η b).1)%((c^r)^R:ℕ)=(γ.val:ℤ) at hγ
    rw [he] at hU hγ
    exact ⟨j,hj0,hj1,hji,hU,hh,hγ⟩
  · rintro ⟨j,hj0,hj1,hji,hU,hh,hγ⟩
    have he := PartiallyActiveEmptyField.source_quotient Y s hn (dilations_pos ha) (hdQ _ ha) hji
    refine ⟨⟨⟨j,hj0,hj1,hji,hh⟩,?_⟩,?_⟩
    · change d.unitMark ((n+i.val)/(physicalCell r C Y η b).1)≠0
      simpa only [he] using hU
    · change d.unitMark ((n+i.val)/(physicalCell r C Y η b).1)%((c^r)^R:ℕ)=(γ.val:ℤ)
      simpa only [he] using hγ

theorem full_path_hits_eq_inner_count (r C R : ℕ) (Y η : ℝ)
    (s : Fin (Q Y)) (n : ℕ) (hn : n%Q Y=s.val)
    (hdQ : ∀ a∈words Y η,a∣Q Y)
    (b : Fin (cellCount r C Y η)) (γ : Fin ((c^r)^R)) :
    ReadField.hits (fullPath d r C R Y η s n) (finProdFinEquiv (b,γ)) =
      innerCount d r R (coverIndex (physicalCell r C Y η b).1 n)
        (LambertDigits.Additive.Model.TameParameters.LPrime C Y) (physicalCell r C Y η b).2 γ := by
  let az := physicalCell r C Y η b
  let m := coverIndex az.1 n
  let T := (Ioc m (m+LambertDigits.Additive.Model.TameParameters.LPrime C Y)).filter
    (fun q => d.unitMark q≠0 ∧ physicalHeight d r q=(r:ℤ)*m+az.2 ∧
      d.unitMark q%((c^r)^R:ℕ)=(γ.val:ℤ))
  have ha : az.1∈words Y η :=
    (mem_product.mp ((cellsEncoding (words Y η) (r*LambertDigits.Additive.Model.TameParameters.x0 C Y)
      (r*ell Y)).symm b).property).1
  have hi (q:ℕ) (hq:q∈T) : sourceShift az.1 s.val (q-m)<k C Y := by
    have hh := mem_Ioc.mp (mem_filter.mp hq).1
    exact (source_shift_lt (dilations_pos ha) (dilations_le ha)
      (by omega : q-m≤LambertDigits.Additive.Model.TameParameters.LPrime C Y) s.val).trans_le (Nat.le_succ _)
  change (univ.filter fun i => finProdFinEquiv (b,γ)∈fullPath d r C R Y η s n i).card=T.card
  symm
  apply card_bij (fun q hq => (⟨sourceShift az.1 s.val (q-m),hi q hq⟩ : Fin (k C Y)))
  · intro q hq
    obtain ⟨hqI,hU,hh,hγ⟩ := mem_filter.mp hq
    have hq' := mem_Ioc.mp hqI
    apply mem_filter.mpr
    refine ⟨mem_univ _,(fullPath_mem_iff d r C R Y η s n hn hdQ _ b γ).mpr ?_⟩
    refine ⟨q-m,by omega,by omega,rfl,?_,?_,?_⟩
    · change d.unitMark (m+(q-m))≠0
      simpa only [Nat.add_sub_of_le hq'.1.le] using hU
    · change physicalHeight d r (m+(q-m))=(r:ℤ)*m+az.2
      simpa only [Nat.add_sub_of_le hq'.1.le] using hh
    · change d.unitMark (m+(q-m))%((c^r)^R:ℕ)=(γ.val:ℤ)
      simpa only [Nat.add_sub_of_le hq'.1.le] using hγ
  · intro q hq q' hq' he
    have hh := source_shift_injective (dilations_pos ha) s.val (congrArg Fin.val he)
    have h0 := (mem_Ioc.mp (mem_filter.mp hq).1).1
    have h0' := (mem_Ioc.mp (mem_filter.mp hq').1).1
    omega
  · intro i hi'
    obtain ⟨j,hj0,hj1,hji,hU,hh,hγ⟩ :=
      (fullPath_mem_iff d r C R Y η s n hn hdQ i b γ).mp (mem_filter.mp hi').2
    refine ⟨m+j,mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,hU,hh,hγ⟩,?_⟩
    apply Fin.ext
    simpa only [Nat.add_sub_cancel_left] using hji

def fullCellCount (r C R : ℕ) (Y η : ℝ) (n:ℕ)
    (v:Fin (cellCount r C Y η*((c^r)^R))) : ℕ :=
  let bg := finProdFinEquiv.symm v
  let az := physicalCell r C Y η bg.1
  allCount d r R ((r:ℤ)*coverIndex az.1 n+az.2) bg.2

def fullWindowChar (r C R : ℕ) (Y η : ℝ) (s:Fin (Q Y)) {W:ℕ}
    (v:Fin W→Fin (cellCount r C Y η*((c^r)^R))) (theta:Fin W→ℝ) : ℂ :=
  ∑ n∈classSample Y s,(sampleWeight Y s n:ℂ)*
    windowVectorTest theta (fun j=>fullCellCount d r C R Y η n (v j))

theorem innerCount_eq_allCount (r R m len z : ℕ) (γ : Fin ((c^r)^R))
    (h : ∀ q:ℕ,0<q→d.unitMark q≠0→physicalHeight d r q=(r:ℤ)*m+z→
      q∈Ioc m (m+len)) :
    innerCount d r R m len z γ=allCount d r R ((r:ℤ)*m+z) γ := by
  let T := (Ioc m (m+len)).filter (fun q=>d.unitMark q≠0 ∧
    physicalHeight d r q=(r:ℤ)*m+z ∧ d.unitMark q%((c^r)^R:ℕ)=(γ.val:ℤ))
  have hs (q:ℕ):q∈T ↔ 0<q ∧ d.unitMark q≠0 ∧ physicalHeight d r q=(r:ℤ)*m+z ∧
      d.unitMark q%((c^r)^R:ℕ)=(γ.val:ℤ) := by
    simp only [T,mem_filter,mem_Ioc]
    constructor
    · rintro ⟨⟨hq,_⟩,hU,hh,hγ⟩; exact ⟨by omega,hU,hh,hγ⟩
    · rintro ⟨hq,hU,hh,hγ⟩; exact ⟨mem_Ioc.mp (h q hq hU hh),hU,hh,hγ⟩
  change T.card=Nat.card {q:ℕ // 0<q ∧ d.unitMark q≠0 ∧ physicalHeight d r q=(r:ℤ)*m+z ∧
    d.unitMark q%((c^r)^R:ℕ)=(γ.val:ℤ)}
  rw [← Nat.card_eq_finsetCard]
  exact Nat.card_congr (Equiv.subtypeEquivRight hs)

end LambertDigits.NumberFields.Binary.Law.PartiallyActiveUWindowTransfer
