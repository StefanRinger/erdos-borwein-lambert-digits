import LambertDigits.Certificates.PureExcessDirectLists
import LambertDigits.Poisson.Hits.MarksStatistics

/-! A physical cell has at most L original source incidences. -/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Certificates.PureDirectLists
open LambertDigits.Arithmetic.Model LambertDigits.Poisson.Hits
set_option backward.isDefEq.respectTransparency false

theorem hits_le_readLength {r t : ℕ} {ds : Finset ℕ}
    (hpos : ∀ d ∈ ds, 0<d) (x₀ ell L s k : ℕ)
    (κ : ℕ → ℕ → ℕ) (keep : ℕ → Prop) (y : Fin k → ℕ)
    (v : Fin (ds.card*(r*ell-r*x₀))) :
    ReadField.hits (fun i => list r t ds x₀ ell L s κ keep i.val (y i)) v ≤ L := by
  let c := ((cellsEncoding ds (r*x₀) (r*ell)).symm v).val
  let T := univ.filter (fun i : Fin k => v ∈ list r t ds x₀ ell L s κ keep i.val (y i))
  have hp (i : Fin k) (hi : i∈T) :
      positionsIndex c.1 s i.val ∈ Icc 1 L ∧
        sourceShift c.1 s (positionsIndex c.1 s i.val)=i.val := by
    have hh := (mem_encode_list_iff _ v).mp (mem_filter.mp hi).2
    obtain ⟨_,hd,_,_,j,hj1,hjL,hu,_⟩ := mem_rawList_iff.mp hh
    have he : positionsIndex c.1 s i.val=j := positions_index_eq (hpos _ hd) hu
    rw [he]
    exact ⟨mem_Icc.mpr ⟨hj1,hjL⟩,hu⟩
  have hcard : T.card ≤ (Icc 1 L).card := by
    apply card_le_card_of_injOn (fun i : Fin k => positionsIndex c.1 s i.val)
    · exact fun i hi => (hp i hi).1
    · intro i hi j hj hij
      apply Fin.ext
      change positionsIndex c.1 s i.val=positionsIndex c.1 s j.val at hij
      rw [← (hp i hi).2,← (hp j hj).2,hij]
  change T.card ≤ L
  simpa using hcard

end LambertDigits.Certificates.PureDirectLists

#print axioms LambertDigits.Certificates.PureDirectLists.hits_le_readLength
