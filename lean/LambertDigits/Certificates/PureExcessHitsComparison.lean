import LambertDigits.Certificates.PureExcessDirectField
import LambertDigits.Binary.ProxyCentralLandings

/-!
# Transfer the established first-moment loss to the original rational slope

Every original landing whose source index is at most ell gives a direct physical
landing. The only discarded source incidences are the original upper rim,
whose size is M*x0. Thus the established deletion and Poisson estimates are
used without reproving them.
-/

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology

namespace LambertDigits.Certificates.PureDirectComparison
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Binary

def upperFiber (ds : Finset ℕ) (ell L s u : ℕ) : Finset (ℕ×ℕ) :=
  (ds ×ˢ Ioc ell L).filter (fun dj => sourceShift dj.1 s dj.2=u)

theorem old_list_card_le_direct_add_upper {r t : ℕ} (hr : 0 < r)
    {ds : Finset ℕ} (hpos : ∀ d ∈ ds, 0 < d) (x₀ ell L s : ℕ)
    (κ : ℕ → ℕ → ℕ) (keep : ℕ → Prop) (u y : ℕ) :
    (ProxyLists.list t ds x₀ ell L s κ keep u y).card ≤
      (PureDirectLists.list r t ds x₀ ell L s κ keep u y).card+
        (upperFiber ds ell L s u).card := by
  rw [ProxyLists.card_list,PureDirectLists.card_list]
  let A := ProxyLists.rawList t ds x₀ ell L s κ keep u y
  let j : ℕ×ℕ → ℕ := fun a => a.2+t*(y+κ a.1 u)
  let good := A.filter (fun a => j a ≤ ell)
  let bad := A.filter (fun a => ¬ j a ≤ ell)
  let land : ℕ×ℕ → ℕ×ℕ := fun a => (a.1,r*j a-t*(y+κ a.1 u))
  have hinj : Set.InjOn (fun a : ℕ×ℕ => a.1) (A : Set (ℕ×ℕ)) := by
    intro a ha b hb hab
    apply Prod.ext hab
    apply ProxyLists.rawList_one_cell_per_word hpos ha
    change (b.1,b.2) ∈ ProxyLists.rawList t ds x₀ ell L s κ keep u y at hb
    simpa only [hab] using hb
  have hgood : good.card ≤ (PureDirectLists.rawList r t ds x₀ ell L s κ keep u y).card := by
    apply card_le_card_of_injOn land
    · intro a ha
      obtain ⟨ha,hjell⟩ := mem_filter.mp ha
      obtain ⟨hkeep,hd,hx,_,j₀,hj₁,hjL,hu,hland⟩ := ProxyLists.mem_rawList_iff.mp ha
      have hj : j a=j₀ := hland
      have hxmul := Nat.mul_lt_mul_of_pos_left hx hr
      have hread : t*(y+κ a.1 u) ≤ r*(t*(y+κ a.1 u)) :=
        Nat.le_mul_of_pos_left _ hr
      have hroom : r*x₀+t*(y+κ a.1 u) < r*j a := by
        dsimp [j]
        nlinarith
      have hupper : r*j a ≤ r*ell := Nat.mul_le_mul_left r hjell
      change (a.1,r*j a-t*(y+κ a.1 u)) ∈ _
      apply PureDirectLists.mem_rawList_iff.mpr
      refine ⟨hkeep,hd,?_,?_,j₀,hj₁,hjL,hu,?_⟩
      · omega
      · omega
      · rw [hj] at hroom ⊢
        omega
    · intro a ha b hb hab
      apply hinj (mem_filter.mp ha).1 (mem_filter.mp hb).1
      exact (Prod.mk.inj hab).1
  have hbad : bad.card ≤ (upperFiber ds ell L s u).card := by
    apply card_le_card_of_injOn (fun a => (a.1,j a))
    · intro a ha
      obtain ⟨ha,hjell⟩ := mem_filter.mp ha
      obtain ⟨_,hd,_,_,j₀,_,hjL,hu,hland⟩ := ProxyLists.mem_rawList_iff.mp ha
      have hj : j a=j₀ := hland
      change (a.1,j a) ∈ _
      apply mem_filter.mpr
      exact ⟨mem_product.mpr ⟨hd,mem_Ioc.mpr ⟨by omega,by omega⟩⟩,by simpa only [hj] using hu⟩
    · intro a ha b hb hab
      exact hinj (mem_filter.mp ha).1 (mem_filter.mp hb).1 (Prod.mk.inj hab).1
  have hsplit : good.card+bad.card=A.card := card_filter_add_card_filter_not _
  change A.card ≤ _
  omega

theorem sum_upperFiber_le (ds : Finset ℕ) (ell L s k : ℕ) :
    (∑ i : Fin k, (upperFiber ds ell L s i.val).card) ≤ ds.card*(L-ell) := by
  rw [show (∑ i : Fin k, (upperFiber ds ell L s i.val).card) =
      ∑ i ∈ range k, (upperFiber ds ell L s i).card from
        Fin.sum_univ_eq_sum_range (fun n => (upperFiber ds ell L s n).card) k]
  unfold upperFiber
  rw [sum_card_fiberwise_eq_card_filter]
  exact (card_filter_le _ _).trans_eq (by simp)

theorem old_path_hits_le_direct_add_upper {r : ℕ} (hr : 0 < r) (t : ℕ)
    (Y η : ℝ) (good : Fin (Q Y) → Prop) (s : Fin (Q Y)) (y : Fin (k Y) → ℕ) :
    hitsSum (fun i => ProxyModel.sourceList t Y η good s i (y i)) ≤
      hitsSum (fun i => PureDirectModel.sourceList r t Y η good s i (y i))+
        (M Y η : ℝ)*x0 Y := by
  have hp := sum_le_sum (s := (univ : Finset (Fin (k Y))))
    (fun i _ => old_list_card_le_direct_add_upper (t := t) (ds := words Y η) hr (fun _ hd => dilations_pos hd)
      (x0 Y) (ell Y) (LPrime Y) s.val (kappa Y s) (retained Y good s) i.val (y i))
  rw [sum_add_distrib] at hp
  have hu := sum_upperFiber_le (words Y η) (ell Y) (LPrime Y) s.val (k Y)
  have hL : LPrime Y-ell Y=x0 Y := by unfold LPrime; omega
  rw [hL] at hu
  have hh := hp.trans (Nat.add_le_add_left hu _)
  unfold hitsSum
  exact_mod_cast hh

end LambertDigits.Certificates.PureDirectComparison

#print axioms LambertDigits.Certificates.PureDirectComparison.old_list_card_le_direct_add_upper
#print axioms LambertDigits.Certificates.PureDirectComparison.old_path_hits_le_direct_add_upper
