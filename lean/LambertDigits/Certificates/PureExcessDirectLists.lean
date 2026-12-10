import LambertDigits.Binary.ProxyLists
import LambertDigits.Binary.PureCoordinates

/-!
# Original-source lists for the general rational slope

The source still is `n=b+j`, at the original dilation and sampling scale.
Only the output cell is the physical coordinate `z=r*x-ρ`.  Thus no
valuation refinement at primes dividing `r`, and no replacement of `D(Y)`
by a stretched scale, enters this deterministic construction.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Certificates.PureDirectLists
open LambertDigits.Arithmetic.Model

def rawList (r t : ℕ) (ds : Finset ℕ) (x₀ ell L s : ℕ)
    (κ : ℕ → ℕ → ℕ) (keep : ℕ → Prop) (u y : ℕ) : Finset (ℕ × ℕ) :=
  if keep u then
    ((shiftIncidences ds L s u).image
      (fun dj => (dj.1, r * dj.2 - t * (y + κ dj.1 u)))).filter
        (fun dz => dz ∈ cells ds (r * x₀) (r * ell))
  else ∅

theorem rawList_subset (r t : ℕ) (ds : Finset ℕ) (x₀ ell L s : ℕ)
    (κ : ℕ → ℕ → ℕ) (keep : ℕ → Prop) (u y : ℕ) :
    rawList r t ds x₀ ell L s κ keep u y ⊆ cells ds (r*x₀) (r*ell) := by
  intro a ha
  unfold rawList at ha
  split_ifs at ha
  · exact (mem_filter.mp ha).2
  · simp at ha

theorem card_rawList_le (r t : ℕ) (ds : Finset ℕ) (x₀ ell L s : ℕ)
    (κ : ℕ → ℕ → ℕ) (keep : ℕ → Prop) (u y : ℕ) :
    (rawList r t ds x₀ ell L s κ keep u y).card ≤
      listsMultiplicity ds L s keep u := by
  unfold rawList listsMultiplicity
  split_ifs
  · exact (card_filter_le _ _).trans card_image_le
  · simp

theorem mem_rawList_iff {r t : ℕ} {ds : Finset ℕ} {x₀ ell L s u y d z : ℕ}
    {κ : ℕ → ℕ → ℕ} {keep : ℕ → Prop} :
    (d,z) ∈ rawList r t ds x₀ ell L s κ keep u y ↔
      keep u ∧ d ∈ ds ∧ r*x₀ < z ∧ z ≤ r*ell ∧
        ∃ j, 1 ≤ j ∧ j ≤ L ∧ sourceShift d s j = u ∧
          z + t * (y + κ d u) = r*j := by
  by_cases hb : keep u
  · simp only [rawList, if_pos hb, mem_filter, mem_image,
      shiftIncidences, incidences, cells, mem_product, mem_Icc, mem_Ioc]
    constructor
    · rintro ⟨⟨⟨d',j⟩, ⟨⟨hd,hj⟩, hu⟩, heq⟩, hcell⟩
      have hd' : d' = d := congrArg Prod.fst heq
      subst d'
      refine ⟨hb,hcell.1,hcell.2.1,hcell.2.2,j,hj.1,hj.2,hu,?_⟩
      have hh := congrArg Prod.snd heq
      dsimp only at hh
      omega
    · rintro ⟨_,hd,hx₀,hzell,j,hj₁,hjL,hu,hz⟩
      refine ⟨⟨(d,j),⟨⟨hd,hj₁,hjL⟩,hu⟩,?_⟩,hd,hx₀,hzell⟩
      simp only [Prod.mk.injEq,true_and]
      omega
  · simp [rawList,hb]

theorem rawList_one_cell_per_word {r t : ℕ} {ds : Finset ℕ}
    (hpos : ∀ d ∈ ds, 0 < d) {x₀ ell L s u y d z z' : ℕ}
    {κ : ℕ → ℕ → ℕ} {keep : ℕ → Prop}
    (hz : (d,z) ∈ rawList r t ds x₀ ell L s κ keep u y)
    (hz' : (d,z') ∈ rawList r t ds x₀ ell L s κ keep u y) : z = z' := by
  rcases mem_rawList_iff.mp hz with ⟨_,hd,_,_,j,_,_,hu,hland⟩
  rcases mem_rawList_iff.mp hz' with ⟨_,_,_,_,j',_,_,hu',hland'⟩
  have hj := source_shift_injective (hpos d hd) s (hu.trans hu'.symm)
  rw [← hj] at hland'
  omega

theorem rawList_one_read_per_cell {r t : ℕ} (ht : 0 < t) {ds : Finset ℕ}
    (hpos : ∀ d ∈ ds, 0 < d) {x₀ ell L s u y y' d z : ℕ}
    {κ : ℕ → ℕ → ℕ} {keep : ℕ → Prop}
    (hy : (d,z) ∈ rawList r t ds x₀ ell L s κ keep u y)
    (hy' : (d,z) ∈ rawList r t ds x₀ ell L s κ keep u y') : y = y' := by
  rcases mem_rawList_iff.mp hy with ⟨_,hd,_,_,j,_,_,hu,hland⟩
  rcases mem_rawList_iff.mp hy' with ⟨_,_,_,_,j',_,_,hu',hland'⟩
  have hj := source_shift_injective (hpos d hd) s (hu.trans hu'.symm)
  rw [← hj] at hland'
  have hmul : t * (y + κ d u) = t * (y' + κ d u) := by omega
  have h := Nat.eq_of_mul_eq_mul_left ht hmul
  omega

/-- The co-degree constant is unchanged by the rational output scale. -/
theorem rawList_inter_le {r t : ℕ} (hr : 0 < r) {ds : Finset ℕ}
    (hpos : ∀ d ∈ ds, 0 < d)
    {x₀ ell L s u u' y y' B : ℕ} {κ : ℕ → ℕ → ℕ} {keep : ℕ → Prop}
    (huu' : u ≠ u') (large : ℕ → ℕ) (small : ℕ → ℕ → ℕ)
    (hsplit : ∀ d ∈ ds, ∀ v, keep v → d ∣ s + v → κ d v = large v + small d v)
    (hsmall : ∀ d ∈ ds, ∀ v, keep v → d ∣ s + v → small d v ≤ B) :
    (rawList r t ds x₀ ell L s κ keep u y ∩
      rawList r t ds x₀ ell L s κ keep u' y').card ≤ 2 * (t*B) + 1 := by
  let A := rawList r t ds x₀ ell L s κ keep u y ∩
    rawList r t ds x₀ ell L s κ keep u' y'
  let q : ℕ × ℕ → ℤ := fun a =>
    (r : ℤ) * ((positionsIndex a.1 s u : ℤ) - positionsIndex a.1 s u')
  let C : ℤ := (t : ℤ) * ((y : ℤ) + large u - y' - large u')
  apply card_le_interval_from_quotients A q ((r : ℤ) * ((u : ℤ)-u')) C (t*B)
  · exact mul_ne_zero (by exact_mod_cast Nat.ne_of_gt hr)
      (sub_ne_zero.mpr (by exact_mod_cast huu'))
  · intro a ha
    rcases mem_inter.mp ha with ⟨hau,hau'⟩
    rcases mem_rawList_iff.mp hau with ⟨_,hd,_,_,j,_,_,hj,_⟩
    rcases mem_rawList_iff.mp hau' with ⟨_,_,_,_,j',_,_,hj',_⟩
    dsimp [q]
    rw [positions_index_eq (hpos a.1 hd) hj, positions_index_eq (hpos a.1 hd) hj']
    have hjZ : (remainderShift a.1 s : ℤ) + (a.1 : ℤ) * j = u := by
      exact_mod_cast hj
    have hjZ' : (remainderShift a.1 s : ℤ) + (a.1 : ℤ) * j' = u' := by
      exact_mod_cast hj'
    calc
      _ = (r : ℤ) * ((a.1 : ℤ) * j - (a.1 : ℤ) * j') := by ring
      _ = _ := by congr 1; omega
  · intro a ha
    rcases mem_inter.mp ha with ⟨hau,hau'⟩
    rcases mem_rawList_iff.mp hau with ⟨hbu,hd,_,_,j,_,_,hj,hland⟩
    rcases mem_rawList_iff.mp hau' with ⟨hbu',_,_,_,j',_,_,hj',hland'⟩
    dsimp [q,C]
    rw [positions_index_eq (hpos a.1 hd) hj, positions_index_eq (hpos a.1 hd) hj']
    have hdu : a.1 ∣ s+u := hj ▸ dvd_add_source_shift (hpos a.1 hd)
    have hdu' : a.1 ∣ s+u' := hj' ▸ dvd_add_source_shift (hpos a.1 hd)
    have huB := Nat.mul_le_mul_left t (hsmall a.1 hd u hbu hdu)
    have huB' := Nat.mul_le_mul_left t (hsmall a.1 hd u' hbu' hdu')
    rw [hsplit a.1 hd u hbu hdu] at hland
    rw [hsplit a.1 hd u' hbu' hdu'] at hland'
    have hlandZ : (a.2 : ℤ) + (t : ℤ) * ((y : ℤ) + (large u + small a.1 u)) = r*j := by
      exact_mod_cast hland
    have hlandZ' : (a.2 : ℤ) + (t : ℤ) * ((y' : ℤ) + (large u' + small a.1 u')) = r*j' := by
      exact_mod_cast hland'
    have huBZ : (t : ℤ) * small a.1 u ≤ (t : ℤ)*B := by exact_mod_cast huB
    have huBZ' : (t : ℤ) * small a.1 u' ≤ (t : ℤ)*B := by exact_mod_cast huB'
    push_cast
    constructor <;> nlinarith
  · intro a ha b hb hab
    apply Prod.ext hab
    have hat := (mem_inter.mp ha).1
    have hbt := (mem_inter.mp hb).1
    have hbt' : (a.1,b.2) ∈ rawList r t ds x₀ ell L s κ keep u y := by
      simpa only [hab] using hbt
    exact rawList_one_cell_per_word hpos hat hbt'

def list (r t : ℕ) (ds : Finset ℕ) (x₀ ell L s : ℕ)
    (κ : ℕ → ℕ → ℕ) (keep : ℕ → Prop) (u y : ℕ) :
    Finset (Fin (ds.card * (r*ell-r*x₀))) :=
  encodeList ds (r*x₀) (r*ell) (rawList r t ds x₀ ell L s κ keep u y)

theorem card_list (r t : ℕ) (ds : Finset ℕ) (x₀ ell L s : ℕ)
    (κ : ℕ → ℕ → ℕ) (keep : ℕ → Prop) (u y : ℕ) :
    (list r t ds x₀ ell L s κ keep u y).card =
      (rawList r t ds x₀ ell L s κ keep u y).card :=
  card_encode_list (rawList_subset _ _ _ _ _ _ _ _ _ _ _)

theorem list_one_read_per_cell {r t : ℕ} (ht : 0 < t) {ds : Finset ℕ}
    (hpos : ∀ d ∈ ds, 0 < d) {x₀ ell L s u y y' : ℕ}
    {κ : ℕ → ℕ → ℕ} {keep : ℕ → Prop} {a : Fin (ds.card*(r*ell-r*x₀))}
    (hy : a ∈ list r t ds x₀ ell L s κ keep u y)
    (hy' : a ∈ list r t ds x₀ ell L s κ keep u y') : y = y' := by
  rcases mem_map.mp hy with ⟨b,hb,hba⟩
  rcases mem_map.mp hy' with ⟨b',hb',hba'⟩
  have heq : b = b' := (cellsEncoding ds (r*x₀) (r*ell)).injective (hba.trans hba'.symm)
  subst b'
  exact rawList_one_read_per_cell ht hpos (by simpa using hb) (by simpa using hb')

theorem list_inter_le {r t : ℕ} (hr : 0 < r) {ds : Finset ℕ}
    (hpos : ∀ d ∈ ds, 0 < d)
    {x₀ ell L s u u' y y' B : ℕ} {κ : ℕ → ℕ → ℕ} {keep : ℕ → Prop}
    (huu' : u ≠ u') (large : ℕ → ℕ) (small : ℕ → ℕ → ℕ)
    (hsplit : ∀ d ∈ ds, ∀ v, keep v → d ∣ s + v → κ d v = large v + small d v)
    (hsmall : ∀ d ∈ ds, ∀ v, keep v → d ∣ s + v → small d v ≤ B) :
    (list r t ds x₀ ell L s κ keep u y ∩
      list r t ds x₀ ell L s κ keep u' y').card ≤ 2*(t*B)+1 := by
  unfold list
  rw [← encode_list_inter,
    card_encode_list ((inter_subset_left).trans (rawList_subset _ _ _ _ _ _ _ _ _ _ _))]
  exact rawList_inter_le hr hpos huu' large small hsplit hsmall

theorem rawList_empty_of_large_read {r t : ℕ} (ht : 0 < t) {ds : Finset ℕ}
    {x₀ ell L s u y : ℕ} {κ : ℕ → ℕ → ℕ} {keep : ℕ → Prop} (hy : r*L < y) :
    rawList r t ds x₀ ell L s κ keep u y = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro a ha
  rcases mem_rawList_iff.mp ha with ⟨_,_,_,_,j,_,hjL,_,hland⟩
  have hmul := Nat.mul_le_mul_left r hjL
  nlinarith

theorem list_empty_of_large_read {r t : ℕ} (ht : 0 < t) {ds : Finset ℕ}
    {x₀ ell L s u y : ℕ} {κ : ℕ → ℕ → ℕ} {keep : ℕ → Prop} (hy : r*L < y) :
    list r t ds x₀ ell L s κ keep u y = ∅ := by
  simp [list, rawList_empty_of_large_read ht hy, encodeList]
  ext a
  simp

def alphabet (r t : ℕ) (ds : Finset ℕ) (x₀ ell L s : ℕ)
    (κ : ℕ → ℕ → ℕ) (keep : ℕ → Prop) (u : ℕ) :
    Finset (Finset (Fin (ds.card*(r*ell-r*x₀)))) :=
  insert ∅ ((range (r*L+1)).image (list r t ds x₀ ell L s κ keep u))

theorem mem_alphabet_iff {r t : ℕ} (ht : 0 < t) {ds : Finset ℕ}
    {x₀ ell L s u : ℕ} {κ : ℕ → ℕ → ℕ} {keep : ℕ → Prop}
    {z : Finset (Fin (ds.card*(r*ell-r*x₀)))} :
    z ∈ alphabet r t ds x₀ ell L s κ keep u ↔
      ∃ y, z = list r t ds x₀ ell L s κ keep u y := by
  constructor
  · intro hz
    rcases mem_insert.mp hz with hz|hz
    · refine ⟨r*L+1,?_⟩
      rw [hz,list_empty_of_large_read ht (by omega : r*L < r*L+1)]
    · rcases mem_image.mp hz with ⟨y,_,hy⟩
      exact ⟨y,hy.symm⟩
  · rintro ⟨y,rfl⟩
    by_cases hy : y ≤ r*L
    · exact mem_insert_of_mem (mem_image.mpr ⟨y,mem_range.mpr (by omega),rfl⟩)
    · rw [list_empty_of_large_read ht (by omega : r*L < y)]
      exact mem_insert_self _ _

end LambertDigits.Certificates.PureDirectLists

#print axioms LambertDigits.Certificates.PureDirectLists.rawList_inter_le
#print axioms LambertDigits.Certificates.PureDirectLists.list_one_read_per_cell
#print axioms LambertDigits.Certificates.PureDirectLists.mem_alphabet_iff
