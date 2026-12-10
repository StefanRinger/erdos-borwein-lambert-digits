import LambertDigits.NumberFields.Galois.ResonanceLists
import LambertDigits.Arithmetic.Model.Recovery

/-!
# Whole-height lists for the void lower bound

The original physical coordinate is z=r*h−ρ. The void event concerns h,
so all r subcells are projected to ceil(z/r). Projection is injective on
each source list because that list has at most one entry per word. For
two different source lists the quotient argument needs the enlarged error
width B+r; no exact-physical-cell intersection is silently reused.
-/

noncomputable section
open Finset LambertDigits.Arithmetic.Model
open scoped BigOperators Classical

namespace LambertDigits.NumberFields.Galois.EmptyLists

def cellProjection (r : ℕ) (a : ℕ × ℕ) : ℕ × ℕ :=
  (a.1, coverIndex r a.2)

def rawList (r t : ℕ) (ds : Finset ℕ) (x₀ ell L s : ℕ)
    (κ : ℕ → ℕ → ℕ) (keep : ℕ → Prop) (u y : ℕ) : Finset (ℕ × ℕ) :=
  (PureLists.rawList r t ds x₀ ell L s κ keep u y).image (cellProjection r)

theorem mem_rawList_iff {r t : ℕ} {ds : Finset ℕ} {x₀ ell L s u y a h : ℕ}
    {κ : ℕ → ℕ → ℕ} {keep : ℕ → Prop} :
    (a, h) ∈ rawList r t ds x₀ ell L s κ keep u y ↔
      ∃ z, (a, z) ∈ PureLists.rawList r t ds x₀ ell L s κ keep u y ∧
        coverIndex r z = h := by
  constructor
  · intro hh
    obtain ⟨⟨b, z⟩, hz, he⟩ := Finset.mem_image.mp hh
    have hb : b = a := congrArg Prod.fst he
    subst b
    exact ⟨z, hz, congrArg Prod.snd he⟩
  · rintro ⟨z, hz, he⟩
    exact Finset.mem_image.mpr ⟨(a, z), hz, Prod.ext rfl he⟩

theorem one_cell_per_word {r t : ℕ} {ds : Finset ℕ}
    (hpos : ∀ a ∈ ds, 0 < a) {x₀ ell L s u y a h h' : ℕ}
    {κ : ℕ → ℕ → ℕ} {keep : ℕ → Prop}
    (hh : (a, h) ∈ rawList r t ds x₀ ell L s κ keep u y)
    (hh' : (a, h') ∈ rawList r t ds x₀ ell L s κ keep u y) : h = h' := by
  obtain ⟨z, hz, he⟩ := mem_rawList_iff.mp hh
  obtain ⟨z', hz', he'⟩ := mem_rawList_iff.mp hh'
  have hzz := LambertDigits.Certificates.PureDirectLists.rawList_one_cell_per_word hpos hz hz'
  rw [← he, ← he', hzz]

theorem cellProjection_injOn {r t : ℕ} {ds : Finset ℕ}
    (hpos : ∀ a ∈ ds, 0 < a) (x₀ ell L s : ℕ)
    (κ : ℕ → ℕ → ℕ) (keep : ℕ → Prop) (u y : ℕ) :
    Set.InjOn (cellProjection r)
      (PureLists.rawList r t ds x₀ ell L s κ keep u y : Set (ℕ × ℕ)) := by
  intro a ha b hb he
  change a ∈ PureLists.rawList r t ds x₀ ell L s κ keep u y at ha
  change b ∈ PureLists.rawList r t ds x₀ ell L s κ keep u y at hb
  have hab := congrArg (fun x : ℕ × ℕ => x.1) he
  change a.1 = b.1 at hab
  apply Prod.ext hab
  have hb' : (a.1, b.2) ∈ PureLists.rawList r t ds x₀ ell L s κ keep u y := by
    simpa only [hab, Prod.mk.eta] using hb
  exact LambertDigits.Certificates.PureDirectLists.rawList_one_cell_per_word hpos ha hb'

theorem card_rawList {r t : ℕ} {ds : Finset ℕ}
    (hpos : ∀ a ∈ ds, 0 < a) (x₀ ell L s : ℕ)
    (κ : ℕ → ℕ → ℕ) (keep : ℕ → Prop) (u y : ℕ) :
    (rawList r t ds x₀ ell L s κ keep u y).card =
      (PureLists.rawList r t ds x₀ ell L s κ keep u y).card :=
  Finset.card_image_of_injOn (cellProjection_injOn hpos x₀ ell L s κ keep u y)

theorem rawList_subset {r : ℕ} (hr : 0 < r) (t : ℕ) (ds : Finset ℕ)
    (x₀ ell L s : ℕ) (κ : ℕ → ℕ → ℕ) (keep : ℕ → Prop) (u y : ℕ) :
    rawList r t ds x₀ ell L s κ keep u y ⊆ cells ds x₀ ell := by
  rintro ⟨a, h⟩ hh
  obtain ⟨z, hz, he⟩ := mem_rawList_iff.mp hh
  obtain ⟨_, ha, hz0, hz1, _⟩ := PureLists.mem_rawList_iff.mp hz
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hlow : x₀ < coverIndex r z := by
    apply Nat.lt_ceil.mpr
    rw [lt_div_iff₀ hrR]
    exact_mod_cast (by simpa only [Nat.mul_comm] using hz0 : x₀ * r < z)
  have hhigh : coverIndex r z ≤ ell := by
    apply Nat.ceil_le.mpr
    rw [div_le_iff₀ hrR]
    exact_mod_cast (by simpa only [Nat.mul_comm] using hz1 : z ≤ ell * r)
  simpa only [cells, mem_product, mem_Ioc, he] using And.intro ha (And.intro hlow hhigh)

theorem same_height_coordinate_bounds {r z z' : ℕ} (hr : 0 < r)
    (hh : coverIndex r z = coverIndex r z') :
    -(r : ℤ) ≤ (z : ℤ) - z' ∧ (z : ℤ) - z' ≤ r := by
  have hz := mul_cover_index_eq_remainder_shift hr (Nat.ModEq.refl z)
  have hz' := mul_cover_index_eq_remainder_shift hr (Nat.ModEq.refl z')
  rw [hh] at hz
  have ha := remainder_shift_lt hr z
  have hb := remainder_shift_lt hr z'
  omega

/-- The existing quotient-cardinality theorem is used with the extra
subcell uncertainty r. The dilation/source identity is unchanged. -/
theorem rawList_inter_le {r t : ℕ} (hr : 0 < r) {ds : Finset ℕ}
    (hpos : ∀ a ∈ ds, 0 < a)
    {x₀ ell L s u u' y y' B : ℕ} {κ : ℕ → ℕ → ℕ} {keep : ℕ → Prop}
    (huu' : u ≠ u') (large : ℕ → ℕ) (small : ℕ → ℕ → ℕ)
    (hsplit : ∀ a ∈ ds, ∀ v, keep v → a ∣ s + v → κ a v = large v + small a v)
    (hsmall : ∀ a ∈ ds, ∀ v, keep v → a ∣ s + v → small a v ≤ B) :
    (rawList r t ds x₀ ell L s κ keep u y ∩
      rawList r t ds x₀ ell L s κ keep u' y').card ≤ 2 * (B + r) + 1 := by
  let A := rawList r t ds x₀ ell L s κ keep u y ∩
    rawList r t ds x₀ ell L s κ keep u' y'
  let q : ℕ × ℕ → ℤ := fun a =>
    (r : ℤ) * ((positionsIndex a.1 s u : ℤ) - positionsIndex a.1 s u')
  let center : ℤ := (t : ℤ) * ((y : ℤ) - y') + large u - large u'
  apply card_le_interval_from_quotients A q ((r : ℤ) * ((u : ℤ) - u')) center (B + r)
  · exact mul_ne_zero (by exact_mod_cast hr.ne')
      (sub_ne_zero.mpr (by exact_mod_cast huu'))
  · intro a ha
    obtain ⟨z, hz, _⟩ := mem_rawList_iff.mp (mem_inter.mp ha).1
    obtain ⟨z', hz', _⟩ := mem_rawList_iff.mp (mem_inter.mp ha).2
    obtain ⟨_, hd, _, _, j, _, _, hj, _⟩ := PureLists.mem_rawList_iff.mp hz
    obtain ⟨_, _, _, _, j', _, _, hj', _⟩ := PureLists.mem_rawList_iff.mp hz'
    dsimp only [q]
    rw [positions_index_eq (hpos a.1 hd) hj, positions_index_eq (hpos a.1 hd) hj']
    have h1 : (remainderShift a.1 s : ℤ) + (a.1 : ℤ) * j = u := by exact_mod_cast hj
    have h2 : (remainderShift a.1 s : ℤ) + (a.1 : ℤ) * j' = u' := by exact_mod_cast hj'
    calc
      _ = (r : ℤ) * ((a.1 : ℤ) * j - (a.1 : ℤ) * j') := by ring
      _ = _ := by congr 1; omega
  · intro a ha
    obtain ⟨z, hz, hheight⟩ := mem_rawList_iff.mp (mem_inter.mp ha).1
    obtain ⟨z', hz', hheight'⟩ := mem_rawList_iff.mp (mem_inter.mp ha).2
    have hdiff := same_height_coordinate_bounds hr (hheight.trans hheight'.symm)
    obtain ⟨hu, hd, _, _, j, _, _, hj, hland⟩ := PureLists.mem_rawList_iff.mp hz
    obtain ⟨hu', _, _, _, j', _, _, hj', hland'⟩ := PureLists.mem_rawList_iff.mp hz'
    have hdu : a.1 ∣ s + u := hj ▸ dvd_add_source_shift (hpos a.1 hd)
    have hdu' : a.1 ∣ s + u' := hj' ▸ dvd_add_source_shift (hpos a.1 hd)
    rw [hsplit a.1 hd u hu hdu] at hland
    rw [hsplit a.1 hd u' hu' hdu'] at hland'
    have h1 : (z : ℤ) + (t : ℤ) * y + (large u + small a.1 u : ℕ) = r * j := by
      exact_mod_cast hland
    have h2 : (z' : ℤ) + (t : ℤ) * y' + (large u' + small a.1 u' : ℕ) = r * j' := by
      exact_mod_cast hland'
    have hb : (small a.1 u : ℤ) ≤ B := by exact_mod_cast hsmall a.1 hd u hu hdu
    have hb' : (small a.1 u' : ℤ) ≤ B := by exact_mod_cast hsmall a.1 hd u' hu' hdu'
    dsimp only [q, center]
    rw [positions_index_eq (hpos a.1 hd) hj, positions_index_eq (hpos a.1 hd) hj']
    push_cast at h1 h2 ⊢
    constructor <;> nlinarith only [h1, h2, hdiff.1, hdiff.2, hb, hb',
      Int.natCast_nonneg (small a.1 u), Int.natCast_nonneg (small a.1 u')]
  · intro a ha b hb he
    apply Prod.ext he
    have hb' : (a.1, b.2) ∈ rawList r t ds x₀ ell L s κ keep u y := by
      simpa only [he] using (mem_inter.mp hb).1
    exact one_cell_per_word hpos (mem_inter.mp ha).1 hb'

def list (r t : ℕ) (ds : Finset ℕ) (x₀ ell L s : ℕ)
    (κ : ℕ → ℕ → ℕ) (keep : ℕ → Prop) (u y : ℕ) :
    Finset (Fin (ds.card * (ell - x₀))) :=
  encodeList ds x₀ ell (rawList r t ds x₀ ell L s κ keep u y)

theorem card_list {r t : ℕ} (hr : 0 < r) {ds : Finset ℕ}
    (hpos : ∀ a ∈ ds, 0 < a) (x₀ ell L s : ℕ)
    (κ : ℕ → ℕ → ℕ) (keep : ℕ → Prop) (u y : ℕ) :
    (list r t ds x₀ ell L s κ keep u y).card =
      (PureLists.rawList r t ds x₀ ell L s κ keep u y).card := by
  unfold list
  rw [card_encode_list (rawList_subset hr t ds x₀ ell L s κ keep u y)]
  exact card_rawList hpos x₀ ell L s κ keep u y

theorem list_inter_le {r t : ℕ} (hr : 0 < r) {ds : Finset ℕ}
    (hpos : ∀ a ∈ ds, 0 < a)
    {x₀ ell L s u u' y y' B : ℕ} {κ : ℕ → ℕ → ℕ} {keep : ℕ → Prop}
    (huu' : u ≠ u') (large : ℕ → ℕ) (small : ℕ → ℕ → ℕ)
    (hsplit : ∀ a ∈ ds, ∀ v, keep v → a ∣ s + v → κ a v = large v + small a v)
    (hsmall : ∀ a ∈ ds, ∀ v, keep v → a ∣ s + v → small a v ≤ B) :
    (list r t ds x₀ ell L s κ keep u y ∩
      list r t ds x₀ ell L s κ keep u' y').card ≤ 2 * (B + r) + 1 := by
  unfold list
  rw [← encode_list_inter,
    card_encode_list ((inter_subset_left).trans (rawList_subset hr t ds x₀ ell L s κ keep u y))]
  exact rawList_inter_le hr hpos huu' large small hsplit hsmall

theorem rawList_empty_of_large_read {r t : ℕ} (ht : 0 < t) {ds : Finset ℕ}
    {x₀ ell L s u y : ℕ} {κ : ℕ → ℕ → ℕ} {keep : ℕ → Prop}
    (hy : r * L < y) : rawList r t ds x₀ ell L s κ keep u y = ∅ := by
  unfold rawList PureLists.rawList
  rw [LambertDigits.Certificates.PureDirectLists.rawList_empty_of_large_read (by omega : 0 < (1 : ℕ))
    (by nlinarith : r * L < t * y), Finset.image_empty]

theorem list_empty_of_large_read {r t : ℕ} (ht : 0 < t) {ds : Finset ℕ}
    {x₀ ell L s u y : ℕ} {κ : ℕ → ℕ → ℕ} {keep : ℕ → Prop}
    (hy : r * L < y) : list r t ds x₀ ell L s κ keep u y = ∅ := by
  rw [list, rawList_empty_of_large_read ht hy, encode_list_empty]

def alphabet (r t : ℕ) (ds : Finset ℕ) (x₀ ell L s : ℕ)
    (κ : ℕ → ℕ → ℕ) (keep : ℕ → Prop) (u : ℕ) :
    Finset (Finset (Fin (ds.card * (ell - x₀)))) :=
  insert ∅ ((range (r * L + 1)).image (list r t ds x₀ ell L s κ keep u))

theorem mem_alphabet_iff {r t : ℕ} (ht : 0 < t) {ds : Finset ℕ}
    {x₀ ell L s u : ℕ} {κ : ℕ → ℕ → ℕ} {keep : ℕ → Prop}
    {z : Finset (Fin (ds.card * (ell - x₀)))} :
    z ∈ alphabet r t ds x₀ ell L s κ keep u ↔
      ∃ y, z = list r t ds x₀ ell L s κ keep u y := by
  constructor
  · intro hz
    rcases mem_insert.mp hz with hz | hz
    · exact ⟨r * L + 1, hz.trans (list_empty_of_large_read ht (by omega)).symm⟩
    · obtain ⟨y, _, hy⟩ := mem_image.mp hz
      exact ⟨y, hy.symm⟩
  · rintro ⟨y, rfl⟩
    by_cases hy : y ≤ r * L
    · exact mem_insert_of_mem (mem_image.mpr ⟨y, mem_range.mpr (by omega), rfl⟩)
    · rw [list_empty_of_large_read ht (by omega : r * L < y)]
      exact mem_insert_self _ _

/-- There can be r different physical subcell hits after projection, so
the original one-read atom lemma is deliberately not reused unchanged. -/
theorem raw_read_fiber_card_le {r t : ℕ} (hr : 0 < r) (ht : 0 < t)
    {ds : Finset ℕ} (hpos : ∀ a ∈ ds, 0 < a)
    (x₀ ell L s : ℕ) (κ : ℕ → ℕ → ℕ) (keep : ℕ → Prop)
    (u a h : ℕ) (T : Finset ℕ) :
    (T.filter (fun y => (a, h) ∈ rawList r t ds x₀ ell L s κ keep u y)).card ≤ r := by
  let H := T.filter (fun y => (a, h) ∈ rawList r t ds x₀ ell L s κ keep u y)
  have hex (y : ℕ) (hy : y ∈ H) : ∃ z,
      (a, z) ∈ PureLists.rawList r t ds x₀ ell L s κ keep u y ∧
        coverIndex r z = h := mem_rawList_iff.mp (mem_filter.mp hy).2
  let z (y : ℕ) : ℕ := if hy : y ∈ H then Classical.choose (hex y hy) else 0
  have hz (y : ℕ) (hy : y ∈ H) :
      (a, z y) ∈ PureLists.rawList r t ds x₀ ell L s κ keep u y ∧
        coverIndex r (z y) = h := by
    dsimp only [z]
    rw [dif_pos hy]
    exact Classical.choose_spec (hex y hy)
  have hcard : H.card ≤ (Finset.range r).card := by
    apply Finset.card_le_card_of_injOn (fun y => remainderShift r (z y))
    · intro y hy
      exact mem_range.mpr (remainder_shift_lt hr (z y))
    · intro y hy y' hy' he
      have hzy := hz y hy
      have hzy' := hz y' hy'
      have hz1 := mul_cover_index_eq_remainder_shift hr (Nat.ModEq.refl (z y))
      have hz2 := mul_cover_index_eq_remainder_shift hr (Nat.ModEq.refl (z y'))
      rw [hzy.2] at hz1
      rw [hzy'.2] at hz2
      change remainderShift r (z y) = remainderShift r (z y') at he
      rw [he] at hz1
      have hzz : z y = z y' := Nat.add_right_cancel (hz1.symm.trans hz2)
      have hyraw := hzy.1
      rw [hzz] at hyraw
      have hread := LambertDigits.Certificates.PureDirectLists.rawList_one_read_per_cell
        (by omega : 0 < (1 : ℕ)) hpos hyraw hzy'.1
      exact Nat.eq_of_mul_eq_mul_left ht hread
  simpa only [Finset.card_range] using hcard

theorem read_fiber_card_le {r t : ℕ} (hr : 0 < r) (ht : 0 < t)
    {ds : Finset ℕ} (hpos : ∀ a ∈ ds, 0 < a)
    (x₀ ell L s : ℕ) (κ : ℕ → ℕ → ℕ) (keep : ℕ → Prop)
    (u : ℕ) (a : Fin (ds.card * (ell - x₀))) (T : Finset ℕ) :
    (T.filter (fun y => a ∈ list r t ds x₀ ell L s κ keep u y)).card ≤ r := by
  simp only [list, mem_encode_list_iff]
  exact raw_read_fiber_card_le hr ht hpos x₀ ell L s κ keep u
    (((cellsEncoding ds x₀ ell).symm a).val.1)
    (((cellsEncoding ds x₀ ell).symm a).val.2) T

theorem geometry_of_split {S : Type} [Fintype S] {r t k I mStar B : ℕ}
    (hr : 0 < r) (ht : 0 < t) {ds : Finset ℕ} (hpos : ∀ a ∈ ds, 0 < a)
    {x₀ ell L : ℕ} (sValue : S → ℕ) (κ : S → ℕ → ℕ → ℕ)
    (keep : S → ℕ → Prop) (large : S → ℕ → ℕ) (small : S → ℕ → ℕ → ℕ)
    (F : ReadField S (ds.card * (ell - x₀)) k) (m : S → Fin k → ℕ)
    (hzul : ∀ s i, F.admissible s i = alphabet r t ds x₀ ell L (sValue s) (κ s) (keep s) i.val)
    (hm : ∀ s i, listsMultiplicity ds L (sValue s) (keep s) i.val ≤ m s i)
    (hsum : ∀ s, ∑ i, m s i ≤ I) (hone : ∀ s i, m s i ≤ mStar)
    (hsplit : ∀ s a, a ∈ ds → ∀ v, keep s v → a ∣ sValue s + v →
      κ s a v = large s v + small s a v)
    (hsmall : ∀ s a, a ∈ ds → ∀ v, keep s v → a ∣ sValue s + v → small s a v ≤ B) :
    Geometry F I (2 * (B + r) + 1) mStar m := by
  constructor
  · intro s i z hz
    rw [hzul] at hz
    obtain ⟨y, rfl⟩ := (mem_alphabet_iff ht).mp hz
    rw [card_list hr hpos]
    exact (LambertDigits.Certificates.PureDirectLists.card_rawList_le _ _ _ _ _ _ _ _ _ _ _).trans (hm s i)
  · exact hsum
  · exact hone
  · intro s i j hij z hz z' hz'
    rw [hzul] at hz hz'
    obtain ⟨y, rfl⟩ := (mem_alphabet_iff ht).mp hz
    obtain ⟨y', rfl⟩ := (mem_alphabet_iff ht).mp hz'
    exact list_inter_le hr hpos (fun he => hij (Fin.ext he))
      (large s) (small s) (hsplit s) (hsmall s)
  · omega

end LambertDigits.NumberFields.Galois.EmptyLists

#print axioms LambertDigits.NumberFields.Galois.EmptyLists.card_list
#print axioms LambertDigits.NumberFields.Galois.EmptyLists.list_inter_le
#print axioms LambertDigits.NumberFields.Galois.EmptyLists.read_fiber_card_le
#print axioms LambertDigits.NumberFields.Galois.EmptyLists.geometry_of_split
