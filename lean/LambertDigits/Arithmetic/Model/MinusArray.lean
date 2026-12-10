import LambertDigits.Arithmetic.Model.Array

/-! # Deterministic target lists for n−ω(n)

Cells, incidences and deletion rules are unchanged. Natural subtraction
is exact on read cells: x>x₀ implies x>0, so the landing relation is
x+y+κ(d,t)=j.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Arithmetic.Model
set_option backward.isDefEq.respectTransparency false

def rawMinusTargetList (ds : Finset ℕ) (x₀ ell L s : ℕ)
    (κ : ℕ → ℕ → ℕ) (retained : ℕ → Prop) (t y : ℕ) : Finset (ℕ × ℕ) :=
  if retained t then
    ((shiftIncidences ds L s t).image
      (fun dj => (dj.1, dj.2 - (y + κ dj.1 t)))).filter
        (fun dx => dx ∈ cells ds x₀ ell)
  else ∅

theorem raw_minus_target_list_subset (ds : Finset ℕ) (x₀ ell L s : ℕ)
    (κ : ℕ → ℕ → ℕ) (retained : ℕ → Prop) (t y : ℕ) :
    rawMinusTargetList ds x₀ ell L s κ retained t y ⊆ cells ds x₀ ell := by
  intro a ha
  unfold rawMinusTargetList at ha
  split_ifs at ha with h
  · exact (mem_filter.mp ha).2
  · simp at ha

theorem raw_minus_target_list_excluded (ds : Finset ℕ) (x₀ ell L s : ℕ)
    (κ : ℕ → ℕ → ℕ) (retained : ℕ → Prop) {t : ℕ}
    (ht : ¬ retained t) (y : ℕ) :
    rawMinusTargetList ds x₀ ell L s κ retained t y = ∅ := by
  simp [rawMinusTargetList, ht]

theorem card_raw_minus_target_list_le (ds : Finset ℕ) (x₀ ell L s : ℕ)
    (κ : ℕ → ℕ → ℕ) (retained : ℕ → Prop) (t y : ℕ) :
    (rawMinusTargetList ds x₀ ell L s κ retained t y).card ≤
      listsMultiplicity ds L s retained t := by
  unfold rawMinusTargetList listsMultiplicity
  split_ifs
  · exact (card_filter_le _ _).trans (card_image_le)
  · simp

theorem mem_raw_minus_target_list_iff {ds : Finset ℕ} {x₀ ell L s t y d x : ℕ}
    {κ : ℕ → ℕ → ℕ} {retained : ℕ → Prop} :
    (d, x) ∈ rawMinusTargetList ds x₀ ell L s κ retained t y ↔
      retained t ∧ d ∈ ds ∧ x₀ < x ∧ x ≤ ell ∧
        ∃ j, 1 ≤ j ∧ j ≤ L ∧ sourceShift d s j = t ∧ x + y + κ d t = j := by
  by_cases hb : retained t
  · simp only [rawMinusTargetList, if_pos hb, mem_filter, mem_image,
      shiftIncidences, incidences, cells, mem_product, mem_Icc, mem_Ioc]
    constructor
    · rintro ⟨⟨⟨d', j⟩, ⟨⟨hd, hj⟩, ht⟩, heq⟩, hcell⟩
      have hd' : d' = d := congrArg Prod.fst heq
      subst d'
      refine ⟨hb, hcell.1, hcell.2.1, hcell.2.2,
        j, hj.1, hj.2, ht, ?_⟩
      have hh := congrArg Prod.snd heq
      dsimp only at hh
      omega
    · rintro ⟨_, hd, hx₀, hxell, j, hj₁, hjL, ht, hx⟩
      refine ⟨⟨(d, j), ⟨⟨hd, hj₁, hjL⟩, ht⟩, ?_⟩, hd, hx₀, hxell⟩
      simp only [Prod.mk.injEq, true_and]
      omega
  · simp [rawMinusTargetList, hb]

/-- For each hypothetical value, a source hits at most one cell in each word. -/
theorem minus_one_cell_per_word {ds : Finset ℕ} (hpos : ∀ d ∈ ds, 0 < d)
    {x₀ ell L s t y d x x' : ℕ} {κ : ℕ → ℕ → ℕ} {retained : ℕ → Prop}
    (hx : (d, x) ∈ rawMinusTargetList ds x₀ ell L s κ retained t y)
    (hx' : (d, x') ∈ rawMinusTargetList ds x₀ ell L s κ retained t y) : x = x' := by
  rcases mem_raw_minus_target_list_iff.mp hx with ⟨_, hd, _, _, j, _, _, ht, hland⟩
  rcases mem_raw_minus_target_list_iff.mp hx' with ⟨_, _, _, _, j', _, _, ht', hland'⟩
  have hj := source_shift_injective (hpos d hd) s (ht.trans ht'.symm)
  rw [← hj] at hland'
  omega

/-- For a fixed source and cell there is at most one hypothetical reading
value. After projection, this statement gives the atom bound. -/
theorem minus_one_read_value_per_cell {ds : Finset ℕ} (hpos : ∀ d ∈ ds, 0 < d)
    {x₀ ell L s t y y' d x : ℕ} {κ : ℕ → ℕ → ℕ} {retained : ℕ → Prop}
    (hy : (d, x) ∈ rawMinusTargetList ds x₀ ell L s κ retained t y)
    (hy' : (d, x) ∈ rawMinusTargetList ds x₀ ell L s κ retained t y') : y = y' := by
  rcases mem_raw_minus_target_list_iff.mp hy with ⟨_, hd, _, _, j, _, _, ht, hland⟩
  rcases mem_raw_minus_target_list_iff.mp hy' with ⟨_, _, _, _, j', _, _, ht', hland'⟩
  have hj := source_shift_injective (hpos d hd) s (ht.trans ht'.symm)
  omega

theorem hypothetical_minus_codegree {ds : Finset ℕ} (hpos : ∀ d ∈ ds, 0 < d)
    {x₀ ell L s t t' y y' B : ℕ} {κ : ℕ → ℕ → ℕ}
    {retained : ℕ → Prop} (htt' : t ≠ t')
    (gross : ℕ → ℕ) (klein : ℕ → ℕ → ℕ)
    (hsplit : ∀ d ∈ ds, ∀ v, retained v → d ∣ s + v →
      κ d v = gross v + klein d v)
    (hklein : ∀ d ∈ ds, ∀ v, retained v → d ∣ s + v → klein d v ≤ B) :
    ((rawMinusTargetList ds x₀ ell L s κ retained t y) ∩
      (rawMinusTargetList ds x₀ ell L s κ retained t' y')).card ≤ 2 * B + 1 := by
  let A := (rawMinusTargetList ds x₀ ell L s κ retained t y) ∩
      (rawMinusTargetList ds x₀ ell L s κ retained t' y')
  let q : ℕ × ℕ → ℤ := fun a =>
    (positionsIndex a.1 s t : ℤ) - (positionsIndex a.1 s t' : ℤ)
  let C : ℤ := (y : ℤ) + gross t - y' - gross t'
  apply card_le_interval_from_quotients A q ((t : ℤ) - t') C B
  · exact sub_ne_zero.mpr (by exact_mod_cast htt')
  · intro a ha
    rcases mem_inter.mp ha with ⟨hat, hat'⟩
    rcases mem_raw_minus_target_list_iff.mp hat with ⟨_, hd, _, _, j, _, _, hj, _⟩
    rcases mem_raw_minus_target_list_iff.mp hat' with ⟨_, _, _, _, j', _, _, hj', _⟩
    dsimp [q]
    rw [positions_index_eq (hpos a.1 hd) hj, positions_index_eq (hpos a.1 hd) hj']
    dsimp [sourceShift] at hj hj'
    have hjZ : (remainderShift a.1 s : ℤ) + (a.1 : ℤ) * j = t := by
      exact_mod_cast hj
    have hjZ' : (remainderShift a.1 s : ℤ) + (a.1 : ℤ) * j' = t' := by
      exact_mod_cast hj'
    nlinarith
  · intro a ha
    rcases mem_inter.mp ha with ⟨hat, hat'⟩
    rcases mem_raw_minus_target_list_iff.mp hat with ⟨hbt, hd, _, _, j, _, _, hj, hland⟩
    rcases mem_raw_minus_target_list_iff.mp hat' with ⟨hbt', _, _, _, j', _, _, hj', hland'⟩
    dsimp [q, C]
    rw [positions_index_eq (hpos a.1 hd) hj, positions_index_eq (hpos a.1 hd) hj']
    have hdt : a.1 ∣ s + t := hj ▸ dvd_add_source_shift (hpos a.1 hd)
    have hdt' : a.1 ∣ s + t' := hj' ▸ dvd_add_source_shift (hpos a.1 hd)
    have htB := hklein a.1 hd t hbt hdt
    have htB' := hklein a.1 hd t' hbt' hdt'
    rw [hsplit a.1 hd t hbt hdt] at hland
    rw [hsplit a.1 hd t' hbt' hdt'] at hland'
    omega
  · intro a ha b hb hab
    apply Prod.ext hab
    have hat := (mem_inter.mp ha).1
    have hbt := (mem_inter.mp hb).1
    have hbt' : (a.1, b.2) ∈ rawMinusTargetList ds x₀ ell L s κ retained t y := by
      simpa only [hab] using hbt
    exact minus_one_cell_per_word hpos hat hbt'

theorem omega_hypothetical_minus_codegree {ds full : Finset ℕ} {D : ℕ}
    (hpos : ∀ d ∈ ds, 0 < d) (hbound : ∀ d ∈ ds, d ≤ D)
    {x₀ ell L s t t' y y' m₁ B₁ : ℕ} {gut : Prop} (A : ℕ → ℕ)
    (hA : ∀ v, A v ≠ 0)
    (hdA : ∀ d ∈ ds, ∀ v, d ∣ s + v → d ∣ A v) (htt' : t ≠ t') :
    ((rawMinusTargetList ds x₀ ell L s (fun d v => omega (A v / d))
      (arithRetained gut full D s m₁ B₁ A) t y) ∩
     (rawMinusTargetList ds x₀ ell L s (fun d v => omega (A v / d))
      (arithRetained gut full D s m₁ B₁ A) t' y')).card ≤ 2 * B₁ + 1 := by
  apply hypothetical_minus_codegree hpos htt'
    (fun v => (largePrimeFactors D (A v)).card)
    (fun d v => (smallPrimeFactors D (A v / d)).card)
  · intro d hd v _ hdv
    exact omega_div_split (hA v) (hpos d hd) (hdA d hd v hdv) (hbound d hd)
  · intro d hd v hv hdv
    exact (small_prime_factors_card_div_le (hA v) (hdA d hd v hdv)).trans hv.2.2

def minusTargetList (ds : Finset ℕ) (x₀ ell L s : ℕ)
    (κ : ℕ → ℕ → ℕ) (retained : ℕ → Prop) (t y : ℕ) :
    Finset (Fin (ds.card * (ell - x₀))) :=
  encodeList ds x₀ ell (rawMinusTargetList ds x₀ ell L s κ retained t y)

theorem minus_target_list_one_read_value {ds : Finset ℕ} (hpos : ∀ d ∈ ds, 0 < d)
    {x₀ ell L s t y y' : ℕ} {κ : ℕ → ℕ → ℕ} {retained : ℕ → Prop}
    {a : Fin (ds.card * (ell - x₀))}
    (hy : a ∈ minusTargetList ds x₀ ell L s κ retained t y)
    (hy' : a ∈ minusTargetList ds x₀ ell L s κ retained t y') : y = y' := by
  rcases mem_map.mp hy with ⟨b, hb, hba⟩
  rcases mem_map.mp hy' with ⟨b', hb', hba'⟩
  have heq : b = b' := (cellsEncoding ds x₀ ell).injective (hba.trans hba'.symm)
  subst b'
  exact minus_one_read_value_per_cell hpos (by simpa using hb) (by simpa using hb')

theorem card_minus_target_list (ds : Finset ℕ) (x₀ ell L s : ℕ)
    (κ : ℕ → ℕ → ℕ) (retained : ℕ → Prop) (t y : ℕ) :
    (minusTargetList ds x₀ ell L s κ retained t y).card =
      (rawMinusTargetList ds x₀ ell L s κ retained t y).card :=
  card_encode_list (raw_minus_target_list_subset ds x₀ ell L s κ retained t y)

theorem raw_minus_target_list_empty_from {ds : Finset ℕ} {x₀ ell L s t y : ℕ}
    {κ : ℕ → ℕ → ℕ} {retained : ℕ → Prop} (hy : L < y) :
    rawMinusTargetList ds x₀ ell L s κ retained t y = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro a ha
  rcases mem_raw_minus_target_list_iff.mp ha with ⟨_, _, hx0, hxell, j, hj1, hjL, ht, hx⟩
  omega

theorem minus_target_list_empty_from {ds : Finset ℕ} {x₀ ell L s t y : ℕ}
    {κ : ℕ → ℕ → ℕ} {retained : ℕ → Prop} (hy : L < y) :
    minusTargetList ds x₀ ell L s κ retained t y = ∅ := by
  simp [minusTargetList, raw_minus_target_list_empty_from hy]

/-- The finite alphabet contains exactly the images of all natural reading
values. The empty list is retained even for deleted initial classes. -/
def minusAdmissibleLists (ds : Finset ℕ) (x₀ ell L s : ℕ)
    (κ : ℕ → ℕ → ℕ) (retained : ℕ → Prop) (t : ℕ) :
    Finset (Finset (Fin (ds.card * (ell - x₀)))) :=
  insert ∅ ((range (L + 1)).image (minusTargetList ds x₀ ell L s κ retained t))

theorem mem_minus_admissible_lists_iff {ds : Finset ℕ} {x₀ ell L s t : ℕ}
    {κ : ℕ → ℕ → ℕ} {retained : ℕ → Prop}
    {z : Finset (Fin (ds.card * (ell - x₀)))} :
    z ∈ minusAdmissibleLists ds x₀ ell L s κ retained t ↔
      ∃ y, z = minusTargetList ds x₀ ell L s κ retained t y := by
  constructor
  · intro hz
    rcases mem_insert.mp hz with hz | hz
    · refine ⟨L + 1, ?_⟩
      rw [hz, minus_target_list_empty_from (by omega : L < L + 1)]
    · rcases mem_image.mp hz with ⟨y, _, hy⟩
      exact ⟨y, hy.symm⟩
  · rintro ⟨y, rfl⟩
    by_cases hy : y ≤ L
    · exact mem_insert_of_mem (mem_image.mpr ⟨y, mem_range.mpr (by omega), rfl⟩)
    · rw [minus_target_list_empty_from (by omega : L < y)]
      exact mem_insert_self _ _

/-- The fully deterministic transfer to the required geometry interface.
The probability laws may be arbitrary, provided that their admissible
lists are those constructed here. -/
theorem geometry_arithmetic_minus_array {S : Type} [Fintype S]
    {ds full : Finset ℕ} {D x₀ ell L m₁ B₁ : ℕ}
    (hpos : ∀ d ∈ ds, 0 < d) (hbound : ∀ d ∈ ds, d ≤ D) (hsub : ds ⊆ full)
    (sWert : S → ℕ) (gut : S → Prop) (A : S → ℕ → ℕ)
    (hA : ∀ s v, A s v ≠ 0)
    (hdA : ∀ s d, d ∈ ds → ∀ v, d ∣ sWert s + v → d ∣ A s v)
    (F : ReadField S (ds.card * (ell - x₀)) (D * (L + 1) + 1))
    (hzul : ∀ s i, F.admissible s i =
      minusAdmissibleLists ds x₀ ell L (sWert s) (fun d v => omega (A s v / d))
        (arithRetained (gut s) full D (sWert s) m₁ B₁ (A s)) i.val) :
    Geometry F (ds.card * L) (2 * B₁ + 1) m₁
      (fun s i => listsMultiplicity ds L (sWert s)
        (arithRetained (gut s) full D (sWert s) m₁ B₁ (A s)) i.val) := by
  constructor
  · intro s i z hz
    rw [hzul s i] at hz
    obtain ⟨y, rfl⟩ := mem_minus_admissible_lists_iff.mp hz
    rw [card_minus_target_list]
    exact card_raw_minus_target_list_le _ _ _ _ _ _ _ _ _
  · intro s
    simpa only [Fin.sum_univ_eq_sum_range] using
      sum_lists_multiplicity_le ds (range (D * (L + 1) + 1)) L (sWert s)
        (arithRetained (gut s) full D (sWert s) m₁ B₁ (A s))
  · intro s i
    exact lists_multiplicity_le_to_deletion hpos hsub L (sWert s) m₁
      (arithRetained (gut s) full D (sWert s) m₁ B₁ (A s))
      (fun _ ht => ht.2.1) i.val
  · intro s i j hij z hz z' hz'
    rw [hzul s i] at hz
    rw [hzul s j] at hz'
    obtain ⟨y, rfl⟩ := mem_minus_admissible_lists_iff.mp hz
    obtain ⟨y', rfl⟩ := mem_minus_admissible_lists_iff.mp hz'
    unfold minusTargetList
    rw [← encode_list_inter]
    rw [card_encode_list ((inter_subset_left).trans
      (raw_minus_target_list_subset _ _ _ _ _ _ _ _ _))]
    exact omega_hypothetical_minus_codegree hpos hbound (A s) (hA s)
      (hdA s) (fun h => hij (Fin.ext h))
  · omega

end LambertDigits.Arithmetic.Model
