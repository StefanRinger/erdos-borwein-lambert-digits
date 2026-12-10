import LambertDigits.Arithmetic.Model.KernelData
import LambertDigits.Arithmetic.Model.Foundations
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.EquivFin
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The deterministic array for `n + ω(n)`

The dilation set is fixed as the first argument. In particular,
`((1-η)D,D]` is inserted before forming any list. An excluded initial
class has empty lists but retains the same cell set.

Initially unencoded cells are pairs `(d,x)`. Their finite encoding
into `Fin J` changes neither their number nor the list incidences.
-/

namespace LambertDigits.Arithmetic.Model

open Finset
open scoped BigOperators Classical

noncomputable section

/-- The dilations restricted in advance for the void theorem. -/
def dilations (D : ℕ) (η : ℝ) : Finset ℕ :=
  (Icc 1 D).filter fun d => (1 - η) * (D : ℝ) < d

theorem dilations_pos {D d : ℕ} {η : ℝ} (hd : d ∈ dilations D η) :
    0 < d := by
  exact (mem_Icc.mp (mem_filter.mp hd).1).1

theorem dilations_le {D d : ℕ} {η : ℝ} (hd : d ∈ dilations D η) :
    d ≤ D := (mem_Icc.mp (mem_filter.mp hd).1).2

theorem dilations_restricted {D d : ℕ} {η : ℝ}
    (hd : d ∈ dilations D η) : (1 - η) * (D : ℝ) < d :=
  (mem_filter.mp hd).2

theorem dilations_eq_ioc (D : ℕ) {η : ℝ} (hη : η ≤ 1) :
    dilations D η = Ioc ⌊(1 - η) * (D : ℝ)⌋₊ D := by
  have hnonneg : 0 ≤ (1 - η) * (D : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg D)
  ext d
  simp only [dilations, mem_filter, mem_Icc, mem_Ioc]
  constructor
  · rintro ⟨⟨_, hdD⟩, hlow⟩
    exact ⟨(Nat.floor_lt hnonneg).mpr hlow, hdD⟩
  · rintro ⟨hlow, hdD⟩
    exact ⟨⟨by omega, hdD⟩, (Nat.floor_lt hnonneg).mp hlow⟩

/-- The restricted word count is already at least `ηD` before taking the limit. -/
theorem card_dilations_bounds (D : ℕ) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    η * D ≤ ((dilations D η).card : ℝ) ∧
      ((dilations D η).card : ℝ) < η * D + 1 := by
  have hnonneg : 0 ≤ (1 - η) * (D : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg D)
  have hupper : (1 - η) * (D : ℝ) ≤ D := by
    nlinarith [mul_nonneg hη0 (Nat.cast_nonneg D)]
  have hfloor' : ⌊(1 - η) * (D : ℝ)⌋₊ ≤ D := by
    simpa using Nat.floor_mono hupper
  rw [dilations_eq_ioc D hη1, Nat.card_Ioc, Nat.cast_sub hfloor']
  have hlo := Nat.floor_le hnonneg
  have hhi := Nat.lt_floor_add_one ((1 - η) * (D : ℝ))
  constructor <;> nlinarith

theorem dilations_nonempty {D : ℕ} {η : ℝ} (hD : 0 < D)
    (hη0 : 0 < η) (hη1 : η ≤ 1) : (dilations D η).Nonempty := by
  have h := (card_dilations_bounds D hη0.le hη1).1
  have hpos : 0 < ((dilations D η).card : ℝ) :=
    lt_of_lt_of_le (mul_pos hη0 (by exact_mod_cast hD)) h
  exact card_pos.mp (by exact_mod_cast hpos)

theorem dilations_subset_half (D : ℕ) {η : ℝ} (hη : η ≤ 1 / 2) :
    dilations D η ⊆ Ioc (D / 2) D := by
  intro d hd
  refine mem_Ioc.mpr ⟨?_, dilations_le hd⟩
  have hlow := dilations_restricted hd
  have hηD := mul_le_mul_of_nonneg_right hη (Nat.cast_nonneg D)
  have hhalf : (D / 2 : ℕ) * 2 ≤ D := Nat.div_mul_le_self D 2
  have hhalfR : ((D / 2 : ℕ) : ℝ) * 2 ≤ D := by exact_mod_cast hhalf
  by_contra h
  have hle : (d : ℝ) ≤ (D / 2 : ℕ) := by exact_mod_cast (Nat.le_of_not_gt h)
  nlinarith

/-- The small shift determined by the initial class. -/
def remainderShift (d s : ℕ) : ℕ := if s % d = 0 then 0 else d - s % d

/-- The actual source shift in word `d` at position `j`. -/
def sourceShift (d s j : ℕ) : ℕ := remainderShift d s + d * j

theorem remainder_shift_lt {d : ℕ} (hd : 0 < d) (s : ℕ) :
    remainderShift d s < d := by
  have h := Nat.mod_lt s hd
  unfold remainderShift
  split_ifs <;> omega

theorem dvd_add_remainder_shift {d n s : ℕ} (hd : 0 < d)
    (hn : Nat.ModEq d n s) : d ∣ n + remainderShift d s := by
  apply Nat.dvd_of_mod_eq_zero
  have hr := Nat.mod_lt s hd
  change n % d = s % d at hn
  rw [Nat.add_mod, hn]
  by_cases hz : s % d = 0
  · simp [remainderShift, hz]
  · have ho : d - s % d < d := by omega
    have he : s % d + (d - s % d) = d := by omega
    rw [remainderShift, if_neg hz, Nat.mod_eq_of_lt ho, he, Nat.mod_self]

theorem dvd_add_source_shift {d s j : ℕ} (hd : 0 < d) :
    d ∣ s + sourceShift d s j := by
  have h := dvd_add_remainder_shift hd (Nat.ModEq.refl s : Nat.ModEq d s s)
  simpa [sourceShift, Nat.add_assoc] using Nat.dvd_add h (dvd_mul_right d j)

theorem source_shift_injective {d : ℕ} (hd : 0 < d) (s : ℕ) :
    Function.Injective (sourceShift d s) := by
  intro j j' h
  unfold sourceShift at h
  exact Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel h)

theorem source_shift_lt {d D L j : ℕ} (hd : 0 < d) (hdD : d ≤ D)
    (hj : j ≤ L) (s : ℕ) :
    sourceShift d s j < D * (L + 1) := by
  have ho := remainder_shift_lt hd s
  have hm := Nat.mul_le_mul hdD hj
  unfold sourceShift
  rw [Nat.mul_add, Nat.mul_one]
  omega

/-- All word-position pairs selected in advance. -/
def incidences (ds : Finset ℕ) (L : ℕ) : Finset (ℕ × ℕ) := ds ×ˢ Icc 1 L

/-- All incidences reading the same shift. -/
def shiftIncidences (ds : Finset ℕ) (L s t : ℕ) : Finset (ℕ × ℕ) :=
  (incidences ds L).filter fun dj => sourceShift dj.1 s dj.2 = t

/-- Target cells are independent of the initial class and its deletion. -/
def cells (ds : Finset ℕ) (x₀ ell : ℕ) : Finset (ℕ × ℕ) := ds ×ˢ Ioc x₀ ell

theorem card_cells (ds : Finset ℕ) (x₀ ell : ℕ) :
    (cells ds x₀ ell).card = ds.card * (ell - x₀) := by
  simp [cells]

theorem card_incidences (ds : Finset ℕ) (L : ℕ) :
    (incidences ds L).card = ds.card * L := by
  simp [incidences]

/-- A hypothetical reading value `y` lands at `j+y+κ(d,t)`. -/
def rawTargetList (ds : Finset ℕ) (x₀ ell L s : ℕ)
    (κ : ℕ → ℕ → ℕ) (retained : ℕ → Prop) (t y : ℕ) : Finset (ℕ × ℕ) :=
  if retained t then
    ((shiftIncidences ds L s t).image
      (fun dj => (dj.1, dj.2 + y + κ dj.1 t))).filter
        (fun dx => dx ∈ cells ds x₀ ell)
  else ∅

/-- The bound counts each read incidence at most once. -/
def listsMultiplicity (ds : Finset ℕ) (L s : ℕ)
    (retained : ℕ → Prop) (t : ℕ) : ℕ :=
  if retained t then (shiftIncidences ds L s t).card else 0

theorem raw_target_list_subset (ds : Finset ℕ) (x₀ ell L s : ℕ)
    (κ : ℕ → ℕ → ℕ) (retained : ℕ → Prop) (t y : ℕ) :
    rawTargetList ds x₀ ell L s κ retained t y ⊆ cells ds x₀ ell := by
  intro a ha
  unfold rawTargetList at ha
  split_ifs at ha with h
  · exact (mem_filter.mp ha).2
  · simp at ha

theorem raw_target_list_excluded (ds : Finset ℕ) (x₀ ell L s : ℕ)
    (κ : ℕ → ℕ → ℕ) (retained : ℕ → Prop) {t : ℕ}
    (ht : ¬ retained t) (y : ℕ) :
    rawTargetList ds x₀ ell L s κ retained t y = ∅ := by
  simp [rawTargetList, ht]

theorem card_raw_target_list_le (ds : Finset ℕ) (x₀ ell L s : ℕ)
    (κ : ℕ → ℕ → ℕ) (retained : ℕ → Prop) (t y : ℕ) :
    (rawTargetList ds x₀ ell L s κ retained t y).card ≤
      listsMultiplicity ds L s retained t := by
  unfold rawTargetList listsMultiplicity
  split_ifs
  · exact (card_filter_le _ _).trans (card_image_le)
  · simp

theorem mem_raw_target_list_iff {ds : Finset ℕ} {x₀ ell L s t y d x : ℕ}
    {κ : ℕ → ℕ → ℕ} {retained : ℕ → Prop} :
    (d, x) ∈ rawTargetList ds x₀ ell L s κ retained t y ↔
      retained t ∧ d ∈ ds ∧ x₀ < x ∧ x ≤ ell ∧
        ∃ j, 1 ≤ j ∧ j ≤ L ∧ sourceShift d s j = t ∧ x = j + y + κ d t := by
  by_cases hb : retained t
  · simp only [rawTargetList, if_pos hb, mem_filter, mem_image,
      shiftIncidences, incidences, cells, mem_product, mem_Icc, mem_Ioc]
    constructor
    · rintro ⟨⟨⟨d', j⟩, ⟨⟨hd, hj⟩, ht⟩, heq⟩, hcell⟩
      have hd' : d' = d := congrArg Prod.fst heq
      subst d'
      exact ⟨hb, hcell.1, hcell.2.1, hcell.2.2,
        j, hj.1, hj.2, ht, (congrArg Prod.snd heq).symm⟩
    · rintro ⟨_, hd, hx₀, hxell, j, hj₁, hjL, ht, hx⟩
      refine ⟨⟨(d, j), ⟨⟨hd, hj₁, hjL⟩, ht⟩, ?_⟩, hd, hx₀, hxell⟩
      simp only [Prod.mk.injEq, true_and]
      exact hx.symm
  · simp [rawTargetList, hb]

/-- For each hypothetical value, a source hits at most one cell in each word. -/
theorem one_cell_per_word {ds : Finset ℕ} (hpos : ∀ d ∈ ds, 0 < d)
    {x₀ ell L s t y d x x' : ℕ} {κ : ℕ → ℕ → ℕ} {retained : ℕ → Prop}
    (hx : (d, x) ∈ rawTargetList ds x₀ ell L s κ retained t y)
    (hx' : (d, x') ∈ rawTargetList ds x₀ ell L s κ retained t y) : x = x' := by
  rcases mem_raw_target_list_iff.mp hx with ⟨_, hd, _, _, j, _, _, ht, hland⟩
  rcases mem_raw_target_list_iff.mp hx' with ⟨_, _, _, _, j', _, _, ht', hland'⟩
  have hj := source_shift_injective (hpos d hd) s (ht.trans ht'.symm)
  rw [← hj] at hland'
  exact hland.trans hland'.symm

/-- For a fixed source and cell there is at most one hypothetical reading
value. After projection, this statement gives the atom bound. -/
theorem one_read_value_per_cell {ds : Finset ℕ} (hpos : ∀ d ∈ ds, 0 < d)
    {x₀ ell L s t y y' d x : ℕ} {κ : ℕ → ℕ → ℕ} {retained : ℕ → Prop}
    (hy : (d, x) ∈ rawTargetList ds x₀ ell L s κ retained t y)
    (hy' : (d, x) ∈ rawTargetList ds x₀ ell L s κ retained t y') : y = y' := by
  rcases mem_raw_target_list_iff.mp hy with ⟨_, hd, _, _, j, _, _, ht, hland⟩
  rcases mem_raw_target_list_iff.mp hy' with ⟨_, _, _, _, j', _, _, ht', hland'⟩
  have hj := source_shift_injective (hpos d hd) s (ht.trans ht'.symm)
  omega

theorem sum_shift_incidences_le (ds T : Finset ℕ) (L s : ℕ) :
    (∑ t ∈ T, (shiftIncidences ds L s t).card) ≤ ds.card * L := by
  calc
    (∑ t ∈ T, (shiftIncidences ds L s t).card) =
        ∑ dj ∈ incidences ds L,
          ∑ t ∈ T, if sourceShift dj.1 s dj.2 = t then 1 else 0 := by
      simp only [shiftIncidences, card_eq_sum_ones, sum_filter]
      rw [sum_comm]
    _ ≤ ∑ _dj ∈ incidences ds L, 1 := by
      apply sum_le_sum
      intro dj hdj
      by_cases ht : sourceShift dj.1 s dj.2 ∈ T <;> simp [ht, eq_comm]
    _ = ds.card * L := by simp [card_incidences]

/-- The incidence sum of the restricted array, including empty initial classes. -/
theorem sum_lists_multiplicity_le (ds T : Finset ℕ) (L s : ℕ)
    (retained : ℕ → Prop) :
    (∑ t ∈ T, listsMultiplicity ds L s retained t) ≤ ds.card * L := by
  apply le_trans _ (sum_shift_incidences_le ds T L s)
  apply sum_le_sum
  intro t ht
  unfold listsMultiplicity
  split_ifs <;> omega

/-- The full periodic word multiplicity before restriction to `Dη`. -/
def wordDivisorMultiplicity (ds : Finset ℕ) (v : ℕ) : ℕ :=
  (ds.filter fun d => d ∣ v).card

theorem shift_incidences_fst_injective {ds : Finset ℕ}
    (hpos : ∀ d ∈ ds, 0 < d) (L s t : ℕ) :
    Set.InjOn Prod.fst (shiftIncidences ds L s t : Set (ℕ × ℕ)) := by
  intro a ha b hb hab
  rcases mem_filter.mp ha with ⟨ha, hat⟩
  rcases mem_filter.mp hb with ⟨hb, hbt⟩
  have hda := (mem_product.mp ha).1
  apply Prod.ext hab
  have h := hat.trans hbt.symm
  rw [← hab] at h
  exact source_shift_injective (hpos a.1 hda) s h

theorem card_shift_incidences_le_word_multiplicity {ds full : Finset ℕ}
    (hpos : ∀ d ∈ ds, 0 < d) (hsub : ds ⊆ full) (L s t : ℕ) :
    (shiftIncidences ds L s t).card ≤ wordDivisorMultiplicity full (s + t) := by
  rw [← card_image_of_injOn (shift_incidences_fst_injective hpos L s t)]
  apply card_le_card
  intro d hd
  rcases mem_image.mp hd with ⟨⟨d', j⟩, hmem, heq⟩
  change d' = d at heq
  subst d'
  rcases mem_filter.mp hmem with ⟨hmem, ht⟩
  have hd := (mem_product.mp hmem).1
  exact mem_filter.mpr ⟨hsub hd, ht ▸ dvd_add_source_shift (hpos d hd)⟩

/-- The deletion rule supplies the maximum multiplicity; here `m₁`
is the integer bound `⌊ν^(3/4)⌋`. -/
theorem lists_multiplicity_le_to_deletion {ds full : Finset ℕ}
    (hpos : ∀ d ∈ ds, 0 < d) (hsub : ds ⊆ full) (L s m₁ : ℕ)
    (retained : ℕ → Prop)
    (hkeep : ∀ t, retained t → wordDivisorMultiplicity full (s + t) ≤ m₁) (t : ℕ) :
    listsMultiplicity ds L s retained t ≤ m₁ := by
  unfold listsMultiplicity
  split_ifs with ht
  · exact (card_shift_incidences_le_word_multiplicity hpos hsub L s t).trans
      (hkeep t ht)
  · exact Nat.zero_le _

/-- Reconstructing the unique position of a shift in a word. -/
def positionsIndex (d s t : ℕ) : ℕ := (t - remainderShift d s) / d

theorem positions_index_source_shift {d : ℕ} (hd : 0 < d) (s j : ℕ) :
    positionsIndex d s (sourceShift d s j) = j := by
  simp [positionsIndex, sourceShift, hd]

theorem positions_index_eq {d s j t : ℕ} (hd : 0 < d)
    (h : sourceShift d s j = t) : positionsIndex d s t = j := by
  rw [← h]
  exact positions_index_source_shift hd s j

/-- An auxiliary fact for hypothetical codegree: distinct positive
dilations give distinct integer quotients of a fixed nonzero shift difference. -/
theorem card_le_interval_from_quotients (A : Finset (ℕ × ℕ))
    (q : ℕ × ℕ → ℤ) (Δ C : ℤ) (B : ℕ) (hΔ : Δ ≠ 0)
    (hprod : ∀ a ∈ A, (a.1 : ℤ) * q a = Δ)
    (hrange : ∀ a ∈ A, C - B ≤ q a ∧ q a ≤ C + B)
    (heinz : ∀ a ∈ A, ∀ b ∈ A, a.1 = b.1 → a = b) :
    A.card ≤ 2 * B + 1 := by
  have hcard : A.card ≤ (Icc (C - B) (C + B)).card := by
    apply card_le_card_of_injOn q
    · intro a ha
      exact mem_Icc.mpr (hrange a ha)
    · intro a ha b hb hab
      have hq : q a ≠ 0 := by
        intro hz
        have h := hprod a ha
        rw [hz, mul_zero] at h
        exact hΔ h.symm
      have hdZ : (a.1 : ℤ) = b.1 := by
        apply mul_right_cancel₀ hq
        rw [hprod a ha, hab, hprod b hb]
      exact heinz a ha b hb (by exact_mod_cast hdZ)
  have heq : (Icc (C - B) (C + B)).card = 2 * B + 1 := by
    rw [Int.card_Icc]
    omega
  exact heq ▸ hcard

/-- The codegree bound holds for **all** pairs of hypothetical reading
values. The small component is bounded solely by the deletion decision;
the large component is independent of the dilation. -/
theorem hypothetical_codegree {ds : Finset ℕ} (hpos : ∀ d ∈ ds, 0 < d)
    {x₀ ell L s t t' y y' B : ℕ} {κ : ℕ → ℕ → ℕ}
    {retained : ℕ → Prop} (htt' : t ≠ t')
    (gross : ℕ → ℕ) (klein : ℕ → ℕ → ℕ)
    (hsplit : ∀ d ∈ ds, ∀ v, retained v → d ∣ s + v →
      κ d v = gross v + klein d v)
    (hklein : ∀ d ∈ ds, ∀ v, retained v → d ∣ s + v → klein d v ≤ B) :
    ((rawTargetList ds x₀ ell L s κ retained t y) ∩
      (rawTargetList ds x₀ ell L s κ retained t' y')).card ≤ 2 * B + 1 := by
  let A := (rawTargetList ds x₀ ell L s κ retained t y) ∩
      (rawTargetList ds x₀ ell L s κ retained t' y')
  let q : ℕ × ℕ → ℤ := fun a =>
    (positionsIndex a.1 s t : ℤ) - (positionsIndex a.1 s t' : ℤ)
  let C : ℤ := (y' : ℤ) + gross t' - y - gross t
  apply card_le_interval_from_quotients A q ((t : ℤ) - t') C B
  · exact sub_ne_zero.mpr (by exact_mod_cast htt')
  · intro a ha
    rcases mem_inter.mp ha with ⟨hat, hat'⟩
    rcases mem_raw_target_list_iff.mp hat with ⟨_, hd, _, _, j, _, _, hj, _⟩
    rcases mem_raw_target_list_iff.mp hat' with ⟨_, _, _, _, j', _, _, hj', _⟩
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
    rcases mem_raw_target_list_iff.mp hat with ⟨hbt, hd, _, _, j, _, _, hj, hland⟩
    rcases mem_raw_target_list_iff.mp hat' with ⟨hbt', _, _, _, j', _, _, hj', hland'⟩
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
    have hbt' : (a.1, b.2) ∈ rawTargetList ds x₀ ell L s κ retained t y := by
      simpa only [hab] using hbt
    exact one_cell_per_word hpos hat hbt'

/-- The small distinct prime factors. -/
def smallPrimeFactors (D n : ℕ) : Finset ℕ := n.primeFactors.filter (· ≤ D)

/-- The large distinct prime factors. -/
def largePrimeFactors (D n : ℕ) : Finset ℕ := n.primeFactors.filter (D < ·)

/-- The small prime factor count with multiplicity, as in the deletion rule. -/
def smallOmega (D n : ℕ) : ℕ :=
  ∑ p ∈ smallPrimeFactors D n, n.factorization p

theorem array_omega_eq_card (n : ℕ) : omega n = n.primeFactors.card := by
  simp only [omega, ArithmeticFunction.cardDistinctFactors_apply, Nat.primeFactors,
    List.card_toFinset]

theorem large_prime_factors_div {D A d : ℕ} (hA : A ≠ 0) (hd : 0 < d)
    (hdiv : d ∣ A) (hdD : d ≤ D) :
    largePrimeFactors D (A / d) = largePrimeFactors D A := by
  have hmul : d * (A / d) = A := Nat.mul_div_cancel' hdiv
  have hquot : A / d ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hmul
    exact hA hmul.symm
  ext p
  simp only [largePrimeFactors, mem_filter]
  constructor
  · rintro ⟨hp, hpD⟩
    exact ⟨Nat.primeFactors_mono (Nat.div_dvd_of_dvd hdiv) hA hp, hpD⟩
  · rintro ⟨hp, hpD⟩
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hpdvd := Nat.dvd_of_mem_primeFactors hp
    have hpnd : ¬p ∣ d := by
      intro hpd
      have hle := Nat.le_of_dvd hd hpd
      omega
    have hpquot : p ∣ A / d := by
      have h := hmul.symm ▸ hpdvd
      exact (hprime.dvd_mul.mp h).resolve_left hpnd
    exact ⟨hprime.mem_primeFactors hpquot hquot, hpD⟩

/-- The large component of `ω(A/d)` is independent of `d≤D`. -/
theorem omega_div_split {D A d : ℕ} (hA : A ≠ 0) (hd : 0 < d)
    (hdiv : d ∣ A) (hdD : d ≤ D) :
    omega (A / d) = (largePrimeFactors D A).card +
      (smallPrimeFactors D (A / d)).card := by
  have h := card_filter_add_card_filter_not (s := (A / d).primeFactors) (fun p => p ≤ D)
  simp only [not_le] at h
  rw [array_omega_eq_card]
  rw [← large_prime_factors_div hA hd hdiv hdD]
  simpa [smallPrimeFactors, largePrimeFactors, Nat.add_comm] using h.symm

theorem small_prime_factors_div_subset {D A d : ℕ} (hA : A ≠ 0) (hdiv : d ∣ A) :
    smallPrimeFactors D (A / d) ⊆ smallPrimeFactors D A := by
  intro p hp
  rcases mem_filter.mp hp with ⟨hp, hpD⟩
  exact mem_filter.mpr
    ⟨Nat.primeFactors_mono (Nat.div_dvd_of_dvd hdiv) hA hp, hpD⟩

theorem small_prime_factors_card_div_le {D A d : ℕ} (hA : A ≠ 0) (hdiv : d ∣ A) :
    (smallPrimeFactors D (A / d)).card ≤ smallOmega D A := by
  have hsub := small_prime_factors_div_subset (D := D) hA hdiv
  calc
    (smallPrimeFactors D (A / d)).card =
        ∑ _p ∈ smallPrimeFactors D (A / d), 1 := by simp
    _ ≤ ∑ p ∈ smallPrimeFactors D (A / d), A.factorization p := by
      apply sum_le_sum
      intro p hp
      have hpA := (mem_filter.mp (hsub hp)).1
      exact (Nat.prime_of_mem_primeFactors hpA).factorization_pos_of_dvd hA
        (Nat.dvd_of_mem_primeFactors hpA)
    _ ≤ smallOmega D A := by
      exact sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)

/-- Good initial classes retain their weight. The predicate controls
only the lists; the cell set remains `cells ds x₀ ell`. -/
def arithRetained (gut : Prop) (full : Finset ℕ) (D s m₁ B₁ : ℕ)
    (A : ℕ → ℕ) (t : ℕ) : Prop :=
  gut ∧ wordDivisorMultiplicity full (s + t) ≤ m₁ ∧ smallOmega D (A t) ≤ B₁

theorem arith_retained_bad_class {gut : Prop} (hg : ¬gut)
    (full : Finset ℕ) (D s m₁ B₁ : ℕ) (A : ℕ → ℕ) (t : ℕ) :
    ¬arithRetained gut full D s m₁ B₁ A t := by
  exact fun h => hg h.1

theorem arith_list_bad_class {gut : Prop} (hg : ¬gut)
    (ds full : Finset ℕ) (D x₀ ell L s m₁ B₁ : ℕ) (A : ℕ → ℕ) (t y : ℕ) :
    rawTargetList ds x₀ ell L s (fun d v => omega (A v / d))
      (arithRetained gut full D s m₁ B₁ A) t y = ∅ := by
  exact raw_target_list_excluded _ _ _ _ _ _ _
    (arith_retained_bad_class hg full D s m₁ B₁ A t) y

/-- The required hypothetical codegree for the actual small arithmetic
data `κ(d,t)=ω(A_t/d)`, after both deletion decisions. -/
theorem omega_hypothetical_codegree {ds full : Finset ℕ} {D : ℕ}
    (hpos : ∀ d ∈ ds, 0 < d) (hbound : ∀ d ∈ ds, d ≤ D)
    {x₀ ell L s t t' y y' m₁ B₁ : ℕ} {gut : Prop} (A : ℕ → ℕ)
    (hA : ∀ v, A v ≠ 0)
    (hdA : ∀ d ∈ ds, ∀ v, d ∣ s + v → d ∣ A v) (htt' : t ≠ t') :
    ((rawTargetList ds x₀ ell L s (fun d v => omega (A v / d))
      (arithRetained gut full D s m₁ B₁ A) t y) ∩
     (rawTargetList ds x₀ ell L s (fun d v => omega (A v / d))
      (arithRetained gut full D s m₁ B₁ A) t' y')).card ≤ 2 * B₁ + 1 := by
  apply hypothetical_codegree hpos htt'
    (fun v => (largePrimeFactors D (A v)).card)
    (fun d v => (smallPrimeFactors D (A v / d)).card)
  · intro d hd v _ hdv
    exact omega_div_split (hA v) (hpos d hd) (hdA d hd v hdv) (hbound d hd)
  · intro d hd v hv hdv
    exact (small_prime_factors_card_div_le (hA v) (hdA d hd v hdv)).trans hv.2.2

/-- The encoding has the same exact target type for every initial class. -/
def cellsEncoding (ds : Finset ℕ) (x₀ ell : ℕ) :
    {a // a ∈ cells ds x₀ ell} ≃ Fin (ds.card * (ell - x₀)) :=
  (cells ds x₀ ell).equivFinOfCardEq (card_cells ds x₀ ell)

def encodeList (ds : Finset ℕ) (x₀ ell : ℕ) (a : Finset (ℕ × ℕ)) :
    Finset (Fin (ds.card * (ell - x₀))) :=
  (a.subtype fun c => c ∈ cells ds x₀ ell).map (cellsEncoding ds x₀ ell).toEmbedding

theorem card_encode_list {ds : Finset ℕ} {x₀ ell : ℕ} {a : Finset (ℕ × ℕ)}
    (ha : a ⊆ cells ds x₀ ell) : (encodeList ds x₀ ell a).card = a.card := by
  simp only [encodeList, card_map, card_subtype]
  rw [filter_eq_self.mpr ha]

theorem encode_list_inter (ds : Finset ℕ) (x₀ ell : ℕ) (a b : Finset (ℕ × ℕ)) :
    encodeList ds x₀ ell (a ∩ b) =
      encodeList ds x₀ ell a ∩ encodeList ds x₀ ell b := by
  have h : (a ∩ b).subtype (fun c => c ∈ cells ds x₀ ell) =
      a.subtype (fun c => c ∈ cells ds x₀ ell) ∩
      b.subtype (fun c => c ∈ cells ds x₀ ell) := by
    ext c
    simp
  simp only [encodeList, h, map_inter]

@[simp] theorem encode_list_empty (ds : Finset ℕ) (x₀ ell : ℕ) :
    encodeList ds x₀ ell ∅ = ∅ := by
  simp [encodeList, Finset.subtype]

def targetList (ds : Finset ℕ) (x₀ ell L s : ℕ)
    (κ : ℕ → ℕ → ℕ) (retained : ℕ → Prop) (t y : ℕ) :
    Finset (Fin (ds.card * (ell - x₀))) :=
  encodeList ds x₀ ell (rawTargetList ds x₀ ell L s κ retained t y)

theorem target_list_one_read_value {ds : Finset ℕ} (hpos : ∀ d ∈ ds, 0 < d)
    {x₀ ell L s t y y' : ℕ} {κ : ℕ → ℕ → ℕ} {retained : ℕ → Prop}
    {a : Fin (ds.card * (ell - x₀))}
    (hy : a ∈ targetList ds x₀ ell L s κ retained t y)
    (hy' : a ∈ targetList ds x₀ ell L s κ retained t y') : y = y' := by
  rcases mem_map.mp hy with ⟨b, hb, hba⟩
  rcases mem_map.mp hy' with ⟨b', hb', hba'⟩
  have heq : b = b' := (cellsEncoding ds x₀ ell).injective (hba.trans hba'.symm)
  subst b'
  exact one_read_value_per_cell hpos (by simpa using hb) (by simpa using hb')

theorem card_target_list (ds : Finset ℕ) (x₀ ell L s : ℕ)
    (κ : ℕ → ℕ → ℕ) (retained : ℕ → Prop) (t y : ℕ) :
    (targetList ds x₀ ell L s κ retained t y).card =
      (rawTargetList ds x₀ ell L s κ retained t y).card :=
  card_encode_list (raw_target_list_subset ds x₀ ell L s κ retained t y)

theorem raw_target_list_empty_from {ds : Finset ℕ} {x₀ ell L s t y : ℕ}
    {κ : ℕ → ℕ → ℕ} {retained : ℕ → Prop} (hy : ell < y) :
    rawTargetList ds x₀ ell L s κ retained t y = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro a ha
  rcases mem_raw_target_list_iff.mp ha with ⟨_, _, _, hxell, j, _, _, _, hx⟩
  omega

theorem target_list_empty_from {ds : Finset ℕ} {x₀ ell L s t y : ℕ}
    {κ : ℕ → ℕ → ℕ} {retained : ℕ → Prop} (hy : ell < y) :
    targetList ds x₀ ell L s κ retained t y = ∅ := by
  simp [targetList, raw_target_list_empty_from hy]

/-- The finite alphabet contains exactly the images of all natural reading
values. The empty list is retained even for deleted initial classes. -/
def admissibleLists (ds : Finset ℕ) (x₀ ell L s : ℕ)
    (κ : ℕ → ℕ → ℕ) (retained : ℕ → Prop) (t : ℕ) :
    Finset (Finset (Fin (ds.card * (ell - x₀)))) :=
  insert ∅ ((range (ell + 1)).image (targetList ds x₀ ell L s κ retained t))

theorem mem_admissible_lists_iff {ds : Finset ℕ} {x₀ ell L s t : ℕ}
    {κ : ℕ → ℕ → ℕ} {retained : ℕ → Prop}
    {z : Finset (Fin (ds.card * (ell - x₀)))} :
    z ∈ admissibleLists ds x₀ ell L s κ retained t ↔
      ∃ y, z = targetList ds x₀ ell L s κ retained t y := by
  constructor
  · intro hz
    rcases mem_insert.mp hz with hz | hz
    · refine ⟨ell + 1, ?_⟩
      rw [hz, target_list_empty_from (by omega : ell < ell + 1)]
    · rcases mem_image.mp hz with ⟨y, _, hy⟩
      exact ⟨y, hy.symm⟩
  · rintro ⟨y, rfl⟩
    by_cases hy : y ≤ ell
    · exact mem_insert_of_mem (mem_image.mpr ⟨y, mem_range.mpr (by omega), rfl⟩)
    · rw [target_list_empty_from (by omega : ell < y)]
      exact mem_insert_self _ _

/-- The fully deterministic transfer to the required geometry interface.
The probability laws may be arbitrary, provided that their admissible
lists are those constructed here. -/
theorem geometry_arithmetic_array {S : Type} [Fintype S]
    {ds full : Finset ℕ} {D x₀ ell L m₁ B₁ : ℕ}
    (hpos : ∀ d ∈ ds, 0 < d) (hbound : ∀ d ∈ ds, d ≤ D) (hsub : ds ⊆ full)
    (sWert : S → ℕ) (gut : S → Prop) (A : S → ℕ → ℕ)
    (hA : ∀ s v, A s v ≠ 0)
    (hdA : ∀ s d, d ∈ ds → ∀ v, d ∣ sWert s + v → d ∣ A s v)
    (F : ReadField S (ds.card * (ell - x₀)) (D * (L + 1) + 1))
    (hzul : ∀ s i, F.admissible s i =
      admissibleLists ds x₀ ell L (sWert s) (fun d v => omega (A s v / d))
        (arithRetained (gut s) full D (sWert s) m₁ B₁ (A s)) i.val) :
    Geometry F (ds.card * L) (2 * B₁ + 1) m₁
      (fun s i => listsMultiplicity ds L (sWert s)
        (arithRetained (gut s) full D (sWert s) m₁ B₁ (A s)) i.val) := by
  constructor
  · intro s i z hz
    rw [hzul s i] at hz
    obtain ⟨y, rfl⟩ := mem_admissible_lists_iff.mp hz
    rw [card_target_list]
    exact card_raw_target_list_le _ _ _ _ _ _ _ _ _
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
    obtain ⟨y, rfl⟩ := mem_admissible_lists_iff.mp hz
    obtain ⟨y', rfl⟩ := mem_admissible_lists_iff.mp hz'
    unfold targetList
    rw [← encode_list_inter]
    rw [card_encode_list ((inter_subset_left).trans
      (raw_target_list_subset _ _ _ _ _ _ _ _ _))]
    exact omega_hypothetical_codegree hpos hbound (A s) (hA s)
      (hdA s) (fun h => hij (Fin.ext h))
  · omega

namespace ReadField

/-- Finite double counting, without a probability statement. -/
theorem sum_hits_eq_sum_card {J k : ℕ} (x : Fin k → Finset (Fin J)) :
    (∑ a, hits x a) = ∑ i, (x i).card := by
  simp only [hits, card_eq_sum_ones, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  simp

/-- This upper intensity bound suffices for the unmarked void theorem.
A first moment with asymptotic equality is not used. -/
theorem b_le_incidences {S : Type} [Fintype S] {J k I c mStar : ℕ}
    {F : ReadField S J k} {m : S → Fin k → ℕ} (G : Geometry F I c mStar m) :
    F.b ≤ (I : ℝ) / J := by
  have hpath : ∀ s x, F.P s x ≠ 0 → (∑ a, (hits x a : ℝ)) ≤ I := by
    intro s x hx
    have hcount : (∑ a, hits x a) ≤ I := by
      rw [sum_hits_eq_sum_card]
      exact (sum_le_sum (fun i _ => G.list s i (x i) (F.pAdmissible s x hx i))).trans (G.sum s)
    exact_mod_cast hcount
  have hexp : ∀ s, (∑ a, F.expectation s (fun x => hits x a)) ≤ I := by
    intro s
    calc
      (∑ a, F.expectation s (fun x => hits x a)) =
          ∑ x, F.P s x * ∑ a, (hits x a : ℝ) := by
        simp only [expectation, mul_sum]
        rw [sum_comm]
      _ ≤ ∑ x, F.P s x * I := by
        apply sum_le_sum
        intro x hx
        by_cases hp : F.P s x = 0
        · simp [hp]
        · exact mul_le_mul_of_nonneg_left (hpath s x hp) (F.P_nonneg s x)
      _ = I := by rw [← sum_mul, F.P_sum]; simp
  unfold b
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg J)
  calc
    (∑ s, F.π s * ∑ a, F.expectation s (fun x => hits x a)) ≤
        ∑ s, F.π s * I :=
      sum_le_sum (fun s _ => mul_le_mul_of_nonneg_left (hexp s) (F.π_nonneg s))
    _ = I := by rw [← sum_mul, F.π_sum]; simp

end ReadField

end
end LambertDigits.Arithmetic.Model
