import LambertDigits.NumberFields.Galois.ResonanceLists
import LambertDigits.Poisson.Hits.MomentsTauWeights

/-!
# Finite hit loss for actual pure landings

All weights are fixed at the original source incidences before reading.
The class filter removes exactly the sources of weight zero. The loss
bound pays only for missing unmarked landings.
-/

noncomputable section
open Finset LambertDigits.Arithmetic.Model
open scoped BigOperators Classical

namespace LambertDigits.NumberFields.Galois.PureLists

/-- Scaling the existing weighted injection lemma permits the fixed rate
bound t/r, including rates larger than one. -/
theorem weighted_injection_loss {α β : Type*} (s : Finset α) (R : Finset β)
    (f : α → β) (hf : Set.InjOn f s) (hR : ∀ a ∈ s, f a ∈ R)
    (W : β → ℝ) {L : ℝ} (hL : 0 < L)
    (hW0 : ∀ b ∈ R, 0 ≤ W b) (hWL : ∀ b ∈ R, W b ≤ L) :
    0 ≤ (∑ b ∈ R, W b) - (∑ a ∈ s, W (f a)) ∧
      (∑ b ∈ R, W b) - (∑ a ∈ s, W (f a)) ≤ L * ((R.card : ℝ) - s.card) := by
  have hh := LambertDigits.Poisson.Hits.weighted_injection_loss s R f hf hR
    (fun b => W b / L) (fun b hb => div_nonneg (hW0 b hb) hL.le)
    (fun b hb => (div_le_one hL).mpr (hWL b hb))
  simp only [← Finset.sum_div, ← sub_div] at hh
  refine ⟨?_, ?_⟩
  · simpa only [zero_mul] using (le_div_iff₀ hL).mp hh.1
  ·
    have h := (div_le_iff₀ hL).mp hh.2
    simpa only [mul_comm] using h

def rawSource (s u : ℕ) (dz : ℕ × ℕ) : ℕ × ℕ :=
  (dz.1, positionsIndex dz.1 s u)

theorem rawSource_mem {r t : ℕ} {ds : Finset ℕ} (hpos : ∀ a ∈ ds, 0 < a)
    {x₀ ell L s u y : ℕ} {κ : ℕ → ℕ → ℕ} {keep : ℕ → Prop}
    {dz : ℕ × ℕ} (hz : dz ∈ rawList r t ds x₀ ell L s κ keep u y) :
    rawSource s u dz ∈ shiftIncidences ds L s u := by
  rcases mem_rawList_iff.mp hz with ⟨_, ha, _, _, j, hj0, hjL, hju, _⟩
  unfold rawSource
  rw [positions_index_eq (hpos dz.1 ha) hju]
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, Finset.mem_Icc.mpr ⟨hj0, hjL⟩⟩, hju⟩

theorem rawSource_injOn {r t : ℕ} {ds : Finset ℕ} (hpos : ∀ a ∈ ds, 0 < a)
    {x₀ ell L s u y : ℕ} {κ : ℕ → ℕ → ℕ} {keep : ℕ → Prop} :
    Set.InjOn (rawSource s u) (rawList r t ds x₀ ell L s κ keep u y : Set (ℕ × ℕ)) := by
  intro a ha b hb hab
  have hfst : a.1 = b.1 := by simpa only [rawSource] using congrArg Prod.fst hab
  apply Prod.ext hfst
  have hb' : (a.1, b.2) ∈ rawList r t ds x₀ ell L s κ keep u y := by
    change b ∈ rawList r t ds x₀ ell L s κ keep u y at hb
    simpa only [hfst, Prod.mk.eta] using hb
  exact LambertDigits.Certificates.PureDirectLists.rawList_one_cell_per_word hpos ha hb'

/-- The exact class filter pays no deletion cost of its own: every removed
source has preassigned weight zero. -/
theorem class_weighted_raw_loss {r t : ℕ} {ds : Finset ℕ} (hpos : ∀ a ∈ ds, 0 < a)
    {x₀ ell L s u y : ℕ} {κ : ℕ → ℕ → ℕ} {keep : ℕ → Prop}
    (classPred : ℕ × ℕ → Prop) (target W : ℕ × ℕ → ℝ)
    {bound : ℝ} (hbound : 0 < bound)
    (hW0 : ∀ dj ∈ shiftIncidences ds L s u, 0 ≤ W dj)
    (hW1 : ∀ dj ∈ shiftIncidences ds L s u, W dj ≤ bound)
    (hland : ∀ dz ∈ rawList r t ds x₀ ell L s κ keep u y,
      (if classPred dz then target dz else 0) = W (rawSource s u dz)) :
    0 ≤ (∑ dj ∈ shiftIncidences ds L s u, W dj) -
      (∑ dz ∈ (rawList r t ds x₀ ell L s κ keep u y).filter classPred, target dz) ∧
    (∑ dj ∈ shiftIncidences ds L s u, W dj) -
      (∑ dz ∈ (rawList r t ds x₀ ell L s κ keep u y).filter classPred, target dz) ≤
        bound * (((shiftIncidences ds L s u).card : ℝ) -
          (rawList r t ds x₀ ell L s κ keep u y).card) := by
  have hh := weighted_injection_loss (rawList r t ds x₀ ell L s κ keep u y)
    (shiftIncidences ds L s u) (rawSource s u) (rawSource_injOn hpos)
    (fun a ha => rawSource_mem hpos ha) W hbound hW0 hW1
  have heq : (∑ dz ∈ (rawList r t ds x₀ ell L s κ keep u y).filter classPred, target dz) =
      ∑ dz ∈ rawList r t ds x₀ ell L s κ keep u y, W (rawSource s u dz) := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl hland
  rwa [heq]

/-- With a small read value all central incidences land. This elementary
statement uses the literal small exponent κ, not a multiple of t. -/
theorem central_card_le_rawList {r t : ℕ} (hr : 0 < r)
    {ds : Finset ℕ} {x₀ ell L s u y B : ℕ} {κ : ℕ → ℕ → ℕ} {keep : ℕ → Prop}
    (hkeep : keep u) (hell : ell ≤ L) (hsmall : t * y + B ≤ r * x₀)
    (hκ : ∀ dj ∈ (ds ×ˢ Finset.Ioc (2 * x₀) ell).filter
      (fun dj => sourceShift dj.1 s dj.2 = u), κ dj.1 u ≤ B) :
    (((ds ×ˢ Finset.Ioc (2 * x₀) ell).filter
      (fun dj => sourceShift dj.1 s dj.2 = u)).card) ≤
      (rawList r t ds x₀ ell L s κ keep u y).card := by
  let A := (ds ×ˢ Finset.Ioc (2 * x₀) ell).filter (fun dj => sourceShift dj.1 s dj.2 = u)
  let land : ℕ × ℕ → ℕ × ℕ := fun dj => (dj.1, r * dj.2 - (t * y + κ dj.1 u))
  have hsub (dj : ℕ × ℕ) (hdj : dj ∈ A) : t * y + κ dj.1 u ≤ r * dj.2 := by
    have hj := Finset.mem_Ioc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hdj).1).2
    have hk := hκ dj hdj
    nlinarith
  have hinj : Set.InjOn land A := by
    intro a ha b hb hab
    have hab₁ : a.1 = b.1 := by simpa only [land] using congrArg Prod.fst hab
    have hab₂ := congrArg Prod.snd hab
    dsimp only [land] at hab₂
    rw [hab₁] at hab₂
    have hA := hsub a ha
    have hB := hsub b hb
    rw [hab₁] at hA
    have hm : r * a.2 = r * b.2 := by omega
    exact Prod.ext hab₁ (Nat.eq_of_mul_eq_mul_left hr hm)
  have hlands : A.image land ⊆ rawList r t ds x₀ ell L s κ keep u y := by
    intro dz hdz
    obtain ⟨dj, hdj, rfl⟩ := Finset.mem_image.mp hdz
    obtain ⟨hdj', hu⟩ := Finset.mem_filter.mp hdj
    obtain ⟨hds, hj⟩ := Finset.mem_product.mp hdj'
    obtain ⟨hjlo, hjhi⟩ := Finset.mem_Ioc.mp hj
    have hk := hκ dj hdj
    have he := Nat.sub_add_cancel (hsub dj hdj)
    apply mem_rawList_iff.mpr
    refine ⟨hkeep, hds, ?_, ?_, dj.2, by omega, hjhi.trans hell, hu, ?_⟩
    · nlinarith
    · exact (Nat.sub_le _ _).trans (Nat.mul_le_mul_left r hjhi)
    · omega
  exact (Finset.card_image_of_injOn hinj).symm.le.trans (Finset.card_le_card hlands)

#print axioms weighted_injection_loss
#print axioms class_weighted_raw_loss
#print axioms central_card_le_rawList

end LambertDigits.NumberFields.Galois.PureLists
