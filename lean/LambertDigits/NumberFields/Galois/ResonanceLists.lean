import LambertDigits.Certificates.PureExcessDirectLists
import LambertDigits.Poisson.Hits.MarksLift

/-!
# Pure target lists with an arbitrary small exponent

The existing general list proof is used with inner scale parameter 1
and read value t*y. The small exponent κ thus appears additively in the
landing equation and need not be divisible by t. The Poisson field being
read remains y=Z+V with its original budget.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.NumberFields.Galois.PureLists
open LambertDigits.Arithmetic.Model

abbrev rawList (r t : ℕ) (ds : Finset ℕ) (x₀ ell L s : ℕ)
    (κ : ℕ → ℕ → ℕ) (keep : ℕ → Prop) (u y : ℕ) : Finset (ℕ × ℕ) :=
  LambertDigits.Certificates.PureDirectLists.rawList r 1 ds x₀ ell L s κ keep u (t * y)

abbrev list (r t : ℕ) (ds : Finset ℕ) (x₀ ell L s : ℕ)
    (κ : ℕ → ℕ → ℕ) (keep : ℕ → Prop) (u y : ℕ) :
    Finset (Fin (ds.card * (r * ell - r * x₀))) :=
  LambertDigits.Certificates.PureDirectLists.list r 1 ds x₀ ell L s κ keep u (t * y)

/-- This larger finite alphabet contains all possible scaled read values;
unused letters have zero projected reference mass. -/
abbrev alphabet (r : ℕ) (ds : Finset ℕ) (x₀ ell L s : ℕ)
    (κ : ℕ → ℕ → ℕ) (keep : ℕ → Prop) (u : ℕ) :=
  LambertDigits.Certificates.PureDirectLists.alphabet r 1 ds x₀ ell L s κ keep u

theorem mem_rawList_iff {r t : ℕ} {ds : Finset ℕ} {x₀ ell L s u y d z : ℕ}
    {κ : ℕ → ℕ → ℕ} {keep : ℕ → Prop} :
    (d, z) ∈ rawList r t ds x₀ ell L s κ keep u y ↔
      keep u ∧ d ∈ ds ∧ r * x₀ < z ∧ z ≤ r * ell ∧
        ∃ j, 1 ≤ j ∧ j ≤ L ∧ sourceShift d s j = u ∧
          z + t * y + κ d u = r * j := by
  simpa only [rawList, one_mul, add_assoc] using
    (LambertDigits.Certificates.PureDirectLists.mem_rawList_iff
      (r := r) (t := 1) (y := t * y) (κ := κ) (keep := keep))

theorem list_mem_alphabet (r t : ℕ) (ds : Finset ℕ) (x₀ ell L s : ℕ)
    (κ : ℕ → ℕ → ℕ) (keep : ℕ → Prop) (u y : ℕ) :
    list r t ds x₀ ell L s κ keep u y ∈ alphabet r ds x₀ ell L s κ keep u :=
  (LambertDigits.Certificates.PureDirectLists.mem_alphabet_iff (by omega : 0 < (1 : ℕ))).mpr
    ⟨t * y, rfl⟩

theorem list_one_read_per_cell {r t : ℕ} (ht : 0 < t) {ds : Finset ℕ}
    (hpos : ∀ d ∈ ds, 0 < d) {x₀ ell L s u y y' : ℕ}
    {κ : ℕ → ℕ → ℕ} {keep : ℕ → Prop} {a : Fin (ds.card * (r * ell - r * x₀))}
    (hy : a ∈ list r t ds x₀ ell L s κ keep u y)
    (hy' : a ∈ list r t ds x₀ ell L s κ keep u y') : y = y' := by
  have he := LambertDigits.Certificates.PureDirectLists.list_one_read_per_cell
    (by omega : 0 < (1 : ℕ)) hpos hy hy'
  exact Nat.eq_of_mul_eq_mul_left ht he

/-- The actual small exponent enters the co-degree bound without an
additional factor t. The quotient-injection estimate applies. -/
theorem list_inter_le {r t : ℕ} (hr : 0 < r) {ds : Finset ℕ}
    (hpos : ∀ d ∈ ds, 0 < d)
    {x₀ ell L s u u' y y' B : ℕ} {κ : ℕ → ℕ → ℕ} {keep : ℕ → Prop}
    (huu' : u ≠ u') (large : ℕ → ℕ) (small : ℕ → ℕ → ℕ)
    (hsplit : ∀ d ∈ ds, ∀ v, keep v → d ∣ s + v → κ d v = large v + small d v)
    (hsmall : ∀ d ∈ ds, ∀ v, keep v → d ∣ s + v → small d v ≤ B) :
    (list r t ds x₀ ell L s κ keep u y ∩
      list r t ds x₀ ell L s κ keep u' y').card ≤ 2 * B + 1 := by
  simpa only [list, one_mul] using
    LambertDigits.Certificates.PureDirectLists.list_inter_le (t := 1) hr hpos
      (y := t * y) (y' := t * y') huu' large small hsplit hsmall

/-- The arithmetic phase equality is retained even when κ is not a multiple
of t. Here z is the physical coordinate r*h−ρ relative to the word start. -/
theorem landing_phase {r t z y κ j n₀ : ℕ}
    (hland : z + t * y + κ = r * j) :
    Int.ModEq (t : ℤ) ((κ : ℤ) - (r : ℤ) * (n₀ + j))
      (-((r : ℤ) * n₀ + z)) := by
  have hz : (z : ℤ) + (t : ℤ) * y + κ = (r : ℤ) * j := by
    exact_mod_cast hland
  have he : (κ : ℤ) - (r : ℤ) * (n₀ + j) =
      -((r : ℤ) * n₀ + z) - (t : ℤ) * y := by
    push_cast
    linarith
  rw [he]
  exact Int.modEq_iff_dvd.mpr ⟨(y : ℤ), by ring⟩

/-- Geometry for the enlarged finite alphabet and an arbitrary small
exponent. Source deletion and incidence budgets are supplied separately. -/
theorem geometry_of_split {S : Type} [Fintype S] {r k I mStar B : ℕ}
    (hr : 0 < r) {ds : Finset ℕ} (hpos : ∀ d ∈ ds, 0 < d)
    {x₀ ell L : ℕ} (sValue : S → ℕ) (κ : S → ℕ → ℕ → ℕ)
    (keep : S → ℕ → Prop) (large : S → ℕ → ℕ) (small : S → ℕ → ℕ → ℕ)
    (F : ReadField S (ds.card * (r * ell - r * x₀)) k)
    (m : S → Fin k → ℕ)
    (hzul : ∀ s i, F.admissible s i = alphabet r ds x₀ ell L (sValue s) (κ s) (keep s) i.val)
    (hm : ∀ s i, listsMultiplicity ds L (sValue s) (keep s) i.val ≤ m s i)
    (hsum : ∀ s, ∑ i, m s i ≤ I) (hone : ∀ s i, m s i ≤ mStar)
    (hsplit : ∀ s d, d ∈ ds → ∀ v, keep s v → d ∣ sValue s + v →
      κ s d v = large s v + small s d v)
    (hsmall : ∀ s d, d ∈ ds → ∀ v, keep s v → d ∣ sValue s + v → small s d v ≤ B) :
    Geometry F I (2 * B + 1) mStar m := by
  constructor
  · intro s i z hz
    rw [hzul] at hz
    obtain ⟨y, rfl⟩ := (LambertDigits.Certificates.PureDirectLists.mem_alphabet_iff
      (by omega : 0 < (1 : ℕ))).mp hz
    rw [LambertDigits.Certificates.PureDirectLists.card_list]
    exact (LambertDigits.Certificates.PureDirectLists.card_rawList_le _ _ _ _ _ _ _ _ _ _ _).trans (hm s i)
  · exact hsum
  · exact hone
  · intro s i j hij z hz z' hz'
    rw [hzul] at hz hz'
    obtain ⟨y, rfl⟩ := (LambertDigits.Certificates.PureDirectLists.mem_alphabet_iff
      (by omega : 0 < (1 : ℕ))).mp hz
    obtain ⟨y', rfl⟩ := (LambertDigits.Certificates.PureDirectLists.mem_alphabet_iff
      (by omega : 0 < (1 : ℕ))).mp hz'
    have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    simpa only [one_mul] using LambertDigits.Certificates.PureDirectLists.list_inter_le
      (t := 1) hr hpos hne (large s) (small s) (hsplit s) (hsmall s)
  · omega

end LambertDigits.NumberFields.Galois.PureLists
