import LambertDigits.Arithmetic.Model.MinusArray
import LambertDigits.Binary.ProxyIdentity

/-! # Actual deterministic lists for the binary proxy height `n - t*ω(n)`

The existing minus-array is reused at read value `t*y` and correction `t*κ`.
This proves the exact landing equation, one-read-value property, finite list
alphabet, and arithmetic geometry. The co-degree constant is `2*t*B₁+1`.

The moment and hitting limits are proved in later modules. Their exact
congruence division is in `LambertDigits.Binary.ProxyCollision`: equal binary proxy heights have
source gap `t*q` and ordinary omega difference `q`. The subsequent ordinary
Fourier decomposition in `ProxyFourier` therefore uses the existing
frequency variable after division; no new multiple-arc theorem is needed.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Binary.ProxyLists

def rawList (τ : ℕ) (ds : Finset ℕ) (x₀ ell L s : ℕ)
    (κ : ℕ → ℕ → ℕ) (keep : ℕ → Prop) (u y : ℕ) : Finset (ℕ × ℕ) :=
  LambertDigits.Arithmetic.Model.rawMinusTargetList ds x₀ ell L s (fun d v => τ * κ d v) keep u (τ * y)

theorem mem_rawList_iff {τ : ℕ} {ds : Finset ℕ} {x₀ ell L s u y d x : ℕ}
    {κ : ℕ → ℕ → ℕ} {keep : ℕ → Prop} :
    (d, x) ∈ rawList τ ds x₀ ell L s κ keep u y ↔
      keep u ∧ d ∈ ds ∧ x₀ < x ∧ x ≤ ell ∧
        ∃ j, 1 ≤ j ∧ j ≤ L ∧ LambertDigits.Arithmetic.Model.sourceShift d s j = u ∧
          x + τ * (y + κ d u) = j := by
  simp only [rawList, LambertDigits.Arithmetic.Model.mem_raw_minus_target_list_iff, Nat.mul_add, Nat.add_assoc]

theorem rawList_one_cell_per_word {τ : ℕ} {ds : Finset ℕ}
    (hpos : ∀ d ∈ ds, 0 < d) {x₀ ell L s u y d x x' : ℕ}
    {κ : ℕ → ℕ → ℕ} {keep : ℕ → Prop}
    (hx : (d, x) ∈ rawList τ ds x₀ ell L s κ keep u y)
    (hx' : (d, x') ∈ rawList τ ds x₀ ell L s κ keep u y) : x = x' :=
  LambertDigits.Arithmetic.Model.minus_one_cell_per_word hpos hx hx'

theorem rawList_one_read_per_cell {τ : ℕ} (hτ : 0 < τ) {ds : Finset ℕ}
    (hpos : ∀ d ∈ ds, 0 < d) {x₀ ell L s u y y' d x : ℕ}
    {κ : ℕ → ℕ → ℕ} {keep : ℕ → Prop}
    (hy : (d, x) ∈ rawList τ ds x₀ ell L s κ keep u y)
    (hy' : (d, x) ∈ rawList τ ds x₀ ell L s κ keep u y') : y = y' :=
  Nat.eq_of_mul_eq_mul_left hτ (LambertDigits.Arithmetic.Model.minus_one_read_value_per_cell hpos hy hy')

theorem rawList_inter_le {τ : ℕ} {ds : Finset ℕ}
    (hpos : ∀ d ∈ ds, 0 < d)
    {x₀ ell L s u u' y y' B : ℕ} {κ : ℕ → ℕ → ℕ} {keep : ℕ → Prop}
    (huu' : u ≠ u') (large : ℕ → ℕ) (small : ℕ → ℕ → ℕ)
    (hsplit : ∀ d ∈ ds, ∀ v, keep v → d ∣ s + v → κ d v = large v + small d v)
    (hsmall : ∀ d ∈ ds, ∀ v, keep v → d ∣ s + v → small d v ≤ B) :
    (rawList τ ds x₀ ell L s κ keep u y ∩
      rawList τ ds x₀ ell L s κ keep u' y').card ≤ 2 * (τ * B) + 1 := by
  apply LambertDigits.Arithmetic.Model.hypothetical_minus_codegree hpos huu'
    (fun v => τ * large v) (fun d v => τ * small d v)
  · intro d hd v hv hdv
    rw [hsplit d hd v hv hdv, Nat.mul_add]
  · intro d hd v hv hdv
    exact Nat.mul_le_mul_left τ (hsmall d hd v hv hdv)

/-- The encoded lists are the existing finite-cell lists, with the genuine
scaled read value. -/
def list (τ : ℕ) (ds : Finset ℕ) (x₀ ell L s : ℕ)
    (κ : ℕ → ℕ → ℕ) (keep : ℕ → Prop) (u y : ℕ) :
    Finset (Fin (ds.card * (ell - x₀))) :=
  LambertDigits.Arithmetic.Model.minusTargetList ds x₀ ell L s (fun d v => τ * κ d v) keep u (τ * y)

theorem card_list (τ : ℕ) (ds : Finset ℕ) (x₀ ell L s : ℕ)
    (κ : ℕ → ℕ → ℕ) (keep : ℕ → Prop) (u y : ℕ) :
    (list τ ds x₀ ell L s κ keep u y).card = (rawList τ ds x₀ ell L s κ keep u y).card :=
  LambertDigits.Arithmetic.Model.card_minus_target_list _ _ _ _ _ _ _ _ _

theorem card_list_le (τ : ℕ) (ds : Finset ℕ) (x₀ ell L s : ℕ)
    (κ : ℕ → ℕ → ℕ) (keep : ℕ → Prop) (u y : ℕ) :
    (list τ ds x₀ ell L s κ keep u y).card ≤ LambertDigits.Arithmetic.Model.listsMultiplicity ds L s keep u := by
  rw [card_list]
  exact LambertDigits.Arithmetic.Model.card_raw_minus_target_list_le _ _ _ _ _ _ _ _ _

theorem list_one_read_per_cell {τ : ℕ} (hτ : 0 < τ) {ds : Finset ℕ}
    (hpos : ∀ d ∈ ds, 0 < d) {x₀ ell L s u y y' : ℕ}
    {κ : ℕ → ℕ → ℕ} {keep : ℕ → Prop} {a : Fin (ds.card * (ell - x₀))}
    (hy : a ∈ list τ ds x₀ ell L s κ keep u y)
    (hy' : a ∈ list τ ds x₀ ell L s κ keep u y') : y = y' :=
  Nat.eq_of_mul_eq_mul_left hτ (LambertDigits.Arithmetic.Model.minus_target_list_one_read_value hpos hy hy')

theorem list_inter_le {τ : ℕ} {ds : Finset ℕ}
    (hpos : ∀ d ∈ ds, 0 < d)
    {x₀ ell L s u u' y y' B : ℕ} {κ : ℕ → ℕ → ℕ} {keep : ℕ → Prop}
    (huu' : u ≠ u') (large : ℕ → ℕ) (small : ℕ → ℕ → ℕ)
    (hsplit : ∀ d ∈ ds, ∀ v, keep v → d ∣ s + v → κ d v = large v + small d v)
    (hsmall : ∀ d ∈ ds, ∀ v, keep v → d ∣ s + v → small d v ≤ B) :
    (list τ ds x₀ ell L s κ keep u y ∩
      list τ ds x₀ ell L s κ keep u' y').card ≤ 2 * (τ * B) + 1 := by
  unfold list LambertDigits.Arithmetic.Model.minusTargetList
  rw [← LambertDigits.Arithmetic.Model.encode_list_inter,
    LambertDigits.Arithmetic.Model.card_encode_list ((inter_subset_left).trans
      (LambertDigits.Arithmetic.Model.raw_minus_target_list_subset _ _ _ _ _ _ _ _ _))]
  exact rawList_inter_le hpos huu' large small hsplit hsmall

theorem list_empty_of_large_read {τ : ℕ} (hτ : 0 < τ) {ds : Finset ℕ}
    {x₀ ell L s u y : ℕ} {κ : ℕ → ℕ → ℕ} {keep : ℕ → Prop} (hy : L < y) :
    list τ ds x₀ ell L s κ keep u y = ∅ := by
  have hτy : L < τ * y := by nlinarith
  exact LambertDigits.Arithmetic.Model.minus_target_list_empty_from hτy

/-- A finite alphabet containing exactly the lists obtained from all natural
prime-count read values. -/
def alphabet (τ : ℕ) (ds : Finset ℕ) (x₀ ell L s : ℕ)
    (κ : ℕ → ℕ → ℕ) (keep : ℕ → Prop) (u : ℕ) :
    Finset (Finset (Fin (ds.card * (ell - x₀)))) :=
  insert ∅ ((range (L + 1)).image (list τ ds x₀ ell L s κ keep u))

theorem mem_alphabet_iff {τ : ℕ} (hτ : 0 < τ) {ds : Finset ℕ}
    {x₀ ell L s u : ℕ} {κ : ℕ → ℕ → ℕ} {keep : ℕ → Prop}
    {z : Finset (Fin (ds.card * (ell - x₀)))} :
    z ∈ alphabet τ ds x₀ ell L s κ keep u ↔ ∃ y, z = list τ ds x₀ ell L s κ keep u y := by
  constructor
  · intro hz
    rcases mem_insert.mp hz with hz | hz
    · refine ⟨L + 1, ?_⟩
      rw [hz, list_empty_of_large_read hτ (by omega : L < L + 1)]
    · rcases mem_image.mp hz with ⟨y, _, hy⟩
      exact ⟨y, hy.symm⟩
  · rintro ⟨y, rfl⟩
    by_cases hy : y ≤ L
    · exact mem_insert_of_mem (mem_image.mpr ⟨y, mem_range.mpr (by omega), rfl⟩)
    · rw [list_empty_of_large_read hτ (by omega : L < y)]
      exact mem_insert_self _ _

theorem omega_list_inter_le {τ : ℕ} {ds full : Finset ℕ} {D : ℕ}
    (hpos : ∀ d ∈ ds, 0 < d) (hbound : ∀ d ∈ ds, d ≤ D)
    {x₀ ell L s u u' y y' m₁ B₁ : ℕ} {good : Prop} (A : ℕ → ℕ)
    (hA : ∀ v, A v ≠ 0) (hdA : ∀ d ∈ ds, ∀ v, d ∣ s + v → d ∣ A v)
    (huu' : u ≠ u') :
    (list τ ds x₀ ell L s (fun d v => LambertDigits.Arithmetic.Model.omega (A v / d))
      (LambertDigits.Arithmetic.Model.arithRetained good full D s m₁ B₁ A) u y ∩
     list τ ds x₀ ell L s (fun d v => LambertDigits.Arithmetic.Model.omega (A v / d))
      (LambertDigits.Arithmetic.Model.arithRetained good full D s m₁ B₁ A) u' y').card ≤ 2 * (τ * B₁) + 1 := by
  apply list_inter_le hpos huu'
    (fun v => (LambertDigits.Arithmetic.Model.largePrimeFactors D (A v)).card)
    (fun d v => (LambertDigits.Arithmetic.Model.smallPrimeFactors D (A v / d)).card)
  · intro d hd v _ hdv
    exact LambertDigits.Arithmetic.Model.omega_div_split (hA v) (hpos d hd) (hdA d hd v hdv) (hbound d hd)
  · intro d hd v hv hdv
    exact (LambertDigits.Arithmetic.Model.small_prime_factors_card_div_le (hA v) (hdA d hd v hdv)).trans hv.2.2

/-- Exact kernel geometry for the scaled binary proxy. The field may use any
actual/reference laws supported on these concrete source lists. -/
theorem geometry_scaled_minus {S : Type} [Fintype S] {τ : ℕ} (hτ : 0 < τ)
    {ds full : Finset ℕ} {D x₀ ell L m₁ B₁ : ℕ}
    (hpos : ∀ d ∈ ds, 0 < d) (hbound : ∀ d ∈ ds, d ≤ D) (hsub : ds ⊆ full)
    (sValue : S → ℕ) (good : S → Prop) (A : S → ℕ → ℕ)
    (hA : ∀ s v, A s v ≠ 0)
    (hdA : ∀ s d, d ∈ ds → ∀ v, d ∣ sValue s + v → d ∣ A s v)
    (F : LambertDigits.Arithmetic.Model.ReadField S (ds.card * (ell - x₀)) (D * (L + 1) + 1))
    (hzul : ∀ s i, F.admissible s i =
      alphabet τ ds x₀ ell L (sValue s) (fun d v => LambertDigits.Arithmetic.Model.omega (A s v / d))
        (LambertDigits.Arithmetic.Model.arithRetained (good s) full D (sValue s) m₁ B₁ (A s)) i.val) :
    LambertDigits.Arithmetic.Model.Geometry F (ds.card * L) (2 * (τ * B₁) + 1) m₁
      (fun s i => LambertDigits.Arithmetic.Model.listsMultiplicity ds L (sValue s)
        (LambertDigits.Arithmetic.Model.arithRetained (good s) full D (sValue s) m₁ B₁ (A s)) i.val) := by
  constructor
  · intro s i z hz
    rw [hzul s i] at hz
    obtain ⟨y, rfl⟩ := (mem_alphabet_iff hτ).mp hz
    exact card_list_le _ _ _ _ _ _ _ _ _ _
  · intro s
    simpa only [Fin.sum_univ_eq_sum_range] using
      LambertDigits.Arithmetic.Model.sum_lists_multiplicity_le ds (range (D * (L + 1) + 1)) L (sValue s)
        (LambertDigits.Arithmetic.Model.arithRetained (good s) full D (sValue s) m₁ B₁ (A s))
  · intro s i
    exact LambertDigits.Arithmetic.Model.lists_multiplicity_le_to_deletion hpos hsub L (sValue s) m₁
      (LambertDigits.Arithmetic.Model.arithRetained (good s) full D (sValue s) m₁ B₁ (A s))
      (fun _ ht => ht.2.1) i.val
  · intro s i j hij z hz z' hz'
    rw [hzul s i] at hz
    rw [hzul s j] at hz'
    obtain ⟨y, rfl⟩ := (mem_alphabet_iff hτ).mp hz
    obtain ⟨y', rfl⟩ := (mem_alphabet_iff hτ).mp hz'
    exact omega_list_inter_le hpos hbound (A s) (hA s) (hdA s) (fun h => hij (Fin.ext h))
  · omega

/-- The landing relation gives the literal integer proxy height after the
existing source restoration identifies `n` and its prime-count read. -/
theorem rawList_proxyHeight {τ : ℕ} {ds : Finset ℕ}
    (hpos : ∀ d ∈ ds, 0 < d) {x₀ ell L s u y d x n b : ℕ}
    {κ : ℕ → ℕ → ℕ} {keep : ℕ → Prop}
    (hx : (d, x) ∈ rawList τ ds x₀ ell L s κ keep u y)
    (hsource : n = b + LambertDigits.Arithmetic.Model.positionsIndex d s u)
    (hread : LambertDigits.Digits.Laws.omega n = y + κ d u) :
    proxyHeight 1 τ n = (b : ℤ) + x := by
  obtain ⟨_, hd, _, _, j, _, _, hj, hland⟩ := mem_rawList_iff.mp hx
  rw [LambertDigits.Arithmetic.Model.positions_index_eq (hpos d hd) hj] at hsource
  have hlandZ : (x : ℤ) + (τ : ℤ) * ((y : ℤ) + κ d u) = j := by exact_mod_cast hland
  unfold proxyHeight
  rw [Nat.div_one, hread, hsource]
  push_cast
  omega

#print axioms mem_rawList_iff
#print axioms list_one_read_per_cell
#print axioms omega_list_inter_le
#print axioms geometry_scaled_minus
#print axioms rawList_proxyHeight

end LambertDigits.Binary.ProxyLists
