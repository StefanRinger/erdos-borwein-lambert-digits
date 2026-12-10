import LambertDigits.Arithmetic.Model.MinusArray
import LambertDigits.Probability.Data
import Mathlib.Algebra.BigOperators.Field

/-! # The unmarked arithmetic windows

The initial range is literally `x₀ < x ≤ ell - R`; the `R` cells
of a window are `(d,x+j+1)` for `j: Fin R`. The family does not
depend on the initial value. In particular, discarded initial classes
retain all windows and cells.

Every statement in this module is deterministic. The control of
admissible lists applies to every hypothetical reading value.
-/

noncomputable section
open scoped BigOperators Classical
open Finset

namespace LambertDigits.Poisson.Hits

/-- Exactly the window starts from Proposition, binary case.
-/
def windowStarts (ds : Finset ℕ) (x₀ ell R : ℕ) : Finset (ℕ × ℕ) :=
  ds ×ˢ Ioc x₀ (ell - R)

@[simp] theorem card_window_starts (ds : Finset ℕ) (x₀ ell R : ℕ) :
    (windowStarts ds x₀ ell R).card = ds.card * (ell - R - x₀) := by
  simp [windowStarts]

/-- The unencoded `j+1`st cell of a window start belongs to the array. -/
def windowCell (ds : Finset ℕ) (x₀ ell R : ℕ)
    (v : {v // v ∈ windowStarts ds x₀ ell R}) (j : Fin R) :
    {a // a ∈ LambertDigits.Arithmetic.Model.cells ds x₀ ell} :=
  ⟨(v.val.1, v.val.2 + j.val + 1), by
    rcases mem_product.mp v.property with ⟨hd, hx⟩
    rcases mem_Ioc.mp hx with ⟨hx₀, hxell⟩
    have hj := j.isLt
    change (v.val.1, v.val.2 + j.val + 1) ∈ ds ×ˢ Ioc x₀ ell
    refine mem_product.mpr ⟨hd, mem_Ioc.mpr ⟨by omega, ?_⟩⟩
    omega⟩

/-- The ordered window in the unchanged cell type `Fin J`. -/
def encodedWindow (ds : Finset ℕ) (x₀ ell R : ℕ)
    (v : {v // v ∈ windowStarts ds x₀ ell R}) :
    Fin R → Fin (ds.card * (ell - x₀)) :=
  fun j => LambertDigits.Arithmetic.Model.cellsEncoding ds x₀ ell (windowCell ds x₀ ell R v j)

theorem encoded_window_distinct (ds : Finset ℕ) (x₀ ell R : ℕ)
    (v : {v // v ∈ windowStarts ds x₀ ell R}) :
    Function.Injective (encodedWindow ds x₀ ell R v) := by
  intro j j' h
  have he := (LambertDigits.Arithmetic.Model.cellsEncoding ds x₀ ell).injective h
  have hx := congrArg (fun a => a.val.2) he
  dsimp [windowCell] at hx
  apply Fin.ext
  omega

/-- At a fixed window position, the cell determines the start uniquely. -/
theorem encoded_window_start_injective (ds : Finset ℕ) (x₀ ell R : ℕ)
    (j : Fin R) :
    Function.Injective (fun v => encodedWindow ds x₀ ell R v j) := by
  intro v v' h
  have he := (LambertDigits.Arithmetic.Model.cellsEncoding ds x₀ ell).injective h
  have hd := congrArg (fun a => a.val.1) he
  have hx := congrArg (fun a => a.val.2) he
  apply Subtype.ext
  apply Prod.ext
  · exact hd
  · dsimp [windowCell] at hx
    omega

theorem encoded_window_injective (ds : Finset ℕ) (x₀ ell R : ℕ) (hR : 0 < R) :
    Function.Injective (encodedWindow ds x₀ ell R) := by
  intro v v' h
  exact encoded_window_start_injective ds x₀ ell R ⟨0, hR⟩ (congrFun h ⟨0, hR⟩)

/-- The full family; no selection is made based on the realized field. -/
def windowFamily (ds : Finset ℕ) (x₀ ell R : ℕ) :
    Finset (Fin R → Fin (ds.card * (ell - x₀))) :=
  univ.image (encodedWindow ds x₀ ell R)

theorem card_window_family (ds : Finset ℕ) (x₀ ell R : ℕ) (hR : 0 < R) :
    (windowFamily ds x₀ ell R).card = ds.card * (ell - R - x₀) := by
  rw [windowFamily, card_image_of_injective _ (encoded_window_injective ds x₀ ell R hR)]
  simpa using card_window_starts ds x₀ ell R

/-- A window with explicit word and start coordinates. -/
def windowFromPair (ds : Finset ℕ) (x₀ ell R : ℕ)
    (d : {d // d ∈ ds}) (x : {x // x ∈ Ioc x₀ (ell - R)}) :
    Fin R → Fin (ds.card * (ell - x₀)) :=
  encodedWindow ds x₀ ell R
    ⟨(d.val, x.val), mem_product.mpr ⟨d.property, x.property⟩⟩

private def windowStartEquiv (ds : Finset ℕ) (x₀ ell R : ℕ) :
    {v // v ∈ windowStarts ds x₀ ell R} ≃
      {d // d ∈ ds} × {x // x ∈ Ioc x₀ (ell - R)} where
  toFun v :=
    (⟨v.val.1, (mem_product.mp v.property).1⟩,
      ⟨v.val.2, (mem_product.mp v.property).2⟩)
  invFun v := ⟨(v.1.val, v.2.val), mem_product.mpr ⟨v.1.property, v.2.property⟩⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

/-- Exact decomposition by d and x; in the binary case there is no phase boundary. -/
theorem sum_window_family {E : Type*} [AddCommMonoid E]
    (ds : Finset ℕ) (x₀ ell R : ℕ) (hR : 0 < R)
    (f : (Fin R → Fin (ds.card * (ell - x₀))) → E) :
    (∑ w ∈ windowFamily ds x₀ ell R, f w) =
      ∑ d : {d // d ∈ ds}, ∑ x : {x // x ∈ Ioc x₀ (ell - R)},
        f (windowFromPair ds x₀ ell R d x) := by
  rw [windowFamily, sum_image (fun _ _ _ _ h =>
    encoded_window_injective ds x₀ ell R hR h)]
  calc
    _ = ∑ v : {d // d ∈ ds} × {x // x ∈ Ioc x₀ (ell - R)},
        f (windowFromPair ds x₀ ell R v.1 v.2) :=
      Fintype.sum_equiv (windowStartEquiv ds x₀ ell R) _ _ (fun _ => rfl)
    _ = _ := Fintype.sum_prod_type _

/-- The global window average is exactly the full word average of the
identically normalized start averages. In particular, an absolute error
already taken is preserved when the averages are rearranged. -/
theorem mean_window_family {E : Type*} [Field E]
    (ds : Finset ℕ) (x₀ ell R : ℕ) (hR : 0 < R)
    (f : (Fin R → Fin (ds.card * (ell - x₀))) → E) :
    (∑ w ∈ windowFamily ds x₀ ell R, f w) /
        ((windowFamily ds x₀ ell R).card : E) =
      (∑ d : {d // d ∈ ds},
        (∑ x : {x // x ∈ Ioc x₀ (ell - R)}, f (windowFromPair ds x₀ ell R d x)) /
          (ell - R - x₀ : ℕ)) / (ds.card : E) := by
  rw [sum_window_family ds x₀ ell R hR, card_window_family ds x₀ ell R hR,
    ← sum_div, div_div, Nat.cast_mul, mul_comm (ds.card : E)]

/-- A fixed cell belongs to at most `R` windows. -/
theorem window_family_overlap (ds : Finset ℕ) (x₀ ell R : ℕ) (hR : 0 < R)
    (a : Fin (ds.card * (ell - x₀))) :
    ((windowFamily ds x₀ ell R).filter fun w => ∃ j, w j = a).card ≤ R := by
  classical
  let T := (windowFamily ds x₀ ell R).filter fun w => ∃ j, w j = a
  let pick : (Fin R → Fin (ds.card * (ell - x₀))) → Fin R :=
    fun w => if h : ∃ j, w j = a then Classical.choose h else ⟨0, hR⟩
  have hpick : ∀ w ∈ T, w (pick w) = a := by
    intro w hw
    have hw' : ∃ j, w j = a := (mem_filter.mp hw).2
    simpa only [pick, dif_pos hw'] using Classical.choose_spec hw'
  have hinj : Set.InjOn pick T := by
    intro w hw w' hw' he
    obtain ⟨v, _, rfl⟩ := mem_image.mp (mem_filter.mp hw).1
    obtain ⟨v', _, rfl⟩ := mem_image.mp (mem_filter.mp hw').1
    have hz := hpick _ hw
    have hz' := hpick _ hw'
    rw [he] at hz
    have hv := encoded_window_start_injective ds x₀ ell R _ (hz.trans hz'.symm)
    exact congrArg (encodedWindow ds x₀ ell R) hv
  have hc : T.card ≤ (univ : Finset (Fin R)).card :=
    card_le_card_of_injOn pick (fun _ _ => mem_univ _) hinj
  simpa only [card_univ, Fintype.card_fin] using hc

/-- The window count is at least half the cell count once the fixed
boundary loss `R` is at most half the word length. -/
theorem window_family_density (ds : Finset ℕ) (x₀ ell R : ℕ) (hR : 0 < R)
    (hbreit : 2 * R ≤ ell - x₀) :
    (1 / 2 : ℝ) * (ds.card * (ell - x₀) : ℕ) ≤
      ((windowFamily ds x₀ ell R).card : ℝ) := by
  rw [card_window_family ds x₀ ell R hR]
  have hnat : ell - x₀ ≤ 2 * (ell - R - x₀) := by omega
  have hmul := Nat.mul_le_mul_left ds.card hnat
  have hreal : (ds.card * (ell - x₀) : ℕ) ≤
      (2 : ℝ) * (ds.card * (ell - R - x₀) : ℕ) := by
    have hmul' : ds.card * (ell - x₀) ≤ 2 * (ds.card * (ell - R - x₀)) := by
      simpa only [Nat.mul_left_comm ds.card 2] using hmul
    exact_mod_cast hmul'
  linarith

private theorem encoding_mem_list_iff {ds : Finset ℕ} {x₀ ell : ℕ}
    (v : {v // v ∈ LambertDigits.Arithmetic.Model.cells ds x₀ ell}) (A : Finset (ℕ × ℕ)) :
    LambertDigits.Arithmetic.Model.cellsEncoding ds x₀ ell v ∈ LambertDigits.Arithmetic.Model.encodeList ds x₀ ell A ↔
      v.val ∈ A := by
  constructor
  · intro h
    obtain ⟨v', hv', he⟩ := mem_map.mp h
    have hv : v' = v := (LambertDigits.Arithmetic.Model.cellsEncoding ds x₀ ell).injective he
    subst v'
    simpa only [mem_subtype] using hv'
  · intro h
    exact mem_map.mpr ⟨v, by simpa only [mem_subtype] using h, rfl⟩

/-- The single-hit property holds on the entire hypothetical minus list. -/
theorem minus_window_single_hits (ds : Finset ℕ) (x₀ ell R L s : ℕ)
    (hpos : ∀ d ∈ ds, 0 < d) (κ : ℕ → ℕ → ℕ) (retained : ℕ → Prop)
    (t y : ℕ) (v : {v // v ∈ windowStarts ds x₀ ell R}) :
    (univ.filter fun j => encodedWindow ds x₀ ell R v j ∈
      LambertDigits.Arithmetic.Model.minusTargetList ds x₀ ell L s κ retained t y).card ≤ 1 := by
  apply card_le_one.mpr
  intro j hj j' hj'
  have hm := (mem_filter.mp hj).2
  have hm' := (mem_filter.mp hj').2
  have hraw := (encoding_mem_list_iff (windowCell ds x₀ ell R v j)
    (LambertDigits.Arithmetic.Model.rawMinusTargetList ds x₀ ell L s κ retained t y)).mp hm
  have hraw' := (encoding_mem_list_iff (windowCell ds x₀ ell R v j')
    (LambertDigits.Arithmetic.Model.rawMinusTargetList ds x₀ ell L s κ retained t y)).mp hm'
  have he := LambertDigits.Arithmetic.Model.minus_one_cell_per_word hpos hraw hraw'
  apply Fin.ext
  omega

/-- A complete window scheme for every direct core realization of the
unmarked minus array. The core contract `S_W` is not assumed. -/
def minusWindowScheme {S : Type*} [Fintype S]
    (ds : Finset ℕ) (x₀ ell R L k : ℕ)
    (hR : 0 < R) (hbreit : 2 * R ≤ ell - x₀)
    (hpos : ∀ d ∈ ds, 0 < d)
    (sWert : S → ℕ) (κ : S → ℕ → ℕ → ℕ) (retained : S → ℕ → Prop)
    (F : LambertDigits.Probability.ReadField S (ds.card * (ell - x₀)) k)
    (hzul : ∀ s i, F.admissible s i = LambertDigits.Arithmetic.Model.minusAdmissibleLists ds x₀ ell L
      (sWert s) (κ s) (retained s) i.val) :
    LambertDigits.Probability.WindowScheme F R (1 / 2) R where
  window := fun _ => windowFamily ds x₀ ell R
  distinct := by
    intro s w hw
    obtain ⟨v, _, rfl⟩ := mem_image.mp hw
    exact encoded_window_distinct ds x₀ ell R v
  density := fun _ => window_family_density ds x₀ ell R hR hbreit
  overlap := by
    intro s a
    exact_mod_cast window_family_overlap ds x₀ ell R hR a
  singleHits := by
    intro s i z hz w hw
    rw [hzul s i] at hz
    obtain ⟨y, rfl⟩ := LambertDigits.Arithmetic.Model.mem_minus_admissible_lists_iff.mp hz
    obtain ⟨v, _, rfl⟩ := mem_image.mp hw
    exact minus_window_single_hits ds x₀ ell R L (sWert s)
      hpos (κ s) (retained s) i.val y v

#print axioms card_window_family
#print axioms mean_window_family
#print axioms window_family_overlap
#print axioms minus_window_single_hits
#print axioms minusWindowScheme

end LambertDigits.Poisson.Hits
