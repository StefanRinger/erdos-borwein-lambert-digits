import LambertDigits.NumberFields.Galois.ResonanceWindowPhases

/-! # The exact r-lattice at physical half-width rH -/
noncomputable section
open Finset Filter LambertDigits.Arithmetic.Model LambertDigits.Poisson.Hits
open scoped BigOperators Topology Classical
namespace LambertDigits.NumberFields.Galois.WindowLattice

def physicalStart (r : ℕ) (hr : 0 < r) (ds : Finset ℕ) (x0 ell H : ℕ)
    (v : {v // v ∈ windowStarts ds x0 ell (2 * H)}) :
    {v // v ∈ windowStarts ds (r * x0) (r * ell) (2 * (r * H))} :=
  ⟨(v.val.1, r * v.val.2), by
    obtain ⟨ha, hx⟩ := mem_product.mp v.property
    obtain ⟨hx0, hxell⟩ := mem_Ioc.mp hx
    apply mem_product.mpr
    refine ⟨ha, mem_Ioc.mpr ⟨Nat.mul_lt_mul_of_pos_left hx0 hr, ?_⟩⟩
    have hsum : v.val.2 + 2 * H ≤ ell := by omega
    have hm := Nat.mul_le_mul_left r hsum
    have he : r * (v.val.2 + 2 * H) = r * v.val.2 + 2 * (r * H) := by ring
    rw [he] at hm
    omega⟩

def code (r : ℕ) (hr : 0 < r) (ds : Finset ℕ) (x0 ell H G : ℕ)
    (v : {v // v ∈ windowStarts ds x0 ell (2 * H)}) :
    Fin (2 * (r * H) * G) → Fin (ds.card * (r * ell - r * x0) * G) :=
  windowWithMarks (encodedWindow ds (r * x0) (r * ell) (2 * (r * H))
    (physicalStart r hr ds x0 ell H v))

theorem code_injective (r : ℕ) (hr : 0 < r) (ds : Finset ℕ) (x0 ell H G : ℕ)
    (hH : 0 < H) (hG : 0 < G) : Function.Injective (code r hr ds x0 ell H G) := by
  intro v w h
  have hh := encoded_window_injective ds (r * x0) (r * ell) (2 * (r * H))
    (by positivity) (window_with_marks_injective hG h)
  have ha := congrArg (fun z => z.val.1) hh
  have hx := congrArg (fun z => z.val.2) hh
  change v.val.1 = w.val.1 at ha
  change r * v.val.2 = r * w.val.2 at hx
  apply Subtype.ext
  apply Prod.ext ha
  exact Nat.eq_of_mul_eq_mul_left hr hx

def windows (r : ℕ) (hr : 0 < r) (ds : Finset ℕ) (x0 ell H G : ℕ) :
    Finset (Fin (2 * (r * H) * G) → Fin (ds.card * (r * ell - r * x0) * G)) :=
  univ.image (code r hr ds x0 ell H G)

theorem windows_subset (r : ℕ) (hr : 0 < r) (ds : Finset ℕ) (x0 ell H G : ℕ) :
    windows r hr ds x0 ell H G ⊆
      markedWindowFamily ds (r * x0) (r * ell) (2 * (r * H)) G := by
  intro w hw
  obtain ⟨v, _, rfl⟩ := mem_image.mp hw
  exact mem_image.mpr ⟨_, mem_image.mpr ⟨physicalStart r hr ds x0 ell H v, mem_univ _, rfl⟩, rfl⟩

theorem windows_card (r : ℕ) (hr : 0 < r) (ds : Finset ℕ) (x0 ell H G : ℕ)
    (hH : 0 < H) (hG : 0 < G) :
    (windows r hr ds x0 ell H G).card = ds.card * (ell - 2 * H - x0) := by
  rw [windows, card_image_of_injective _ (code_injective r hr ds x0 ell H G hH hG)]
  simpa only [card_univ, Fintype.card_coe] using card_window_starts ds x0 ell (2 * H)

theorem full_card_eq (r : ℕ) (hr : 0 < r) (ds : Finset ℕ) (x0 ell H G : ℕ)
    (hH : 0 < H) (hG : 0 < G) :
    (markedWindowFamily ds (r * x0) (r * ell) (2 * (r * H)) G).card =
      r * (windows r hr ds x0 ell H G).card := by
  rw [card_marked_window_family _ _ _ _ _ hG,
    card_window_family _ _ _ _ (by positivity), windows_card r hr ds x0 ell H G hH hG,
    show 2 * (r * H) = r * (2 * H) by ring,
    ← Nat.mul_sub_left_distrib, ← Nat.mul_sub_left_distrib]
  ring

def fromPair (r : ℕ) (hr : 0 < r) (ds : Finset ℕ) (x0 ell H G : ℕ)
    (a : {a // a ∈ ds}) (x : {x // x ∈ Ioc x0 (ell - 2 * H)}) :
    Fin (2 * (r * H) * G) → Fin (ds.card * (r * ell - r * x0) * G) :=
  code r hr ds x0 ell H G ⟨(a.val, x.val), mem_product.mpr ⟨a.property, x.property⟩⟩

private def startEquiv (ds : Finset ℕ) (x0 ell H : ℕ) :
    {v // v ∈ windowStarts ds x0 ell (2 * H)} ≃
      {a // a ∈ ds} × {x // x ∈ Ioc x0 (ell - 2 * H)} where
  toFun v := (⟨v.val.1, (mem_product.mp v.property).1⟩, ⟨v.val.2, (mem_product.mp v.property).2⟩)
  invFun v := ⟨(v.1.val, v.2.val), mem_product.mpr ⟨v.1.property, v.2.property⟩⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

theorem sum_windows {A : Type*} [AddCommMonoid A]
    (r : ℕ) (hr : 0 < r) (ds : Finset ℕ) (x0 ell H G : ℕ)
    (hH : 0 < H) (hG : 0 < G)
    (f : (Fin (2 * (r * H) * G) → Fin (ds.card * (r * ell - r * x0) * G)) → A) :
    (∑ v ∈ windows r hr ds x0 ell H G, f v) =
      ∑ a : {a // a ∈ ds}, ∑ x : {x // x ∈ Ioc x0 (ell - 2 * H)},
        f (fromPair r hr ds x0 ell H G a x) := by
  rw [windows, sum_image (fun _ _ _ _ h => code_injective r hr ds x0 ell H G hH hG h)]
  calc
    _ = ∑ v : {a // a ∈ ds} × {x // x ∈ Ioc x0 (ell - 2 * H)},
        f (fromPair r hr ds x0 ell H G v.1 v.2) :=
      Fintype.sum_equiv (startEquiv ds x0 ell H) _ _ (fun _ => rfl)
    _ = _ := Fintype.sum_prod_type _

/-- Exact constant r; no boundary loss from selecting full time heights. -/
theorem mean_error_le (r : ℕ) (hr : 0 < r) (ds : Finset ℕ) (x0 ell H G : ℕ)
    (hH : 0 < H) (hG : 0 < G)
    (f : (Fin (2 * (r * H) * G) → Fin (ds.card * (r * ell - r * x0) * G)) → ℝ)
    (hf : ∀ v, 0 ≤ f v) :
    (∑ v ∈ windows r hr ds x0 ell H G, f v) / (windows r hr ds x0 ell H G).card ≤
      (r : ℝ) * ((∑ v ∈ markedWindowFamily ds (r * x0) (r * ell) (2 * (r * H)) G, f v) /
        (markedWindowFamily ds (r * x0) (r * ell) (2 * (r * H)) G).card) := by
  apply WindowSelection.nonneg_mean_subset_le _ _ f hf (windows_subset r hr ds x0 ell H G)
    (r : ℝ) (by exact_mod_cast hr)
  rw [full_card_eq r hr ds x0 ell H G hH hG, Nat.cast_mul]
  exact (mul_div_cancel_left₀ _ (by exact_mod_cast hr.ne' : (r : ℝ) ≠ 0)).le

#print axioms full_card_eq
#print axioms sum_windows
#print axioms mean_error_le
end LambertDigits.NumberFields.Galois.WindowLattice
