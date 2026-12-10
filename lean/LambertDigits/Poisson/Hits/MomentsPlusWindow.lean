import LambertDigits.Poisson.Hits.WindowAdapter
import LambertDigits.Poisson.Hits.MomentsPlus

/-! # Direct S-W windows for the hypothetical plus lists

The family remains literally `x₀ < x ≤ ell−R`. Only the landing rule
of the existing plus array is inserted; window geometry and all
initial weights remain unchanged.
-/

noncomputable section
open scoped BigOperators Classical
open Finset Filter

namespace LambertDigits.Poisson.Hits
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray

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

/-- The single-hit property holds on the entire hypothetical plus list. -/
theorem plus_window_single_hits (ds : Finset ℕ) (x₀ ell R L s : ℕ)
    (hpos : ∀ d ∈ ds, 0 < d) (κ : ℕ → ℕ → ℕ) (retained : ℕ → Prop)
    (t y : ℕ) (v : {v // v ∈ windowStarts ds x₀ ell R}) :
    (univ.filter fun j => encodedWindow ds x₀ ell R v j ∈
      LambertDigits.Arithmetic.Model.targetList ds x₀ ell L s κ retained t y).card ≤ 1 := by
  apply card_le_one.mpr
  intro j hj j' hj'
  have hm := (mem_filter.mp hj).2
  have hm' := (mem_filter.mp hj').2
  have hraw := (encoding_mem_list_iff (windowCell ds x₀ ell R v j)
    (LambertDigits.Arithmetic.Model.rawTargetList ds x₀ ell L s κ retained t y)).mp hm
  have hraw' := (encoding_mem_list_iff (windowCell ds x₀ ell R v j')
    (LambertDigits.Arithmetic.Model.rawTargetList ds x₀ ell L s κ retained t y)).mp hm'
  have he := LambertDigits.Arithmetic.Model.one_cell_per_word hpos hraw hraw'
  apply Fin.ext
  omega

/-- A complete window scheme for every direct core realization of the
unmarked plus array. The core contract `S_W` is not assumed. -/
def plusWindowScheme {S : Type*} [Fintype S]
    (ds : Finset ℕ) (x₀ ell R L k : ℕ)
    (hR : 0 < R) (hbreit : 2 * R ≤ ell - x₀)
    (hpos : ∀ d ∈ ds, 0 < d)
    (sWert : S → ℕ) (κ : S → ℕ → ℕ → ℕ) (retained : S → ℕ → Prop)
    (F : LambertDigits.Probability.ReadField S (ds.card * (ell - x₀)) k)
    (hzul : ∀ s i, F.admissible s i = LambertDigits.Arithmetic.Model.admissibleLists ds x₀ ell L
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
    obtain ⟨y, rfl⟩ := LambertDigits.Arithmetic.Model.mem_admissible_lists_iff.mp hz
    obtain ⟨v, _, rfl⟩ := mem_image.mp hw
    exact plus_window_single_hits ds x₀ ell R L (sWert s)
      hpos (κ s) (retained s) i.val y v

/-- The unchanged plus array in the data type of the established core. -/
def plusKernelField (Y eta : ℝ) (gut : Fin (Q Y) → Prop)
    (K : ∀ s : Fin (Q Y), ModelCoupling Y s) :
    LambertDigits.Probability.ReadField (Fin (Q Y)) (J Y eta) (k Y) :=
  arithToKernel (LambertDigits.Arithmetic.Model.PaperArray.kernelField Y eta gut K)

/-- Concrete original plus windows for every hypothetical list. -/
def plusKernelWindowScheme (Y eta : ℝ) (R : ℕ) (hR : 0 < R)
    (hbreit : 2 * R ≤ ell Y - x0 Y)
    (gut : Fin (Q Y) → Prop) (K : ∀ s : Fin (Q Y), ModelCoupling Y s) :
    LambertDigits.Probability.WindowScheme (plusKernelField Y eta gut K) R (1 / 2) R :=
  plusWindowScheme (words Y eta) (x0 Y) (ell Y) R (LPrime Y) (k Y)
    hR hbreit (fun _ hd => dilations_pos hd)
    Fin.val (kappa Y) (retained Y gut) (plusKernelField Y eta gut K) (fun _ _ => rfl)

@[simp] theorem plus_kernel_window_scheme_family (Y eta : ℝ) (R : ℕ) (hR : 0 < R)
    (hbreit : 2 * R ≤ ell Y - x0 Y)
    (gut : Fin (Q Y) → Prop) (K : ∀ s : Fin (Q Y), ModelCoupling Y s)
    (s : Fin (Q Y)) :
    (plusKernelWindowScheme Y eta R hR hbreit gut K).window s =
      windowFamily (words Y eta) (x0 Y) (ell Y) R := rfl

#print axioms plus_window_single_hits
#print axioms plusWindowScheme
#print axioms plusKernelWindowScheme

end LambertDigits.Poisson.Hits
