import LambertDigits.Pisot.Transfer.CubeGrowth
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Two thresholds and spectral strips for cube itineraries

The sign patterns are connected here to the actual half-open cube labels.
The two thresholds for each time and coordinate also account for equality
on a lattice boundary.
-/

noncomputable section
open Finset LambertDigits.Pisot.Geometry
open scoped Classical

namespace LambertDigits.Pisot.Transfer

/-- Within a unit neighborhood of a fixed reference point, two integer
thresholds suffice to determine the actual floor function. -/
theorem floor_eq_of_two_thresholds (x y z : ℝ)
    (hx : |x - z| < 1) (hy : |y - z| < 1)
    (h₀ : ((⌊z⌋ : ℤ) : ℝ) ≤ x ↔ ((⌊z⌋ : ℤ) : ℝ) ≤ y)
    (h₁ : ((⌊z⌋ : ℤ) : ℝ) + 1 ≤ x ↔ ((⌊z⌋ : ℤ) : ℝ) + 1 ≤ y) :
    ⌊x⌋ = ⌊y⌋ := by
  let n : ℤ := ⌊z⌋
  have hzn : (n : ℝ) ≤ z := Int.floor_le z
  have hzn' : z < (n : ℝ) + 1 := Int.lt_floor_add_one z
  have hxl : ((n - 1 : ℤ) : ℝ) ≤ x := by
    push_cast
    linarith [(abs_lt.mp hx).1]
  have hyl : ((n - 1 : ℤ) : ℝ) ≤ y := by
    push_cast
    linarith [(abs_lt.mp hy).1]
  have hxu : x < ((n + 1 : ℤ) : ℝ) + 1 := by
    push_cast
    linarith [(abs_lt.mp hx).2]
  have hyu : y < ((n + 1 : ℤ) : ℝ) + 1 := by
    push_cast
    linarith [(abs_lt.mp hy).2]
  by_cases hn : (n : ℝ) ≤ x
  · have hny : (n : ℝ) ≤ y := h₀.mp hn
    by_cases hn1 : (n : ℝ) + 1 ≤ x
    · have hn1y : (n : ℝ) + 1 ≤ y := h₁.mp hn1
      have hfx : ⌊x⌋ = n + 1 := Int.floor_eq_iff.mpr ⟨by exact_mod_cast hn1, hxu⟩
      have hfy : ⌊y⌋ = n + 1 := Int.floor_eq_iff.mpr ⟨by exact_mod_cast hn1y, hyu⟩
      exact hfx.trans hfy.symm
    · have hn1y : ¬ (n : ℝ) + 1 ≤ y := fun hy => hn1 (h₁.mpr hy)
      exact (Int.floor_eq_iff.mpr ⟨hn, lt_of_not_ge hn1⟩).trans
        (Int.floor_eq_iff.mpr ⟨hny, lt_of_not_ge hn1y⟩).symm
  · have hny : ¬ (n : ℝ) ≤ y := fun hy => hn (h₀.mpr hy)
    have hfx : ⌊x⌋ = n - 1 := Int.floor_eq_iff.mpr
      ⟨hxl, by push_cast; linarith [lt_of_not_ge hn]⟩
    have hfy : ⌊y⌋ = n - 1 := Int.floor_eq_iff.mpr
      ⟨hyl, by push_cast; linarith [lt_of_not_ge hny]⟩
    exact hfx.trans hfy.symm

/-- Equal lattice coordinates before quotienting give equal actual
torus labels. No boundary set is removed. -/
theorem cubeCoordinate_eq_of_scaled_floor_eq (J : ℕ) (hJ : 0 < J)
    (θ x y : ℝ) (hfloor : ⌊(J : ℝ) * (x - θ)⌋ = ⌊(J : ℝ) * (y - θ)⌋) :
    cubeCoordinate J hJ θ (x : UnitAddCircle) =
      cubeCoordinate J hJ θ (y : UnitAddCircle) := by
  have hbase : ⌊x - θ⌋ = ⌊y - θ⌋ := by
    rw [← Int.natCast_mul_floor_div_cancel hJ.ne' (x - θ),
      ← Int.natCast_mul_floor_div_cancel hJ.ne' (y - θ), hfloor]
  have hfract (t : ℝ) : ⌊(J : ℝ) * Int.fract t⌋ =
      ⌊(J : ℝ) * t⌋ - (J : ℤ) * ⌊t⌋ := by
    rw [Int.fract, mul_sub]
    have hh : (J : ℝ) * (⌊t⌋ : ℝ) = (((J : ℤ) * ⌊t⌋ : ℤ) : ℝ) := by
      push_cast
      rfl
    rw [hh, Int.floor_sub_intCast]
  have heq : ⌊(J : ℝ) * Int.fract (x - θ)⌋ =
      ⌊(J : ℝ) * Int.fract (y - θ)⌋ := by
    rw [hfract, hfract, hfloor, hbase]
  apply Fin.ext
  change ⌊(J : ℝ) * LambertDigits.Digits.Laws.circleRep ((x : UnitAddCircle) - (θ : UnitAddCircle))⌋₊ =
    ⌊(J : ℝ) * LambertDigits.Digits.Laws.circleRep ((y : UnitAddCircle) - (θ : UnitAddCircle))⌋₊
  simp only [← AddCircle.coe_sub, LambertDigits.Digits.Laws.circleRep_coe]
  rw [← Int.floor_toNat, ← Int.floor_toNat, heq]

section ThresholdWords

variable {q r : ℕ}

abbrev CubeThresholdIndex (q r : ℕ) := Fin r × Fin q × Bool

def cubeThresholdNormal (A : Matrix (Fin q) (Fin q) ℤ) (J : ℕ)
    (r : ℕ) (i : CubeThresholdIndex q r) : (Fin q → ℝ) →ₗ[ℝ] ℝ :=
  (J : ℝ) • ((LinearMap.proj i.2.1).comp (realMatrixMap A ^ i.1.val))

def cubeThresholdOffset (A : Matrix (Fin q) (Fin q) ℤ) (J : ℕ)
    (θ z : Fin q → ℝ) (r : ℕ) (i : CubeThresholdIndex q r) : ℝ :=
  -(J : ℝ) * θ i.2.1 -
    (⌊(J : ℝ) * (realMatrixOrbit A z i.1.val i.2.1 - θ i.2.1)⌋ : ℝ) -
      if i.2.2 then 1 else 0

theorem cubeThreshold_sign_iff (A : Matrix (Fin q) (Fin q) ℤ) (J : ℕ)
    (θ z x : Fin q → ℝ) (i : CubeThresholdIndex q r) :
    (0 ≤ cubeThresholdNormal A J r i x + cubeThresholdOffset A J θ z r i) ↔
      (⌊(J : ℝ) * (realMatrixOrbit A z i.1.val i.2.1 - θ i.2.1)⌋ : ℝ) +
        (if i.2.2 then 1 else 0) ≤
          (J : ℝ) * (realMatrixOrbit A x i.1.val i.2.1 - θ i.2.1) := by
  change (0 ≤ (J : ℝ) * realMatrixOrbit A x i.1.val i.2.1 +
    (-(J : ℝ) * θ i.2.1 -
      (⌊(J : ℝ) * (realMatrixOrbit A z i.1.val i.2.1 - θ i.2.1)⌋ : ℝ) -
      (if i.2.2 then 1 else 0))) ↔ _
  constructor <;> intro h <;> nlinarith

/-- On a small dynamical cell, equality of the `2qr` affine signs implies
equality of the literal half-open torus itinerary. -/
theorem cubeItinerary_eq_of_thresholdPattern_eq
    (A : Matrix (Fin q) (Fin q) ℤ) (J : ℕ) (hJ : 0 < J)
    (θ z x y : Fin q → ℝ)
    (hx : ∀ k : Fin r, ‖realMatrixOrbit A x k.val - realMatrixOrbit A z k.val‖ < 1 / (J : ℝ))
    (hy : ∀ k : Fin r, ‖realMatrixOrbit A y k.val - realMatrixOrbit A z k.val‖ < 1 / (J : ℝ))
    (hpattern : affineNonnegPattern (cubeThresholdNormal A J r)
        (cubeThresholdOffset A J θ z r) x =
      affineNonnegPattern (cubeThresholdNormal A J r)
        (cubeThresholdOffset A J θ z r) y) :
    cubeItinerary A J hJ θ (torusQuotient x) r 0 =
      cubeItinerary A J hJ θ (torusQuotient y) r 0 := by
  have hJr : (0 : ℝ) < J := by exact_mod_cast hJ
  have hsign (i : CubeThresholdIndex q r) :
      (0 ≤ cubeThresholdNormal A J r i x + cubeThresholdOffset A J θ z r i) ↔
      (0 ≤ cubeThresholdNormal A J r i y + cubeThresholdOffset A J θ z r i) := by
    rw [← mem_affineNonnegPattern, ← mem_affineNonnegPattern, hpattern]
  funext k i
  simp only [cubeItinerary, Nat.zero_add, torus_iterate_eq_realMatrixOrbit,
    cubeLabel, torusQuotient]
  apply cubeCoordinate_eq_of_scaled_floor_eq J hJ
  apply floor_eq_of_two_thresholds
    ((J : ℝ) * (realMatrixOrbit A x k.val i - θ i))
    ((J : ℝ) * (realMatrixOrbit A y k.val i - θ i))
    ((J : ℝ) * (realMatrixOrbit A z k.val i - θ i))
  · have hh := (norm_le_pi_norm (realMatrixOrbit A x k.val - realMatrixOrbit A z k.val) i).trans_lt (hx k)
    simp only [Pi.sub_apply, Real.norm_eq_abs] at hh
    have hid : (J : ℝ) * (realMatrixOrbit A x k.val i - θ i) -
        (J : ℝ) * (realMatrixOrbit A z k.val i - θ i) =
      (J : ℝ) * (realMatrixOrbit A x k.val i - realMatrixOrbit A z k.val i) := by ring
    rw [hid, abs_mul, abs_of_pos hJr]
    simpa only [mul_comm] using (lt_div_iff₀ hJr).mp hh
  · have hh := (norm_le_pi_norm (realMatrixOrbit A y k.val - realMatrixOrbit A z k.val) i).trans_lt (hy k)
    simp only [Pi.sub_apply, Real.norm_eq_abs] at hh
    have hid : (J : ℝ) * (realMatrixOrbit A y k.val i - θ i) -
        (J : ℝ) * (realMatrixOrbit A z k.val i - θ i) =
      (J : ℝ) * (realMatrixOrbit A y k.val i - realMatrixOrbit A z k.val i) := by ring
    rw [hid, abs_mul, abs_of_pos hJr]
    simpa only [mul_comm] using (lt_div_iff₀ hJr).mp hh
  · simpa only [cubeThreshold_sign_iff, Bool.false_eq_true, if_false, add_zero]
      using hsign (k, i, false)
  · simpa only [cubeThreshold_sign_iff, if_true]
      using hsign (k, i, true)

end ThresholdWords

/-- A map constant on the fibers of another map has no more values on
a finite source. This elementary factorization preserves every value. -/
theorem card_image_le_card_image_of_fibers {Ω W P : Type*}
    [DecidableEq W] [DecidableEq P] (s : Finset Ω) (f : Ω → W) (p : Ω → P)
    (hf : ∀ x ∈ s, ∀ y ∈ s, p x = p y → f x = f y) :
    (s.image f).card ≤ (s.image p).card := by
  let lift : (s.image f) → Ω := fun w => Classical.choose (mem_image.mp w.property)
  have hspec (w : s.image f) : lift w ∈ s ∧ f (lift w) = w.val :=
    Classical.choose_spec (mem_image.mp w.property)
  let F : (s.image f) → (s.image p) :=
    fun w => ⟨p (lift w), mem_image.mpr ⟨lift w, (hspec w).1, rfl⟩⟩
  apply Finset.card_le_card_of_injective (f := F)
  intro w w' hww'
  apply Subtype.ext
  rw [← (hspec w).2, ← (hspec w').2]
  apply hf (lift w) (hspec w).1 (lift w') (hspec w').1
  exact congrArg Subtype.val hww'

section CellCounting

variable {q r : ℕ}

theorem cubeWords_finite_cell_card_le
    (A : Matrix (Fin q) (Fin q) ℤ) (J : ℕ) (hJ : 0 < J)
    (θ z : Fin q → ℝ) (s : Finset (Fin q → ℝ))
    (hcell : ∀ x ∈ s, ∀ k : Fin r,
      ‖realMatrixOrbit A x k.val - realMatrixOrbit A z k.val‖ < 1 / (J : ℝ)) :
    (s.image (fun x => cubeItinerary A J hJ θ (torusQuotient x) r 0)).card ≤
      (q + 1) * (2 * r * q + 1) ^ q := by
  let L := cubeThresholdNormal A J r
  let b := cubeThresholdOffset A J θ z r
  let p := affineNonnegPattern L b
  calc
    _ ≤ (s.image p).card := card_image_le_card_image_of_fibers s _ p
      (fun x hx y hy hxy => cubeItinerary_eq_of_thresholdPattern_eq A J hJ θ z x y
        (hcell x hx) (hcell y hy) hxy)
    _ ≤ (affineNonnegPatterns L b Set.univ).card := by
      apply Finset.card_le_card
      intro t ht
      obtain ⟨x, _hx, rfl⟩ := mem_image.mp ht
      exact (mem_affineNonnegPatterns L b Set.univ _).mpr ⟨x, Set.mem_univ _, rfl⟩
    _ ≤ (q + 1) * (Fintype.card (CubeThresholdIndex q r) + 1) ^ q :=
      affineNonnegPatterns_card_le_polynomial L b Set.univ
    _ = _ := by
      simp only [CubeThresholdIndex, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
      congr 2
      ring

theorem cubeWords_finite_cover_card_le {C : Type*} [Fintype C] [DecidableEq C]
    (A : Matrix (Fin q) (Fin q) ℤ) (J : ℕ) (hJ : 0 < J)
    (θ : Fin q → ℝ) (s : Finset (Fin q → ℝ))
    (cell : (Fin q → ℝ) → C) (reference : C → (Fin q → ℝ))
    (hcell : ∀ x ∈ s, ∀ k : Fin r,
      ‖realMatrixOrbit A x k.val - realMatrixOrbit A (reference (cell x)) k.val‖ <
        1 / (J : ℝ)) :
    (s.image (fun x => cubeItinerary A J hJ θ (torusQuotient x) r 0)).card ≤
      Fintype.card C * ((q + 1) * (2 * r * q + 1) ^ q) := by
  let word := fun x => cubeItinerary A J hJ θ (torusQuotient x) r 0
  have hsplit : s.image word =
      univ.biUnion (fun c : C => (s.filter (fun x => cell x = c)).image word) := by
    ext w
    constructor
    · intro hw
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hw
      exact mem_biUnion.mpr ⟨cell x, mem_univ _, mem_image.mpr ⟨x, mem_filter.mpr ⟨hx, rfl⟩, rfl⟩⟩
    · intro hw
      obtain ⟨c, _hc, hcw⟩ := mem_biUnion.mp hw
      obtain ⟨x, hx, hword⟩ := mem_image.mp hcw
      exact mem_image.mpr ⟨x, (mem_filter.mp hx).1, hword⟩
  change (s.image word).card ≤ _
  rw [hsplit]
  calc
    _ ≤ ∑ c : C, ((s.filter (fun x => cell x = c)).image word).card := card_biUnion_le
    _ ≤ ∑ _c : C, ((q + 1) * (2 * r * q + 1) ^ q) := by
      apply Finset.sum_le_sum
      intro c _hc
      apply cubeWords_finite_cell_card_le A J hJ θ (reference c)
      intro x hx k
      have hx' := mem_filter.mp hx
      simpa only [hx'.2] using hcell x hx'.1 k
    _ = _ := by simp

/-- Every actual word realized by a lift in D. -/
def cubeWordsOn (A : Matrix (Fin q) (Fin q) ℤ) (J : ℕ) (hJ : 0 < J)
    (θ : Fin q → ℝ) (r : ℕ) (D : Set (Fin q → ℝ)) :
    Finset (Fin r → Fin q → Fin J) :=
  univ.filter (fun w => ∃ x ∈ D, cubeItinerary A J hJ θ (torusQuotient x) r 0 = w)

@[simp] theorem mem_cubeWordsOn
    (A : Matrix (Fin q) (Fin q) ℤ) (J : ℕ) (hJ : 0 < J)
    (θ : Fin q → ℝ) (D : Set (Fin q → ℝ)) (w : Fin r → Fin q → Fin J) :
    w ∈ cubeWordsOn A J hJ θ r D ↔
      ∃ x ∈ D, cubeItinerary A J hJ θ (torusQuotient x) r 0 = w := by
  simp [cubeWordsOn]

theorem cubeWordsOn_card_le_cell_cover {C : Type*} [Fintype C] [DecidableEq C]
    (A : Matrix (Fin q) (Fin q) ℤ) (J : ℕ) (hJ : 0 < J)
    (θ : Fin q → ℝ) (D : Set (Fin q → ℝ))
    (cell : (Fin q → ℝ) → C) (reference : C → (Fin q → ℝ))
    (hcell : ∀ x ∈ D, ∀ k : Fin r,
      ‖realMatrixOrbit A x k.val - realMatrixOrbit A (reference (cell x)) k.val‖ <
        1 / (J : ℝ)) :
    (cubeWordsOn A J hJ θ r D).card ≤
      Fintype.card C * ((q + 1) * (2 * r * q + 1) ^ q) := by
  let W := cubeWordsOn A J hJ θ r D
  let lift : W → (Fin q → ℝ) := fun w => Classical.choose (mem_cubeWordsOn A J hJ θ D w.val |>.mp w.property)
  have hspec (w : W) : lift w ∈ D ∧
      cubeItinerary A J hJ θ (torusQuotient (lift w)) r 0 = w.val :=
    Classical.choose_spec (mem_cubeWordsOn A J hJ θ D w.val |>.mp w.property)
  let s := univ.image lift
  have hsinD : ∀ x ∈ s, x ∈ D := by
    intro x hx
    obtain ⟨w, _hw, rfl⟩ := mem_image.mp hx
    exact (hspec w).1
  have hwords : W = s.image (fun x => cubeItinerary A J hJ θ (torusQuotient x) r 0) := by
    ext w
    constructor
    · intro hw
      let w' : W := ⟨w, hw⟩
      exact mem_image.mpr ⟨lift w', mem_image.mpr ⟨w', mem_univ _, rfl⟩, (hspec w').2⟩
    · intro hw
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hw
      exact (mem_cubeWordsOn A J hJ θ D _).mpr ⟨x, hsinD x hx, rfl⟩
  change W.card ≤ _
  rw [hwords]
  exact cubeWords_finite_cover_card_le A J hJ θ s cell reference
    (fun x hx => hcell x (hsinD x hx))

end CellCounting

end LambertDigits.Pisot.Transfer

#print axioms LambertDigits.Pisot.Transfer.cubeItinerary_eq_of_thresholdPattern_eq
#print axioms LambertDigits.Pisot.Transfer.cubeWordsOn_card_le_cell_cover
