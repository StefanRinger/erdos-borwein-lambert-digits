import LambertDigits.Pisot.Geometry.Cube
import LambertDigits.Pisot.Geometry.LatticeCarries
import LambertDigits.Foundations.Entropy.Tower

/-! # Actual target intervals of shifted torus cubes

Paper: Lemma F.26 (`lem:targets`). The original lattice encoding from
LambertDigits.Pisot.Geometry is retained. The carry recursion and the general interval
uniqueness result of the existing frame are reused.
-/

noncomputable section
open Finset LambertDigits.Pisot.Geometry
open scoped Classical Matrix

namespace LambertDigits.Pisot.Transfer

/-- A deterministic interface to the frame's already proved interval
uniqueness, with no new tower induction. -/
theorem pivot_in_separated_interval {Ω ι : Type*}
    (P : Ω → Prop) (pivot rest : Ω → ℝ) (a b : ι → ℝ)
    (base width gap H τ : ℝ) (hgap : 0 < gap)
    (hlen : ∀ i, b i - a i ≤ width)
    (hsep : ∀ i j, i ≠ j → b i + gap ≤ a j ∨ b j + gap ≤ a i)
    (hH : H ≤ gap / 2) (hτ : τ ≤ gap / 4)
    (hpivot : ∀ ω, P ω → 0 ≤ pivot ω ∧ pivot ω ≤ H)
    (hrest : ∀ ω, P ω → 0 ≤ rest ω ∧ rest ω ≤ τ)
    (htarget : ∀ ω, P ω → base + pivot ω + rest ω ∈ ⋃ i, Set.Icc (a i) (b i)) :
    ∃ u : ℝ, ∀ ω, P ω → u ≤ pivot ω ∧ pivot ω ≤ u + (width + τ) := by
  by_cases hex : ∃ ω, P ω
  · obtain ⟨ω₀, hω₀⟩ := hex
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (htarget ω₀ hω₀)
    refine ⟨a i - base - τ, ?_⟩
    intro ω hω
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (htarget ω hω)
    have heq : i = j := LambertDigits.Foundations.Entropy.tower_interval_unique a b (lo := 0) (hi := H) (K := base) hgap hτ
      (show H ≤ (0 : ℝ) + gap / 2 by simpa using hH) hsep
      (by linarith [(hpivot ω₀ hω₀).1, (hrest ω₀ hω₀).1, hi.2])
      (by linarith [(hpivot ω₀ hω₀).2, (hrest ω₀ hω₀).2, hi.1])
      (by linarith [(hpivot ω hω).1, (hrest ω hω).1, hj.2])
      (by linarith [(hpivot ω hω).2, (hrest ω hω).2, hj.1])
    subst j
    constructor <;> linarith [(hrest ω hω).1, (hrest ω hω).2, hj.1, hj.2, hlen i]
  · exact ⟨0, fun ω hω => (hex ⟨ω, hω⟩).elim⟩

/-- Division by a fixed external factor, possibly negative. Width and
separation change exactly by `1 / |c|`; a negative factor actually reverses
the order of the interval endpoints. -/
theorem separated_intervals_divide {ι : Type*} (a b : ι → ℝ)
    (width gap c : ℝ) (hc : c ≠ 0)
    (hab : ∀ i, a i ≤ b i) (hlen : ∀ i, b i - a i ≤ width)
    (hsep : ∀ i j, i ≠ j → b i + gap ≤ a j ∨ b j + gap ≤ a i) :
    ∃ a' b' : ι → ℝ,
      (∀ x : ℝ, c * x ∈ ⋃ i, Set.Icc (a i) (b i) ↔
        x ∈ ⋃ i, Set.Icc (a' i) (b' i)) ∧
      (∀ i, a' i ≤ b' i ∧ b' i - a' i ≤ width / |c|) ∧
      (∀ i j, i ≠ j → b' i + gap / |c| ≤ a' j ∨ b' j + gap / |c| ≤ a' i) := by
  rcases lt_or_gt_of_ne hc with hc | hc
  · have hd : 0 < -c := neg_pos.mpr hc
    refine ⟨(fun i => -b i / (-c)), (fun i => -a i / (-c)), ?_, ?_, ?_⟩
    · intro x
      constructor
      · intro hx
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
        apply Set.mem_iUnion.mpr
        refine ⟨i, ?_, ?_⟩
        · apply (div_le_iff₀ hd).mpr
          nlinarith [hi.2]
        · apply (le_div_iff₀ hd).mpr
          nlinarith [hi.1]
      · intro hx
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
        have hlo := (div_le_iff₀ hd).mp hi.1
        have hhi := (le_div_iff₀ hd).mp hi.2
        exact Set.mem_iUnion.mpr ⟨i, by nlinarith, by nlinarith⟩
    · intro i
      rw [abs_of_neg hc]
      constructor
      · exact div_le_div_of_nonneg_right (neg_le_neg (hab i)) hd.le
      · have hid : -a i / (-c) - -b i / (-c) = (b i - a i) / (-c) := by ring
        rw [hid]
        exact div_le_div_of_nonneg_right (hlen i) hd.le
    · intro i j hij
      rw [abs_of_neg hc]
      rcases hsep i j hij with h | h
      · right
        rw [← add_div]
        exact div_le_div_of_nonneg_right (by linarith) hd.le
      · left
        rw [← add_div]
        exact div_le_div_of_nonneg_right (by linarith) hd.le
  · refine ⟨(fun i => a i / c), (fun i => b i / c), ?_, ?_, ?_⟩
    · intro x
      constructor
      · intro hx
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
        apply Set.mem_iUnion.mpr
        refine ⟨i, ?_, ?_⟩
        · apply (div_le_iff₀ hc).mpr
          nlinarith [hi.1]
        · apply (le_div_iff₀ hc).mpr
          nlinarith [hi.2]
      · intro hx
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
        have hlo := (div_le_iff₀ hc).mp hi.1
        have hhi := (le_div_iff₀ hc).mp hi.2
        exact Set.mem_iUnion.mpr ⟨i, by nlinarith, by nlinarith⟩
    · intro i
      rw [abs_of_pos hc]
      constructor
      · exact div_le_div_of_nonneg_right (hab i) hc.le
      · rw [← sub_div]
        exact div_le_div_of_nonneg_right (hlen i) hc.le
    · intro i j hij
      rw [abs_of_pos hc]
      rcases hsep i j hij with h | h
      · left
        rw [← add_div]
        exact div_le_div_of_nonneg_right h hc.le
      · right
        rw [← add_div]
        exact div_le_div_of_nonneg_right h hc.le

section RealOrbit

variable {q : ℕ}

/-- The same integer matrix acts real-linearly before taking the torus quotient. -/
def realMatrixMap (A : Matrix (Fin q) (Fin q) ℤ) :
    (Fin q → ℝ) →ₗ[ℝ] (Fin q → ℝ) :=
  Matrix.toLin' (A.map (Int.castRingHom ℝ))

def realMatrixOrbit (A : Matrix (Fin q) (Fin q) ℤ)
    (x : Fin q → ℝ) (k : ℕ) : Fin q → ℝ := (realMatrixMap A ^ k) x

theorem realMatrixOrbit_zero (A : Matrix (Fin q) (Fin q) ℤ) (x : Fin q → ℝ) :
    realMatrixOrbit A x 0 = x := by simp [realMatrixOrbit]

theorem realMatrixOrbit_succ (A : Matrix (Fin q) (Fin q) ℤ)
    (x : Fin q → ℝ) (k : ℕ) :
    realMatrixOrbit A x (k + 1) = realMatrixMap A (realMatrixOrbit A x k) := by
  simp only [realMatrixOrbit, pow_succ', Module.End.mul_apply]

theorem torus_iterate_eq_realMatrixOrbit (A : Matrix (Fin q) (Fin q) ℤ)
    (x : Fin q → ℝ) (k : ℕ) :
    (integerTorusEndomorphism A)^[k] (torusQuotient x) =
      torusQuotient (realMatrixOrbit A x k) := by
  induction k with
  | zero => simp [realMatrixOrbit]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, realMatrixOrbit_succ,
      integerTorusEndomorphism_torusQuotient]
    rfl

theorem realMatrixOrbit_eigen (A : Matrix (Fin q) (Fin q) ℤ)
    (β : ℝ) (e : Fin q → ℝ) (he : realMatrixMap A e = β • e) (k : ℕ) :
    realMatrixOrbit A e k = β ^ k • e := by
  induction k with
  | zero => simp [realMatrixOrbit]
  | succ k ih =>
    rw [realMatrixOrbit_succ, ih, map_smul, he, smul_smul, pow_succ]

theorem realMatrixOrbit_line_sub (A : Matrix (Fin q) (Fin q) ℤ)
    (β : ℝ) (e offset : Fin q → ℝ) (he : realMatrixMap A e = β • e)
    (T T' : ℝ) (k : ℕ) :
    realMatrixOrbit A (offset + T • e) k - realMatrixOrbit A (offset + T' • e) k =
      ((T - T') * β ^ k) • e := by
  change (realMatrixMap A ^ k) (offset + T • e) -
    (realMatrixMap A ^ k) (offset + T' • e) = _
  rw [← map_sub]
  have hsub : (offset + T • e) - (offset + T' • e) = (T - T') • e := by
    ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hsub, map_smul, ← realMatrixOrbit, realMatrixOrbit_eigen A β e he, smul_smul]

/-- The original integer lattice lift of a real point. -/
def cubeLiftIndex (θ x : Fin q → ℝ) : Fin q → ℤ := fun i => ⌊x i - θ i⌋

def cubeLiftError (θ x y : Fin q → ℝ) : Fin q → ℝ :=
  x - y - fun i => ((cubeLiftIndex θ x - cubeLiftIndex θ y) i : ℝ)

theorem cubeLiftError_apply (θ x y : Fin q → ℝ) (i : Fin q) :
    cubeLiftError θ x y i = Int.fract (x i - θ i) - Int.fract (y i - θ i) := by
  simp only [cubeLiftError, cubeLiftIndex, Pi.sub_apply, Int.cast_sub, Int.fract]
  ring

theorem cubeLabel_fract_mem (J : ℕ) (hJ : 0 < J)
    (θ x : Fin q → ℝ) (a : Fin q → Fin J)
    (hx : cubeLabel J hJ θ (torusQuotient x) = a) (i : Fin q) :
    Int.fract (x i - θ i) ∈
      Set.Ico (((a i).val : ℝ) / J) ((((a i).val : ℝ) + 1) / J) := by
  have hi := (cubeCoordinate_eq_iff J hJ (θ i) ((torusQuotient x) i) (a i)).mp
    (congrFun hx i)
  simpa only [torusQuotient, ← AddCircle.coe_sub, LambertDigits.Digits.Laws.circleRep_coe] using hi

theorem cubeLiftError_norm_lt (J : ℕ) (hJ : 0 < J)
    (θ x y : Fin q → ℝ)
    (hlabel : cubeLabel J hJ θ (torusQuotient x) =
      cubeLabel J hJ θ (torusQuotient y)) :
    ‖cubeLiftError θ x y‖ < 1 / (J : ℝ) := by
  have hJr : (0 : ℝ) < J := by exact_mod_cast hJ
  apply (pi_norm_lt_iff (one_div_pos.mpr hJr)).mpr
  intro i
  let a := cubeLabel J hJ θ (torusQuotient y)
  have hx := cubeLabel_fract_mem J hJ θ x a hlabel i
  have hy := cubeLabel_fract_mem J hJ θ y a rfl i
  rw [cubeLiftError_apply, Real.norm_eq_abs]
  have hlen : ((((a i).val : ℝ) + 1) / J) - (((a i).val : ℝ) / J) = 1 / (J : ℝ) := by ring
  exact abs_lt.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩

theorem realMatrixMap_integerVector (A : Matrix (Fin q) (Fin q) ℤ)
    (z : Fin q → ℤ) :
    realMatrixMap A (fun i => (z i : ℝ)) = fun i => ((A *ᵥ z) i : ℝ) := by
  ext i
  simp [realMatrixMap, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]

/-- The actual differences of integer lattice lifts satisfy precisely
the carry recursion already checked. -/
theorem cubeLift_carry_identity (A : Matrix (Fin q) (Fin q) ℤ)
    (θ x y : Fin q → ℝ) (k : ℕ) :
    let n := fun k => cubeLiftIndex θ (realMatrixOrbit A x k) -
      cubeLiftIndex θ (realMatrixOrbit A y k)
    let r := fun k => cubeLiftError θ (realMatrixOrbit A x k) (realMatrixOrbit A y k)
    (fun i => ((n (k + 1) - A *ᵥ n k) i : ℝ)) =
      A.map (Int.castRingHom ℝ) *ᵥ r k - r (k + 1) := by
  dsimp only
  let n := fun k => cubeLiftIndex θ (realMatrixOrbit A x k) -
    cubeLiftIndex θ (realMatrixOrbit A y k)
  have hc : (fun i => ((n (k + 1) - A *ᵥ n k) i : ℝ)) =
      (fun i => (n (k + 1) i : ℝ)) - realMatrixMap A (fun i => (n k i : ℝ)) := by
    rw [realMatrixMap_integerVector]
    ext i
    simp only [Pi.sub_apply, Int.cast_sub]
  change (fun i => ((n (k + 1) - A *ᵥ n k) i : ℝ)) = _
  rw [hc]
  change _ = realMatrixMap A
      ((realMatrixOrbit A x k - realMatrixOrbit A y k) - fun i => (n k i : ℝ)) -
        ((realMatrixOrbit A x (k + 1) - realMatrixOrbit A y (k + 1)) -
          fun i => (n (k + 1) i : ℝ))
  rw [map_sub, map_sub, ← realMatrixOrbit_succ, ← realMatrixOrbit_succ]
  abel

theorem cubeItinerary_real_labels {ℓ : ℕ}
    (A : Matrix (Fin q) (Fin q) ℤ) (J : ℕ) (hJ : 0 < J)
    (θ x y : Fin q → ℝ)
    (hword : cubeItinerary A J hJ θ (torusQuotient x) ℓ 0 =
      cubeItinerary A J hJ θ (torusQuotient y) ℓ 0)
    (k : ℕ) (hk : k < ℓ) :
    cubeLabel J hJ θ (torusQuotient (realMatrixOrbit A x k)) =
      cubeLabel J hJ θ (torusQuotient (realMatrixOrbit A y k)) := by
  have hh := congrFun hword (⟨k, hk⟩ : Fin ℓ)
  simpa only [cubeItinerary, Nat.zero_add, torus_iterate_eq_realMatrixOrbit] using hh

/-- Equal itineraries with the same initial lattice lift have a small
real orbit difference throughout the entire block. -/
theorem cubeItinerary_same_lift_norm_lt {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (A : Matrix (Fin q) (Fin q) ℤ) (J : ℕ) (hJ : 0 < J)
    (hgrid : (1 + integerMatrixMaxRowMass A) / (J : ℝ) < 1)
    (θ x y : Fin q → ℝ)
    (hword : cubeItinerary A J hJ θ (torusQuotient x) ℓ 0 =
      cubeItinerary A J hJ θ (torusQuotient y) ℓ 0)
    (hlift : cubeLiftIndex θ x = cubeLiftIndex θ y)
    (k : ℕ) (hk : k < ℓ) :
    ‖realMatrixOrbit A x k - realMatrixOrbit A y k‖ < 1 / (J : ℝ) := by
  let n := fun k => cubeLiftIndex θ (realMatrixOrbit A x k) -
    cubeLiftIndex θ (realMatrixOrbit A y k)
  let r := fun k => cubeLiftError θ (realMatrixOrbit A x k) (realMatrixOrbit A y k)
  have hn0 : n 0 = 0 := by simp [n, realMatrixOrbit_zero, hlift]
  have hr : ∀ k : ℕ, k ≤ ℓ - 1 → ‖r k‖ < 1 / (J : ℝ) := by
    intro k hk
    exact cubeLiftError_norm_lt J hJ θ _ _
      (cubeItinerary_real_labels A J hJ θ x y hword k (by omega))
  have hn : ∀ k : ℕ, k ≤ ℓ - 1 → n k = 0 :=
    integerCarryRecursion_eq_zero A n r (ℓ - 1) J hn0 hgrid hr
      (fun k _ => cubeLift_carry_identity A θ x y k)
  have hnk := hn k (by omega)
  have hrk := hr k (by omega)
  change ‖(realMatrixOrbit A x k - realMatrixOrbit A y k) -
    (fun i => (n k i : ℝ))‖ < 1 / (J : ℝ) at hrk
  have hcast : (fun i => (n k i : ℝ)) = 0 := by
    ext i
    simp only [hnk, Pi.zero_apply, Int.cast_zero]
  simpa only [hcast, sub_zero] using hrk

/-- Two distinct initial lattice lifts of the same cube are separated
by at least `1 - 1/J` in the real covering space. -/
theorem cubeLift_distinct_norm_gap (J : ℕ) (hJ : 0 < J)
    (θ x y : Fin q → ℝ)
    (hlabel : cubeLabel J hJ θ (torusQuotient x) =
      cubeLabel J hJ θ (torusQuotient y))
    (hlift : cubeLiftIndex θ x ≠ cubeLiftIndex θ y) :
    1 - 1 / (J : ℝ) < ‖x - y‖ := by
  let z := cubeLiftIndex θ x - cubeLiftIndex θ y
  have hz : z ≠ 0 := sub_ne_zero.mpr hlift
  have hr := cubeLiftError_norm_lt J hJ θ x y hlabel
  by_contra h
  have hd : ‖x - y‖ ≤ 1 - 1 / (J : ℝ) := le_of_not_gt h
  have heq : (fun i => (z i : ℝ)) = x - y - cubeLiftError θ x y := by
    change (fun i => (z i : ℝ)) = (x - y) - ((x - y) - fun i => (z i : ℝ))
    abel
  apply hz
  apply integerVector_eq_zero_of_norm_lt_one
  rw [heq]
  exact (norm_sub_le _ _).trans_lt (by linarith)

theorem affineLine_sub_norm (offset e : Fin q → ℝ) (T T' : ℝ) :
    ‖(offset + T • e) - (offset + T' • e)‖ = |T - T'| * ‖e‖ := by
  have heq : (offset + T • e) - (offset + T' • e) = (T - T') • e := by
    ext i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [heq, norm_smul, Real.norm_eq_abs]

/-- Contraction of the actual target set within one lattice lift. -/
theorem cubeItinerary_line_same_lift_diameter {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (A : Matrix (Fin q) (Fin q) ℤ) (β : ℝ) (hβ : 1 < β)
    (e : Fin q → ℝ) (he0 : e ≠ 0) (he : realMatrixMap A e = β • e)
    (J : ℕ) (hJ : 0 < J)
    (hgrid : (1 + integerMatrixMaxRowMass A) / (J : ℝ) < 1)
    (θ offset : Fin q → ℝ) (T T' : ℝ)
    (hword : cubeItinerary A J hJ θ (torusQuotient (offset + T • e)) ℓ 0 =
      cubeItinerary A J hJ θ (torusQuotient (offset + T' • e)) ℓ 0)
    (hlift : cubeLiftIndex θ (offset + T • e) = cubeLiftIndex θ (offset + T' • e)) :
    |T - T'| < (1 / (J : ℝ)) / (β ^ (ℓ - 1) * ‖e‖) := by
  have hβ0 : 0 < β := lt_trans zero_lt_one hβ
  have hen : 0 < ‖e‖ := norm_pos_iff.mpr he0
  have hh := cubeItinerary_same_lift_norm_lt hℓ A J hJ hgrid θ
    (offset + T • e) (offset + T' • e) hword hlift (ℓ - 1) (by omega)
  rw [realMatrixOrbit_line_sub A β e offset he, norm_smul, Real.norm_eq_abs,
    abs_mul, abs_of_nonneg (pow_nonneg hβ0.le _)] at hh
  apply (lt_div_iff₀ (mul_pos (pow_pos hβ0 _) hen)).mpr
  simpa only [mul_assoc] using hh

theorem cubeItinerary_line_distinct_lift_gap {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (A : Matrix (Fin q) (Fin q) ℤ) (e : Fin q → ℝ) (he0 : e ≠ 0)
    (J : ℕ) (hJ : 0 < J) (θ offset : Fin q → ℝ) (T T' : ℝ)
    (hword : cubeItinerary A J hJ θ (torusQuotient (offset + T • e)) ℓ 0 =
      cubeItinerary A J hJ θ (torusQuotient (offset + T' • e)) ℓ 0)
    (hlift : cubeLiftIndex θ (offset + T • e) ≠ cubeLiftIndex θ (offset + T' • e)) :
    (1 - 1 / (J : ℝ)) / ‖e‖ < |T - T'| := by
  have hlabel := cubeItinerary_real_labels A J hJ θ
    (offset + T • e) (offset + T' • e) hword 0 (by omega)
  simp only [realMatrixOrbit_zero] at hlabel
  have hh := cubeLift_distinct_norm_gap J hJ θ _ _ hlabel hlift
  rw [affineLine_sub_norm] at hh
  exact (div_lt_iff₀ (norm_pos_iff.mpr he0)).mpr hh

/-- The actual torus target of a half-open itinerary word. -/
def torusItineraryLineTarget {ℓ : ℕ}
    (A : Matrix (Fin q) (Fin q) ℤ) (J : ℕ) (hJ : 0 < J)
    (θ offset e : Fin q → ℝ) (w : Fin ℓ → (Fin q → Fin J)) : Set ℝ :=
  {T | cubeItinerary A J hJ θ (torusQuotient (offset + T • e)) ℓ 0 = w}

/-- Lemma in its full existential form. The index set is a subset
of the countable integer lattice. The statements also hold for boundary
words and empty target sets.
-/
theorem lemma_9_1_targets
    (A : Matrix (Fin q) (Fin q) ℤ) (β : ℝ) (hβ : 1 < β)
    (e : Fin q → ℝ) (he0 : e ≠ 0) (he : realMatrixMap A e = β • e)
    (J : ℕ) (hJ : 0 < J)
    (hgrid : (1 + integerMatrixMaxRowMass A) / (J : ℝ) < 1 / 4) :
    ∃ C_T gap : ℝ, 0 < C_T ∧ 0 < gap ∧
      ∀ ℓ : ℕ, 1 ≤ ℓ → ∀ θ offset : Fin q → ℝ,
      ∀ w : Fin ℓ → (Fin q → Fin J),
      ∃ I : Set (Fin q → ℤ), I.Countable ∧
      ∃ a b : I → ℝ,
        torusItineraryLineTarget A J hJ θ offset e w ⊆ ⋃ i, Set.Icc (a i) (b i) ∧
        (∀ i, a i ≤ b i ∧ b i - a i ≤ C_T / β ^ ℓ) ∧
        (∀ i j, i ≠ j → b i + gap ≤ a j ∨ b j + gap ≤ a i) := by
  have hβ0 : 0 < β := lt_trans zero_lt_one hβ
  have hJr : (0 : ℝ) < J := by exact_mod_cast hJ
  have hen : 0 < ‖e‖ := norm_pos_iff.mpr he0
  have honeJ : (1 : ℝ) / J < 1 / 4 := by
    calc
      _ ≤ (1 + integerMatrixMaxRowMass A) / (J : ℝ) := by
        apply div_le_div_of_nonneg_right _ hJr.le
        have hn : 0 ≤ integerMatrixMaxRowMass A := norm_nonneg _
        linarith
      _ < _ := hgrid
  let C_T := 2 * β / ((J : ℝ) * ‖e‖)
  let gap := (1 - 3 / (J : ℝ)) / ‖e‖
  have hgap : 0 < gap := by
    apply div_pos _ hen
    have hid : (3 : ℝ) / J = 3 * (1 / (J : ℝ)) := by ring
    rw [hid]
    linarith
  refine ⟨C_T, gap, by dsimp [C_T]; positivity, hgap, ?_⟩
  intro ℓ hℓ θ offset w
  let target := torusItineraryLineTarget A J hJ θ offset e w
  let I : Set (Fin q → ℤ) :=
    {z | ∃ T : ℝ, T ∈ target ∧ cubeLiftIndex θ (offset + T • e) = z}
  let center : I → ℝ := fun i => Classical.choose i.property
  have hcenter (i : I) : center i ∈ target ∧
      cubeLiftIndex θ (offset + center i • e) = i.val := Classical.choose_spec i.property
  let radius := (1 / (J : ℝ)) / (β ^ (ℓ - 1) * ‖e‖)
  let radius0 := (1 / (J : ℝ)) / ‖e‖
  have hrpos : 0 < radius := div_pos (one_div_pos.mpr hJr)
    (mul_pos (pow_pos hβ0 _) hen)
  have hrbound : radius ≤ radius0 := by
    apply div_le_div_of_nonneg_left (by positivity) hen
    have hp : 1 ≤ β ^ (ℓ - 1) := one_le_pow₀ hβ.le
    nlinarith
  have hpower : β ^ ℓ = β ^ (ℓ - 1) * β := by
    calc
      β ^ ℓ = β ^ ((ℓ - 1) + 1) := by congr 1; omega
      _ = _ := pow_succ β _
  have hrlen : 2 * radius = C_T / β ^ ℓ := by
    dsimp [radius, C_T]
    rw [hpower]
    field_simp [hJr.ne', hen.ne', hβ0.ne', pow_ne_zero _ hβ0.ne']
  refine ⟨I, Set.to_countable _, (fun i => center i - radius),
    (fun i => center i + radius), ?_, ?_, ?_⟩
  · intro T hT
    let i : I := ⟨cubeLiftIndex θ (offset + T • e), ⟨T, hT, rfl⟩⟩
    have hword : cubeItinerary A J hJ θ (torusQuotient (offset + T • e)) ℓ 0 =
        cubeItinerary A J hJ θ (torusQuotient (offset + center i • e)) ℓ 0 :=
      hT.trans (hcenter i).1.symm
    have hsmall := cubeItinerary_line_same_lift_diameter hℓ A β hβ e he0 he J hJ
      (by linarith : (1 + integerMatrixMaxRowMass A) / (J : ℝ) < 1)
      θ offset T (center i) hword (hcenter i).2.symm
    apply Set.mem_iUnion.mpr
    refine ⟨i, ?_⟩
    change center i - radius ≤ T ∧ T ≤ center i + radius
    change |T - center i| < radius at hsmall
    exact ⟨by linarith [(abs_lt.mp hsmall).1], by linarith [(abs_lt.mp hsmall).2]⟩
  · intro i
    constructor
    · linarith
    · linarith [hrlen]
  · intro i j hij
    have hlift : cubeLiftIndex θ (offset + center i • e) ≠
        cubeLiftIndex θ (offset + center j • e) := by
      intro hh
      apply hij
      apply Subtype.ext
      exact (hcenter i).2.symm.trans (hh.trans (hcenter j).2)
    have hword : cubeItinerary A J hJ θ (torusQuotient (offset + center i • e)) ℓ 0 =
        cubeItinerary A J hJ θ (torusQuotient (offset + center j • e)) ℓ 0 :=
      (hcenter i).1.trans (hcenter j).1.symm
    have hd := cubeItinerary_line_distinct_lift_gap hℓ A e he0 J hJ θ offset
      (center i) (center j) hword hlift
    have hidentity : (1 - 1 / (J : ℝ)) / ‖e‖ = gap + 2 * radius0 := by
      dsimp [gap, radius0]
      ring
    rw [hidentity] at hd
    rcases le_total (center i) (center j) with hc | hc
    · left
      rw [abs_of_nonpos (sub_nonpos.mpr hc)] at hd
      linarith
    · right
      rw [abs_of_nonneg (sub_nonneg.mpr hc)] at hd
      linarith

end RealOrbit

end LambertDigits.Pisot.Transfer

#print axioms LambertDigits.Pisot.Transfer.pivot_in_separated_interval
#print axioms LambertDigits.Pisot.Transfer.separated_intervals_divide
#print axioms LambertDigits.Pisot.Transfer.cubeLiftError_norm_lt
#print axioms LambertDigits.Pisot.Transfer.lemma_9_1_targets
