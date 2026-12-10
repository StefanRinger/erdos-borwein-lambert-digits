import LambertDigits.NumberFields.Binary.Law.ResonanceLowerBounds

/-! # The original pair conditions of Corollary (final text )

Positive parts are taken separately for U modulo B^R, before the
dilation mean. No finer local marks are introduced.
-/

noncomputable section
open Finset Filter LambertDigits.Arithmetic.Model
open scoped BigOperators Topology Classical
namespace LambertDigits.NumberFields.Binary.Law.PartiallyActiveData
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray
variable {c t : ℕ} (d : PartiallyActiveData c t)

/-- Paper: cor:res-natural-conditional (Corollary 3.10).
-/
def unitClasses (_d : PartiallyActiveData c t) (r R : ℕ) : Finset ℕ :=
  (range ((c ^ r) ^ R)).filter (fun γ => Nat.Coprime γ c)

/-- Paper: cor:res-natural-conditional (Corollary 3.10).
-/
def totalCollisionConstant (r R : ℕ) : ℝ :=
  ∑ γ ∈ d.unitClasses r R, d.collisionConstant r R γ

/-- Paper: cor:res-natural-conditional (Corollary 3.10).
-/
def totalCollision (r R : ℕ) (Y : ℝ) : ℝ :=
  ∑ γ ∈ d.unitClasses r R, d.collision r R γ Y

/-- Paper: cor:res-natural-conditional (Corollary 3.10).
-/
def totalCumulativePairs (r R : ℕ) (X : ℝ) : ℝ :=
  ∑ γ ∈ d.unitClasses r R, (d.cumulativePairs r R γ X : ℝ)

/-- Paper: cor:res-natural-conditional (Corollary 3.10).
-/
def pointExcess (r R : ℕ) (Y : ℝ) : ℝ :=
  ∑ γ ∈ d.unitClasses r R, max 0 (d.collision r R γ Y - d.collisionConstant r R γ)

/-- Paper: cor:res-natural-conditional (Corollary 3.10).
-/
def paperExcess (r R : ℕ) (Y : ℝ) : ℝ :=
  (∑ a ∈ words Y (1 / 2), d.pointExcess r R ((D Y : ℝ) * Y / a)) / M Y (1 / 2)

/-- Paper: cor:res-natural-conditional (Corollary 3.10).
-/
def CumulativeUpper (r R : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop,
    d.totalCumulativePairs r R X / X ≤ d.totalCollisionConstant r R + ε

/-- Paper: cor:res-natural-conditional (Corollary 3.10).
-/
def ClassCumulativeLimits (r R : ℕ) : Prop :=
  ∀ γ ∈ d.unitClasses r R,
    Tendsto (fun X : ℝ => (d.cumulativePairs r R γ X : ℝ) / X) atTop
      (𝓝 (d.collisionConstant r R γ))

/-- Paper: cor:res-natural-conditional (Corollary 3.10).
-/
def ClassDyadicLimits (r R : ℕ) : Prop :=
  ∀ γ ∈ d.unitClasses r R,
    Tendsto (d.collision r R γ) atTop (𝓝 (d.collisionConstant r R γ))

/-- Paper: cor:res-natural-conditional (Corollary 3.10).
-/
theorem pointExcess_nonneg (r R : ℕ) (Y : ℝ) : 0 ≤ d.pointExcess r R Y :=
  sum_nonneg (fun _ _ => le_max_left _ _)

/-- Paper: cor:res-natural-conditional (Corollary 3.10).
-/
theorem paperExcess_nonneg (r R : ℕ) (Y : ℝ) : 0 ≤ d.paperExcess r R Y :=
  div_nonneg (sum_nonneg (fun _ _ => d.pointExcess_nonneg r R _)) (Nat.cast_nonneg _)

/-- Paper: cor:res-natural-conditional (Corollary 3.10).
-/
theorem totalCollision_le_center_add_excess (r R : ℕ) (Y : ℝ) :
    d.totalCollision r R Y ≤ d.totalCollisionConstant r R + d.pointExcess r R Y := by
  unfold totalCollision totalCollisionConstant pointExcess
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro γ hγ
  have hh := le_max_right 0 (d.collision r R γ Y - d.collisionConstant r R γ)
  linarith

/-- Paper: cor:res-natural-conditional (Corollary 3.10).
-/
theorem near_words_subset (Y : ℝ) {η : ℝ} (hη : η ≤ 1 / 2) :
    words Y η ⊆ words Y (1 / 2) := by
  intro a ha
  obtain ⟨hmem, hnear⟩ := mem_filter.mp ha
  refine mem_filter.mpr ⟨hmem, ?_⟩
  have hD := Nat.cast_nonneg (α := ℝ) (D Y)
  nlinarith

/-- Paper: cor:res-natural-conditional (Corollary 3.10).
-/
theorem exists_good_near_dilation (r R : ℕ) (Y : ℝ) {η ε : ℝ}
    (hη : 0 < η) (hηhalf : η ≤ 1 / 2) (hε : 0 < ε)
    (hex : d.paperExcess r R Y < η * ε) :
    ∃ a ∈ words Y η,
      d.totalCollision r R ((D Y : ℝ) * Y / a) ≤ d.totalCollisionConstant r R + ε := by
  by_contra hn
  push_neg at hn
  have hlower : (M Y η : ℝ) * ε ≤
      ∑ a ∈ words Y η, d.pointExcess r R ((D Y : ℝ) * Y / a) := by
    calc
      _ = ∑ _a ∈ words Y η, ε := by simp only [sum_const, nsmul_eq_mul, M]
      _ ≤ _ := sum_le_sum fun a ha => by
        have hpoint := d.totalCollision_le_center_add_excess r R ((D Y : ℝ) * Y / a)
        have hbad := hn a ha
        linarith
  have hsub : (∑ a ∈ words Y η, d.pointExcess r R ((D Y : ℝ) * Y / a)) ≤
      ∑ a ∈ words Y (1 / 2), d.pointExcess r R ((D Y : ℝ) * Y / a) :=
    sum_le_sum_of_subset_of_nonneg (near_words_subset Y hηhalf)
      (fun a ha hnot => d.pointExcess_nonneg r R _)
  have hM : (0 : ℝ) < M Y (1 / 2) := by
    exact_mod_cast M_pos Y (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hu := (div_lt_iff₀ hM).mp hex
  have hnear : η * (D Y : ℝ) ≤ M Y η :=
    (card_dilations_bounds (D Y) hη.le (by linarith)).1
  have hfull : M Y (1 / 2) ≤ D Y := by
    have hs : words Y (1 / 2) ⊆ Icc 1 (D Y) := filter_subset _ _
    have hh := card_le_card hs
    simpa only [M, Nat.card_Icc, Nat.add_sub_cancel] using hh
  have hfullR : (M Y (1 / 2) : ℝ) ≤ D Y := by exact_mod_cast hfull
  have hm1 := mul_le_mul_of_nonneg_right hnear hε.le
  have hm2 := mul_le_mul_of_nonneg_left hfullR (mul_nonneg hη.le hε.le)
  change (∑ a ∈ words Y (1 / 2), d.pointExcess r R ((D Y : ℝ) * Y / a)) <
    η * ε * M Y (1 / 2) at hu
  nlinarith

#print axioms exists_good_near_dilation
end LambertDigits.NumberFields.Binary.Law.PartiallyActiveData
