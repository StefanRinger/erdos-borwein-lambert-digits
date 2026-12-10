import LambertDigits.Resonance.ColourGeometry

/-! # Bounds on the coloured responses and their concentration -/

noncomputable section
open Finset Real
open scoped Classical

namespace LambertDigits.Resonance.Lattice.Colour.Band

variable {α : Type*} {P : Grid} {μ m v₀ v₁ κ : ℝ}

theorem regular (U : Band α P)
    (hvalid : P.Valid) (hmean : P.M = μ + v₀ + v₁)
    (hspread₀ : ∀ i, |(U.V i 0 : ℝ) - v₀| ≤ P.L₀)
    (hspread₁ : ∀ i, |(U.V i 1 : ℝ) - v₁| ≤ P.L₀)
    (hmargin : 8 * (P.L₀ : ℝ) ≤ P.H)
    (hκ : 0 < κ) (hκ' : κ ≤ 1) (hμ : 0 < μ) (hm : κ * μ ≤ μ - m)
    (hbig : 12 * sqrt μ ≤ κ * μ) (hH : (P.H : ℝ) ≤ κ / 100 * sqrt μ) :
    U.Regular μ m v₀ v₁ := by
  have hsmall : (P.H : ℝ) ≤ sqrt μ :=
    hH.trans (mul_le_of_le_one_left (sqrt_nonneg _) (by linarith))
  refine ⟨hvalid,hmean,hspread₀,hspread₁,hmargin,(mul_pos hκ hμ).trans_le hm,
    by linarith,?_⟩
  have hsq : (P.H : ℝ) * sqrt μ ≤ κ / 100 * μ := by
    have hh := mul_le_mul_of_nonneg_right hH (sqrt_nonneg μ)
    rwa [mul_assoc, Real.mul_self_sqrt hμ.le] at hh
  linarith only [mul_le_mul_of_nonneg_left hsmall (Nat.cast_nonneg P.H), hsq, hm,
    mul_pos hκ hμ]

variable {U : Band α P} {a : Card}

theorem typical (ha : U.Central μ m a) : |(tag a : ℝ) - m| ≤ 2 * sqrt μ := by
  by_contra hn
  have h := ha.2
  rw [size, ite_eq_right hn] at h
  exact lt_irrefl _ h

theorem size_eq (ha : U.Central μ m a) : U.size μ m a = trueSize a :=
  ite_eq_left (typical ha)

theorem exact_band (ha : U.Central μ m a) :
    U.b - 2 * P.H ≤ trueSize a ∧ trueSize a < U.b + P.H := by
  simpa only [← size_eq ha] using (show U.b - 2 * P.H ≤ U.size μ m a ∧
    U.size μ m a < U.b + P.H from ha)

theorem excess_bound (h : U.Regular μ m v₀ v₁) (a : Card) (i : α) :
    0 ≤ U.excess v₁ a i ∧ U.excess v₁ a i ≤ envelope P 2 1 := by
  unfold excess origin envelope
  obtain ⟨hl,hu⟩ := U.inside i
  obtain ⟨h₁,h₂⟩ := abs_le.mp (h.spread₁ i)
  constructor <;> linarith [h.margin, Nat.cast_nonneg (α := ℝ) P.L₀]

private theorem card_le_diameter (S : Finset ℕ) {D : ℝ} (hD : 0 ≤ D)
    (hd : ∀ i ∈ S, ∀ j ∈ S, (i : ℝ) - j ≤ D) : (S.card : ℝ) ≤ 1 + D := by
  rcases S.eq_empty_or_nonempty with h | h
  · rw [h, card_empty, Nat.cast_zero]
    positivity
  let l := S.min' h
  let u := S.max' h
  have hc : S.card ≤ u + 1 - l := by
    rw [← Nat.card_Icc]
    exact card_le_card fun _ hi => mem_Icc.mpr ⟨min'_le _ _ hi,le_max' _ _ hi⟩
  have hl : l ≤ u := min'_le _ _ (max'_mem _ h)
  have hr : (S.card : ℝ) + l ≤ u + 1 := by exact_mod_cast (show S.card + l ≤ u + 1 by omega)
  linarith [hd u (max'_mem _ h) l (min'_mem _ h)]

theorem places [Fintype α] [DecidableEq α]
    (h : U.Regular μ m v₀ v₁) (hspace : (P.L₀ : ℝ) ≤ P.H * (2 : ℝ) ^ (-P.k))
    (a : Card) {scale width : ℝ} (hsc : 0 < scale)
    (hwidth : width ≤ scale * P.span 2 (envelope P 2 1)) (x : ℝ) :
    ((univ.filter fun i => scale * U.excess v₁ a i ∈ Set.Icc x (x + width)).card : ℝ) ≤
      P.places 2 2 1 := by
  let S := univ.filter fun i => scale * U.excess v₁ a i ∈ Set.Icc x (x + width)
  have hp : 0 < (2 : ℝ) ^ (-P.k) := by positivity
  have hL : 2 * (P.L₀ : ℝ) ≤ P.span 2 (envelope P 2 1) := by
    unfold Grid.span envelope
    linarith [Nat.cast_nonneg (α := ℝ) P.L₀]
  have hspan : 0 ≤ P.span 2 (envelope P 2 1) := by
    linarith [Nat.cast_nonneg (α := ℝ) P.L₀]
  rw [← card_image_of_injective S U.injective, Grid.places]
  apply card_le_diameter _ (by positivity)
  intro i hi j hj
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hj
  have hd : U.excess v₁ a u - U.excess v₁ a v ≤ P.span 2 (envelope P 2 1) := by
    apply le_of_mul_le_mul_left _ hsc
    linarith only [(mem_filter.mp hu).2.2, (mem_filter.mp hv).2.1, hwidth]
  have hr : 1 ≤ (P.r : ℝ) := by exact_mod_cast (show 1 ≤ P.r from h.valid.hr)
  rcases le_total (U.j u : ℝ) (U.j v : ℝ) with hh | hh
  · exact (sub_nonpos.mpr hh).trans (by positivity)
  · have hmul := le_mul_of_one_le_left (sub_nonneg.mpr hh) hr
    unfold excess at hd
    linarith only [hd, hL, hmul, (abs_le.mp (h.spread₁ u)).2, (abs_le.mp (h.spread₁ v)).1]

end LambertDigits.Resonance.Lattice.Colour.Band
