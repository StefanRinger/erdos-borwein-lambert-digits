import LambertDigits.Profiles.Adaptive.PositiveIntervalTower
import LambertDigits.Profiles.Adaptive.PositiveCentralCap

/-! # Genuine finite image laws for the profile tower

Only the always valid integer spacing is used to store an image in the
finite-convolution type. The tower uses the separate interval-mass
cap, not this integer spacing.
-/
noncomputable section
open Finset Real LambertDigits.Digits.Foundation.Pivot
open scoped Classical BigOperators
namespace LambertDigits.Profiles.Adaptive.PositiveTower
open LambertDigits.Digits.Foundation.EntropyTransfer

/-- Paper: lem:tower (Lemma F.13), the standard finite counting
bound for an actually separated set, used only for the storage adapter. -/
theorem separatedValueIntervalCardinality (S : Finset ℝ) {d : ℝ} (hd : 0 < d)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x < y → x + d ≤ y)
    (a b : ℝ) (hab : a ≤ b) :
    ((S.filter (fun x => a ≤ x ∧ x ≤ b)).card : ℝ) ≤ (b - a) / d + 1 := by
  let T := S.filter (fun x => a ≤ x ∧ x ≤ b)
  by_cases hT : T.Nonempty
  · let lo := T.min' hT
    have hlo : lo ∈ T := min'_mem T hT
    have hlo_a : a ≤ lo := (mem_filter.mp hlo).2.1
    have hlo_b : lo ≤ b := (mem_filter.mp hlo).2.2
    let f : ℝ → ℕ := fun x => ⌊(x - lo) / d⌋₊
    have hmaps : Set.MapsTo f (T : Set ℝ) (range (⌊(b - lo) / d⌋₊ + 1) : Set ℕ) := by
      intro x hx
      apply mem_range.mpr
      apply Nat.lt_succ_of_le
      apply Nat.floor_mono
      apply div_le_div_of_nonneg_right _ hd.le
      exact sub_le_sub_right (mem_filter.mp hx).2.2 lo
    have hcollision {x y : ℝ} (hx : x ∈ T) (hy : y ∈ T)
        (hxy : x < y) (heq : f x = f y) : False := by
      have hlo_x : lo ≤ x := min'_le T x hx
      have hsep_xy : x + d ≤ y := hsep x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 hxy
      have hratio : (x - lo) / d + 1 ≤ (y - lo) / d := by
        apply (le_div_iff₀ hd).mpr
        have hcancel : (x - lo) / d * d = x - lo := div_mul_cancel₀ _ hd.ne'
        nlinarith
      have hfloorLo : (f x : ℝ) ≤ (x - lo) / d :=
        Nat.floor_le (div_nonneg (sub_nonneg.mpr hlo_x) hd.le)
      have hfloorHi : (y - lo) / d < (f y : ℝ) + 1 := Nat.lt_floor_add_one _
      rw [heq] at hfloorLo
      linarith
    have hinj : Set.InjOn f (T : Set ℝ) := by
      intro x hx y hy heq
      rcases lt_trichotomy x y with hxy | hxy | hyx
      · exact False.elim (hcollision hx hy hxy heq)
      · exact hxy
      · exact False.elim (hcollision hy hx hyx heq.symm)
    have hcard : T.card ≤ ⌊(b - lo) / d⌋₊ + 1 := by
      simpa only [card_range] using card_le_card_of_injOn f hmaps hinj
    have hcardR : (T.card : ℝ) ≤ (⌊(b - lo) / d⌋₊ : ℝ) + 1 := by
      exact_mod_cast hcard
    have hfloor : (⌊(b - lo) / d⌋₊ : ℝ) ≤ (b - lo) / d :=
      Nat.floor_le (div_nonneg (sub_nonneg.mpr hlo_b) hd.le)
    have hratio : (b - lo) / d ≤ (b - a) / d :=
      div_le_div_of_nonneg_right (by linarith) hd.le
    change (T.card : ℝ) ≤ _
    linarith
  · have he : T = ∅ := not_nonempty_iff_eq_empty.mp hT
    change (T.card : ℝ) ≤ _
    rw [he, card_empty, Nat.cast_zero]
    exact add_nonneg (div_nonneg (sub_nonneg.mpr hab) hd.le) zero_le_one

/-- Paper: prop:positive (Proposition F.32), the actual scaled
integer-valued observable after centering.
-/
def integerImageValue {ι : Type*} (f : ι → ℤ) (center t : ℝ) (i : ι) : ℝ :=
  t*((f i : ℝ)-center)

/-- Paper: prop:positive (Proposition F.32), the genuine finite
pushforward, summing all atoms on every profile plateau. Its stored integer
spacing is not used as the tower concentration radius.
-/
def integerImageSummand {ι : Type*} (S : Sample ι) (f : ι → ℤ)
    (center R t θ : ℝ) (hR : 0 ≤ R) (ht : 0 < t) (hθ : 0 ≤ θ)
    (hbound : ∀ i ∈ S.s, center ≤ (f i : ℝ) ∧ (f i : ℝ) ≤ center+R)
    (hcap : ∀ x : ℝ, S.law (integerImageValue f center t) x ≤ θ) : FiniteSummand where
  support := S.s.image (integerImageValue f center t)
  mass := S.law (integerImageValue f center t)
  mass_nonneg := fun x _ => S.law_nonneg _ x
  mass_sum := S.sum_law _
  lower := 0
  upper := R*t
  lower_le_upper := by positivity
  support_bounds := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have hb := hbound i hi
    dsimp [integerImageValue]
    constructor
    · exact mul_nonneg ht.le (sub_nonneg.mpr hb.1)
    · have h := mul_le_mul_of_nonneg_left (show (f i : ℝ)-center ≤ R by linarith) ht.le
      nlinarith
  cap := θ
  cap_nonneg := hθ
  mass_le_cap := fun x _ => hcap x
  separation := t
  separation_pos := ht
  interval_count := by
    intro a b hab
    apply separatedValueIntervalCardinality _ ht _ a b hab
    intro x hx y hy hxy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    dsimp [integerImageValue] at hxy ⊢
    have hlt : (f i : ℝ)-center < (f j : ℝ)-center := (mul_lt_mul_iff_right₀ ht).mp hxy
    have hijR : (f i : ℝ) < (f j : ℝ) := by linarith
    have hij : f i < f j := by exact_mod_cast hijR
    have hij1 : f i+1 ≤ f j := by omega
    have hijR1 : (f i : ℝ)+1 ≤ (f j : ℝ) := by exact_mod_cast hij1
    have h := mul_le_mul_of_nonneg_left hijR1 ht.le
    nlinarith

/-- Paper: prop:positive (Proposition F.32), the image-law interval
mass is exactly the original central event mass, including all plateaus.
-/
theorem imageIntervalMass {ι : Type*} (S : Sample ι) (F : ι → ℝ) (a q : ℝ) :
    (∑ x ∈ (S.s.image F).filter (fun x => a ≤ x ∧ x ≤ a+q), S.law F x) =
      ∑ i ∈ S.s.filter (fun i => a ≤ F i ∧ F i ≤ a+q), S.w i := by
  have h := S.sum_law_mul F (fun x => if a ≤ x ∧ x ≤ a+q then 1 else 0)
  simpa only [mul_ite,mul_one,mul_zero,← sum_filter] using h

/-- Paper: prop:positive (Proposition F.32), the independently
proved coordinate interval cap feeds the finite interval-mass tower.
-/
theorem integerImageConcentration {ι : Type*} (S : Sample ι) (f : ι → ℤ)
    (center R t θ : ℝ) (hR : 0 ≤ R) (ht : 0 < t) (hθ : 0 ≤ θ)
    (hbound : ∀ i ∈ S.s, center ≤ (f i : ℝ) ∧ (f i : ℝ) ≤ center+R)
    (hcap : ∀ x : ℝ, S.law (integerImageValue f center t) x ≤ θ)
    (q : ℝ) (hinterval : ∀ a : ℝ,
      (∑ i ∈ S.s.filter (fun i => a ≤ integerImageValue f center t i ∧
          integerImageValue f center t i ≤ a+q), S.w i) ≤ θ) :
    IntervalConcentration (integerImageSummand S f center R t θ hR ht hθ hbound hcap) q θ := by
  intro a
  change (∑ x ∈ (S.s.image (integerImageValue f center t)).filter
    (fun x => a ≤ x ∧ x ≤ a+q), S.law (integerImageValue f center t) x) ≤ θ
  rw [imageIntervalMass]
  exact hinterval a

end LambertDigits.Profiles.Adaptive.PositiveTower
#print axioms LambertDigits.Profiles.Adaptive.PositiveTower.integerImageSummand
#print axioms LambertDigits.Profiles.Adaptive.PositiveTower.integerImageConcentration
