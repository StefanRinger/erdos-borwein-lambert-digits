import LambertDigits.Pisot.Transfer.CubeStrip
import Mathlib.Data.Int.Interval

/-! # Exact finite threshold counts for affine observations

The integer thresholds between the actual minimum and maximum determine
every floor value, including values on the thresholds. These counts give
the sharp entropy constant in `lem:itinerary-digits`.
-/

noncomputable section
open Finset
open scoped Classical

namespace LambertDigits.Pisot.Rates

theorem floor_eq_of_integer_thresholds (a b : ℤ) (x y : ℝ)
    (hx : a ≤ ⌊x⌋ ∧ ⌊x⌋ ≤ b) (hy : a ≤ ⌊y⌋ ∧ ⌊y⌋ ≤ b)
    (h : ∀ k ∈ Ioc a b, ((k : ℝ) ≤ x ↔ (k : ℝ) ≤ y)) :
    ⌊x⌋ = ⌊y⌋ := by
  apply le_antisymm
  · by_contra hn
    have hlt : ⌊y⌋ < ⌊x⌋ := lt_of_not_ge hn
    have hk : ⌊x⌋ ∈ Ioc a b := mem_Ioc.mpr ⟨lt_of_le_of_lt hy.1 hlt, hx.2⟩
    have hh := (h ⌊x⌋ hk).mp (Int.floor_le x)
    exact (not_le_of_gt hlt) (Int.le_floor.mpr hh)
  · by_contra hn
    have hlt : ⌊x⌋ < ⌊y⌋ := lt_of_not_ge hn
    have hk : ⌊y⌋ ∈ Ioc a b := mem_Ioc.mpr ⟨lt_of_le_of_lt hx.1 hlt, hy.2⟩
    have hh := (h ⌊y⌋ hk).mpr (Int.floor_le y)
    exact (not_le_of_gt hlt) (Int.le_floor.mpr hh)

theorem integer_threshold_count_le (a b D : ℝ) (hab : a ≤ b) (hD : b-a ≤ D) :
    ((Ioc (⌊a⌋ : ℤ) ⌊b⌋).card : ℝ) ≤ D+1 := by
  rw [Int.card_Ioc]
  have hfloor : ⌊a⌋ ≤ ⌊b⌋ := Int.floor_mono hab
  have hnonneg : (0 : ℤ) ≤ ⌊b⌋-⌊a⌋ := sub_nonneg.mpr hfloor
  rw [← Int.cast_natCast, Int.toNat_of_nonneg hnonneg, Int.cast_sub]
  linarith [Int.floor_le b, Int.lt_floor_add_one a]

/-- A finite family of affine observations has at most the dimension
polynomial in the sum of its actual integer-threshold counts. -/
theorem affine_floor_names_card_le {q : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (s : Finset (Fin q → ℝ))
    (L : ι → (Fin q → ℝ) →ₗ[ℝ] ℝ) (b D : ι → ℝ)
    (hD : ∀ i, 0 ≤ D i)
    (hwidth : ∀ x ∈ s, ∀ y ∈ s, ∀ i, |L i x+b i-(L i y+b i)| ≤ D i) :
    (s.image (fun x i => (⌊L i x+b i⌋ : ℤ))).card ≤
      (q+1) * (⌊(Fintype.card ι : ℝ)+∑ i, D i⌋₊+1)^q := by
  by_cases hs : s.Nonempty
  · let lo (i : ι) := s.inf' hs (fun x => L i x+b i)
    let hi (i : ι) := s.sup' hs (fun x => L i x+b i)
    have hlo (i : ι) (x) (hx : x∈s) : lo i ≤ L i x+b i :=
      Finset.inf'_le _ hx
    have hhi (i : ι) (x) (hx : x∈s) : L i x+b i ≤ hi i :=
      Finset.le_sup' (fun x => L i x+b i) hx
    have hspan (i : ι) : lo i ≤ hi i ∧ hi i-lo i ≤ D i := by
      obtain ⟨x,hx,hxe⟩ := Finset.exists_mem_eq_sup' hs (fun x => L i x+b i)
      obtain ⟨y,hy,hye⟩ := Finset.exists_mem_eq_inf' hs (fun x => L i x+b i)
      change lo i ≤ hi i ∧ hi i-lo i ≤ D i
      constructor
      · exact (hlo i x hx).trans (hhi i x hx)
      · change s.sup' hs _-s.inf' hs _ ≤ D i
        rw [hxe,hye]
        exact (le_abs_self _).trans (hwidth x hx y hy i)
    let T (i : ι) : Finset ℤ := Ioc ⌊lo i⌋ ⌊hi i⌋
    let K := (i : ι) × {k : ℤ // k∈T i}
    let normal (k : K) := L k.1
    let offset (k : K) := b k.1-(k.2.val : ℝ)
    have hcount : Fintype.card K ≤ ⌊(Fintype.card ι : ℝ)+∑ i, D i⌋₊ := by
      apply Nat.le_floor
      calc
        (Fintype.card K : ℝ) = ∑ i, ((T i).card : ℝ) := by
          simp [K, Fintype.card_sigma]
        _ ≤ ∑ i, (D i+1) := by
          apply sum_le_sum
          intro i _
          exact integer_threshold_count_le (lo i) (hi i) (D i)
            (hspan i).1 (hspan i).2
        _ = (Fintype.card ι : ℝ)+∑ i, D i := by
          rw [Finset.sum_add_distrib]
          simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
          ring
    have hfiber : ∀ x∈s, ∀ y∈s,
        LambertDigits.Pisot.Transfer.affineNonnegPattern normal offset x =
          LambertDigits.Pisot.Transfer.affineNonnegPattern normal offset y →
        (fun i => (⌊L i x+b i⌋ : ℤ))=(fun i => (⌊L i y+b i⌋ : ℤ)) := by
      intro x hx y hy hp
      funext i
      apply floor_eq_of_integer_thresholds ⌊lo i⌋ ⌊hi i⌋
      · exact ⟨Int.floor_mono (hlo i x hx),Int.floor_mono (hhi i x hx)⟩
      · exact ⟨Int.floor_mono (hlo i y hy),Int.floor_mono (hhi i y hy)⟩
      · intro k hk
        let e : K := ⟨i,⟨k,hk⟩⟩
        have he : (0≤normal e x+offset e) ↔ (0≤normal e y+offset e) := by
          rw [← LambertDigits.Pisot.Transfer.mem_affineNonnegPattern,
            ← LambertDigits.Pisot.Transfer.mem_affineNonnegPattern,hp]
        change (0≤L i x+(b i-(k:ℝ))) ↔ (0≤L i y+(b i-(k:ℝ))) at he
        constructor <;> intro hh
        · have := he.mp (by linarith); linarith
        · have := he.mpr (by linarith); linarith
    calc
      _ ≤ (s.image (LambertDigits.Pisot.Transfer.affineNonnegPattern normal offset)).card :=
        LambertDigits.Pisot.Transfer.card_image_le_card_image_of_fibers s _ _ hfiber
      _ ≤ (LambertDigits.Pisot.Transfer.affineNonnegPatterns normal offset (s : Set (Fin q→ℝ))).card := by
        apply Finset.card_le_card
        intro t ht
        obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
        exact (LambertDigits.Pisot.Transfer.mem_affineNonnegPatterns normal offset _ _).mpr ⟨x,hx,rfl⟩
      _ ≤ (q+1)*(Fintype.card K+1)^q :=
        LambertDigits.Pisot.Transfer.affineNonnegPatterns_card_le_polynomial normal offset _
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hcount 1) q)
  · have he : s=∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    simp [he]

#print axioms floor_eq_of_integer_thresholds
#print axioms integer_threshold_count_le
#print axioms affine_floor_names_card_le

end LambertDigits.Pisot.Rates
