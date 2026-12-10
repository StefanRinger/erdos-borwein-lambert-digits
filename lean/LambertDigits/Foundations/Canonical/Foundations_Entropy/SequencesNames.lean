import LambertDigits.Foundations.Canonical.Foundations_Entropy.ScalesSamples
import LambertDigits.Foundations.Canonical.Foundations_Entropy.EntropySequences

/-!
# From long itinerary names to fixed short names

The symbol set of the deterministic sequence may be infinite.
The common finite alphabet of one-letter names suffices.
Encoding into `Fin` is injective on that alphabet and hence preserves
entropy. Every shift is compared explicitly.
-/

open Finset Real
open scoped Classical

noncomputable section

namespace LambertDigits.Foundations.Entropy
open LambertDigits.Averages

/-- The sequence entropy inequality for natural-number symbols from
a finite alphabet, without a stationarity assumption. -/
theorem sequences_entropy_nat (S : LambertDigits.Averages.Sample ℕ)
    (a : ℕ → ℕ) (C : Finset ℕ) (ha : ∀ n, a n ∈ C)
    {K : ℕ} (hC : C.card ≤ K) {ell r : ℕ} (hr : 0 < r) :
    (r : ℝ) * S.H (name a ell) ≤
      (∑ k ∈ range ell, S.H (fun n => name a r (n + k))) +
        (r : ℝ) ^ 2 * logb 2 K := by
  have hCpos : 0 < C.card := card_pos.mpr ⟨a 0, ha 0⟩
  let e : ↥C ≃ Fin C.card := Fintype.equivFinOfCardEq (Fintype.card_coe C)
  let z : ℕ → ℕ → Fin C.card := fun n k => e ⟨a (n + k), ha (n + k)⟩
  have hnames (m t : ℕ) :
      S.H (fun n => name a t (n + m)) = S.H (fun n => wordAt (z n) m t) := by
    apply le_antisymm
    · apply S.H_le_of_determined
      intro i _ j _ h
      funext k
      have hh := congrFun h k
      have hv := congrArg (fun b => (e.symm b).val) hh
      simpa only [wordAt, z, Equiv.symm_apply_apply, name, Nat.add_assoc] using hv
    · apply S.H_le_of_determined
      intro i _ j _ h
      funext k
      apply congrArg e
      apply Subtype.ext
      simpa only [name, Nat.add_assoc] using congrFun h k
  have hword := S.mul_wordEntropy_le_sum (ℓ := ell) hCpos hr z
  have hlong := hnames 0 ell
  simp only [Nat.add_zero] at hlong
  rw [← hlong] at hword
  have hsum : (∑ k ∈ range ell, S.H (fun n => wordAt (z n) k r)) =
      ∑ k ∈ range ell, S.H (fun n => name a r (n + k)) := by
    apply sum_congr rfl
    intro k _
    exact (hnames k r).symm
  rw [hsum] at hword
  have hlog : logb 2 C.card ≤ logb 2 K := by
    unfold logb
    exact div_le_div_of_nonneg_right
      (log_le_log (by exact_mod_cast hCpos) (by exact_mod_cast hC)) (log_pos one_lt_two).le
  exact hword.trans (add_le_add (le_refl _)
    (mul_le_mul_of_nonneg_left hlog (sq_nonneg (r : ℝ))))

/-- Quantitative passage from long words to fixed short words at real
scales. The binary-entropy error vanishes with `ell/Y`. -/
theorem sequences_entropy_dyadic (a : ℕ → ℕ) {ell r K1 Kr : ℕ}
    (hr : 0 < r) (hell : 0 < ell)
    (C1 : Finset (Fin 1 → ℕ)) (h1 : ∀ n, name a 1 n ∈ C1) (hC1 : C1.card ≤ K1)
    (Cr : Finset (Fin r → ℕ)) (hrn : ∀ n, name a r n ∈ Cr) (hCr : Cr.card ≤ Kr)
    {Y : ℝ} (hY : 2 ≤ Y) (hklein : 8 * (ell : ℝ) / Y ≤ 1 / 2) :
    empiricalNamesEntropy a ell Y / (ell : ℝ) ≤
      empiricalNamesEntropy a r Y / (r : ℝ) +
        (binEntropy (8 * (ell : ℝ) / Y) / log 2 +
          (8 * (ell : ℝ) / Y) * logb 2 Kr) / (r : ℝ) +
        (r : ℝ) * logb 2 K1 / (ell : ℝ) := by
  let C : Finset ℕ := C1.image (fun w => w 0)
  have ha : ∀ n, a n ∈ C := by
    intro n
    have hm := mem_image_of_mem (fun w : Fin 1 → ℕ => w 0) (h1 n)
    simpa only [name, Fin.val_zero, Nat.add_zero] using hm
  have hC : C.card ≤ K1 := (card_image_le).trans hC1
  let S := dyadicSample Y (by linarith)
  let err : ℝ := binEntropy (8 * (ell : ℝ) / Y) / log 2 +
    (8 * (ell : ℝ) / Y) * logb 2 Kr
  have hshort (k : ℕ) (hk : k ∈ range ell) :
      S.H (fun n => name a r (n + k)) ≤ empiricalNamesEntropy a r Y + err := by
    have hkreal : (k : ℝ) ≤ ell := by exact_mod_cast (mem_range.mp hk).le
    have hshift := dyadic_entropy_shifted a r k Cr hrn hCr hY
      (div_le_div_of_nonneg_right (by linarith : 8 * (k : ℝ) ≤ 8 * ell)
        (by linarith : 0 ≤ Y)) hklein
    have hdiff := (le_abs_self _).trans hshift
    change _ ≤ _ + err
    dsimp only [S, err] at *
    linarith
  have hs := sum_le_sum hshort
  simp only [sum_const, card_range, nsmul_eq_mul] at hs
  have hword := sequences_entropy_nat S a C ha hC (ell := ell) hr
  rw [← empirical_names_entropy_eq_dyadic_sample a ell Y (by linarith)] at hword
  have hrr : (0 : ℝ) < r := by exact_mod_cast hr
  have hellr : (0 : ℝ) < ell := by exact_mod_cast hell
  have hmul : (r : ℝ) * empiricalNamesEntropy a ell Y ≤
      (ell : ℝ) * (empiricalNamesEntropy a r Y + err) +
        (r : ℝ) ^ 2 * logb 2 K1 := hword.trans (add_le_add hs (le_refl _))
  have hd := div_le_div_of_nonneg_right hmul (mul_pos hrr hellr).le
  calc
    empiricalNamesEntropy a ell Y / (ell : ℝ) =
        ((r : ℝ) * empiricalNamesEntropy a ell Y) / ((r : ℝ) * ell) := by
      field_simp [hrr.ne', hellr.ne']
    _ ≤ ((ell : ℝ) * (empiricalNamesEntropy a r Y + err) +
        (r : ℝ) ^ 2 * logb 2 K1) / ((r : ℝ) * ell) := hd
    _ = _ := by
      dsimp only [err]
      field_simp [hrr.ne', hellr.ne']
      <;> ring

#print axioms sequences_entropy_nat
#print axioms sequences_entropy_dyadic

end LambertDigits.Foundations.Entropy
