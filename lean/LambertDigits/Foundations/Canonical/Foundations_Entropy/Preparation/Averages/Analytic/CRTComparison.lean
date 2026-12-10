import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Analytic.ProgressionCounts

/-! # CRT comparison for individual monomials

Each monomial in the bandwise truncations of Lemma has a squarefree modulus.
The comparison below applies to every finite pairwise-coprime modulus family,
with no upper bound on that product. The only progression error is `1/J`.
-/

open Finset

namespace LambertDigits.Averages

open Classical in
/-- The finite CRT monomial estimate in Lemma. The product residue norm factors
exactly, and the progression enters only through reciprocal sample length.
-/
theorem norm_progression_crt_prod_sub_prod_mean_le {ι : Type*} [Fintype ι]
    (q : ι → ℕ) [∀ i, NeZero (q i)] [NeZero (∏ i, q i)]
    (hpair : Pairwise (fun i j => Nat.Coprime (q i) (q j)))
    (a b : ℤ) (hab : a < b) (L : ℕ) (s : ℤ)
    (hL : Nat.Coprime L (∏ i, q i)) (f : ∀ i, ZMod (q i) → ℂ) :
    ‖(intervalSample a b hab).complexMean
        (fun k => ∏ i, f i (((L : ℤ) * k + s : ℤ) : ZMod (q i))) -
      ∏ i, uniformMean (f i)‖ ≤ (∏ i, ∑ v, ‖f i v‖) / ((b : ℝ) - a) := by
  let g : ZMod (∏ i, q i) → ℂ := fun v => ∏ i, f i (ZMod.prodEquivPi q hpair v i)
  have h := norm_intervalSample_affine_sub_uniformMean_le a b hab L (∏ i, q i) s hL g
  have hmean : uniformMean g = ∏ i, uniformMean (f i) := uniformMean_crt_prod q hpair f
  have hnorm : (∑ v, ‖g v‖) = ∏ i, ∑ v, ‖f i v‖ := sum_norm_crt_prod q hpair f
  rw [hmean, hnorm] at h
  simpa only [g, ZMod.prodEquivPi_apply, map_intCast, one_div_mul_eq_div] using h

open Classical in
/-- A common local residue budget `G` gives the monomial error `G^k/J` used in
Lemma. This estimate has no cutoff assumption on the product modulus.
-/
theorem norm_progression_crt_prod_sub_prod_mean_le_pow {ι : Type*} [Fintype ι]
    (q : ι → ℕ) [∀ i, NeZero (q i)] [NeZero (∏ i, q i)]
    (hpair : Pairwise (fun i j => Nat.Coprime (q i) (q j)))
    (a b : ℤ) (hab : a < b) (L : ℕ) (s : ℤ)
    (hL : Nat.Coprime L (∏ i, q i)) (f : ∀ i, ZMod (q i) → ℂ) (G : ℝ)
    (hG : ∀ i, ∑ v, ‖f i v‖ ≤ G) :
    ‖(intervalSample a b hab).complexMean
        (fun k => ∏ i, f i (((L : ℤ) * k + s : ℤ) : ZMod (q i))) -
      ∏ i, uniformMean (f i)‖ ≤ G ^ Fintype.card ι / ((b : ℝ) - a) := by
  refine (norm_progression_crt_prod_sub_prod_mean_le q hpair a b hab L s hL f).trans ?_
  have hJ : (0 : ℝ) ≤ (b : ℝ) - a := by exact_mod_cast sub_nonneg.mpr hab.le
  apply div_le_div_of_nonneg_right _ hJ
  calc
    (∏ i, ∑ v, ‖f i v‖) ≤ ∏ _i : ι, G :=
      prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => norm_nonneg _) (fun i _ => hG i)
    _ = G ^ Fintype.card ι := by rw [prod_const, card_univ]

end LambertDigits.Averages
