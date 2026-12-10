import LambertDigits.Rates.GoodDilation
import LambertDigits.Rates.Pinsker

/-!
# Exact full-block mixtures

The final incomplete block is charged at its actual length. This gives
the remainder-free mixture estimate.
-/

noncomputable section
open Finset Real LambertDigits.Foundations.Entropy LambertDigits.Averages
open scoped Classical

namespace LambertDigits.Rates

/-- The literal word, encoded into the finite digit alphabet. -/
def finName (a : ℕ → ℕ) {B : ℕ} (ha : ∀ n, a n < B) (r m : ℕ) : Fin r → Fin B :=
  fun j => ⟨a (m + j.val), ha _⟩

theorem sample_finName_law (S : Sample ℕ) (a : ℕ → ℕ) {B : ℕ}
    (ha : ∀ n, a n < B) (r : ℕ) (w : Fin r → Fin B) :
    S.law (finName a ha r) w = S.law (name a r) (fun j => (w j : ℕ)) := by
  unfold Sample.law
  congr 1
  apply filter_congr
  intro n _
  constructor
  · intro hn
    funext j
    exact congrArg Fin.val (congrFun hn j)
  · intro hn
    funext j
    apply Fin.ext
    exact congrFun hn j

theorem sample_finName_entropy (S : Sample ℕ) (a : ℕ → ℕ) {B : ℕ}
    (ha : ∀ n, a n < B) (r : ℕ) :
    S.H (finName a ha r) = S.H (name a r) := by
  apply le_antisymm
  · apply S.H_le_of_determined _ _
    intro i _ j _ h
    funext k
    apply Fin.ext
    exact congrFun h k
  · apply S.H_le_of_determined _ _
    intro i _ j _ h
    funext k
    exact congrArg Fin.val (congrFun h k)

/-- Full blocks and the actual final remainder determine the long word. -/
theorem word_eq_of_full_blocks {B ell r : ℕ} (hr : 0 < r)
    (z y : ℕ → Fin B)
    (hblocks : (fun j : Fin (ell / r) => wordAt z (j.val * r) r) =
      (fun j : Fin (ell / r) => wordAt y (j.val * r) r))
    (hrest : wordAt z (ell / r * r) (ell % r) =
      wordAt y (ell / r * r) (ell % r)) :
    wordAt z 0 ell = wordAt y 0 ell := by
  funext n
  by_cases hn : n.val < ell / r * r
  · have hj : n.val / r < ell / r := Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using hn)
    have hh := congrFun (congrFun hblocks ⟨n.val / r, hj⟩) ⟨n.val % r, Nat.mod_lt _ hr⟩
    have hcover : n.val / r * r + n.val % r = n.val := by simpa [Nat.mul_comm] using Nat.div_add_mod n.val r
    simpa only [wordAt, hcover, Nat.zero_add] using hh
  · have heq : ell / r * r + ell % r = ell := by simpa [Nat.mul_comm] using Nat.div_add_mod ell r
    have hrem : n.val - ell / r * r < ell % r := by omega
    have hh := congrFun hrest ⟨n.val - ell / r * r, hrem⟩
    have hcover : ell / r * r + (n.val - ell / r * r) = n.val := by omega
    simpa only [wordAt, hcover, Nat.zero_add] using hh

/-- Exact full-block entropy subadditivity with the true remainder length. -/
theorem full_blocks_entropy {ι : Type*} (S : Sample ι) {B ell r : ℕ}
    (hr : 0 < r) (z : ι → ℕ → Fin B) :
    S.H (fun i => wordAt (z i) 0 ell) ≤
      (∑ j : Fin (ell / r), S.H (fun i => wordAt (z i) (j.val * r) r)) +
        (ell % r : ℕ) * logb 2 B := by
  have hdet := S.H_le_add_of_determined
    (fun i => wordAt (z i) 0 ell)
    (fun i j => wordAt (z i) ((j : Fin (ell / r)).val * r) r)
    (fun i => wordAt (z i) (ell / r * r) (ell % r))
    (fun i _ j _ hb he => word_eq_of_full_blocks hr (z j) (z i) hb he)
  exact hdet.trans (add_le_add (S.H_pi_le_sum_bits _)
    (S.wordEntropy_le_log z (ell / r * r) (ell % r)))

/-- Concavity turns the exact block decomposition into a deficit bound. -/
theorem full_block_mixture_entropy {ι : Type*} (S : Sample ι) {B ell r : ℕ}
    (hr : 0 < r) (hq : 0 < ell / r) (z : ι → ℕ → Fin B) :
    (ell / r : ℕ) * ((r : ℝ) * logb 2 B -
      (S.uniformExtension (ell / r) hq).H
        (fun p => wordAt (z p.1) (p.2.val * r) r)) ≤
      (ell : ℝ) * logb 2 B - S.H (fun i => wordAt (z i) 0 ell) := by
  have hblocks := full_blocks_entropy S (ell := ell) hr z
  have hmix := S.H_uniformExtension_ge_average hq
    (fun p => wordAt (z p.1) (p.2.val * r) r)
  have hqR : (0 : ℝ) < ((ell / r : ℕ) : ℝ) := by exact_mod_cast hq
  have hm := (div_le_iff₀ hqR).mp hmix
  have heq : ((ell / r : ℕ) : ℝ) * r + (ell % r : ℕ) = ell := by
    exact_mod_cast (show ell / r * r + ell % r = ell by simpa [Nat.mul_comm] using Nat.div_add_mod ell r)
  nlinarith [congrArg (fun x : ℝ => x * logb 2 B) heq]

/-- The actual uniform mixture of the full length-`r` blocks at a dyadic scale. -/
def blockMixture (a : ℕ → ℕ) {B : ℕ} (ha : ∀ n, a n < B)
    (ell r : ℕ) (Y : ℝ) (hY : 1 ≤ Y) (hq : 0 < ell / r) :
    LambertDigits.Probability.Law (Fin r → Fin B) where
  mass := ((dyadicSample Y hY).uniformExtension (ell / r) hq).law
    (fun p => finName a ha r (p.1 + p.2.val * r))
  nonneg := Sample.law_nonneg _ _
  sum_eq_one := Sample.sum_law_univ _ _

theorem blockMixture_law (a : ℕ → ℕ) {B : ℕ} (ha : ∀ n, a n < B)
    (ell r : ℕ) (Y : ℝ) (hY : 1 ≤ Y) (hq : 0 < ell / r) (w : Fin r → Fin B) :
    (blockMixture a ha ell r Y hY hq).mass w =
      (∑ j : Fin (ell / r), (dyadicSample Y hY).law
        (fun n => finName a ha r (n + j.val * r)) w) / (ell / r : ℕ) := by
  exact Sample.uniformExtension_law _ hq _ w

/-- Natural-log relative entropy of the genuine mixture, with no block-end loss. -/
theorem blockMixture_entropy_bound (a : ℕ → ℕ) {B ell r : ℕ}
    (ha : ∀ n, a n < B) (hr : 0 < r) (hq : 0 < ell / r)
    {Y : ℝ} (hY : 1 ≤ Y) :
    (ell / r : ℕ) *
      (logb 2 (Fintype.card (Fin r → Fin B)) -
        LambertDigits.Averages.finiteEntropy (blockMixture a ha ell r Y hY hq).mass) ≤
      (ell : ℝ) * logb 2 B - empiricalNamesEntropy a ell Y := by
  let S := dyadicSample Y hY
  let z : ℕ → ℕ → Fin B := fun m j => ⟨a (m + j), ha _⟩
  have ht := full_block_mixture_entropy S hr hq z
  have hlong : S.H (fun i => wordAt (z i) 0 ell) = empiricalNamesEntropy a ell Y := by
    rw [empirical_names_entropy_eq_dyadic_sample a ell Y hY, ← sample_finName_entropy S a ha ell]
    apply S.H_congr
    intro i _
    funext j
    apply Fin.ext
    simp [wordAt, z, finName]
  have hshort : (S.uniformExtension (ell / r) hq).H
      (fun p => wordAt (z p.1) (p.2.val * r) r) =
      LambertDigits.Averages.finiteEntropy (blockMixture a ha ell r Y hY hq).mass := by
    dsimp only [blockMixture]
    rw [← Sample.H_eq_finiteEntropy]
    apply Sample.H_congr
    intro i _
    funext j
    apply Fin.ext
    dsimp [wordAt, z, finName]
    rw [Nat.add_assoc]
  rw [hlong, hshort] at ht
  simpa only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, logb_pow] using ht

#print axioms full_block_mixture_entropy
#print axioms blockMixture_entropy_bound

end LambertDigits.Rates
