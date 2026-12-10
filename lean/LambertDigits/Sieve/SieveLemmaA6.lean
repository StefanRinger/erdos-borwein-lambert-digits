import LambertDigits.Sieve.GeneralSieve
import LambertDigits.Sieve.GeneralProgressionCounting
import LambertDigits.Sieve.AffineResidueClasses
import LambertDigits.Sieve.ArithmeticProgressions

/-! # Lemma on arbitrary finite arithmetic progressions

The theorem uses the actual number X of consecutive terms. The integer
initial point and all integer shifts are arbitrary. Instead of a diameter
bound, exactly the pairwise incongruence modulo every sieve prime required
by the paper suffices. The initial modulus has no upper bound. The model
endpoints established earlier do not need this additional general conclusion.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Sieve
open RelativeSieve LambertDigits.Arithmetic.Model.ModelBandExpansion

set_option backward.isDefEq.respectTransparency false

/-- The relative sieve theorem for a progression actually parameterized
by its initial point. The statement even holds for X=0. -/
theorem sieve_lemma_a6_progression (N z : ℝ)
    (hN : 1 ≤ N) (hlog : 2 ≤ Real.log N) (hz : 1 ≤ z)
    (m k : ℕ) (hm : 1 ≤ m) (hkm : 2 * m ≤ k) (hk : Even k)
    (hε : sieveEpsilon m k ≤ 1)
    (hupper : z ≤ N ^ ((8 * (k : ℝ) + 16)⁻¹))
    (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ max (2 * (m : ℝ)) sieveThreshold < (p : ℝ) ∧
      (p : ℝ) ≤ z)
    (Q X : ℕ) (hQ : 0 < Q) (hPQ : ∀ p ∈ P, p.Coprime Q)
    (a : ℤ) (h : Fin m → ℤ)
    (hincon : ∀ p ∈ P, ∀ i j : Fin m,
      i ≠ j → ¬Int.ModEq (p : ℤ) (h i) (h j)) :
    |(((progressionSet a Q X).filter
        (fun n => ∀ p ∈ P, ¬ (p : ℤ) ∣ (∏ i, (n + h i)))).card : ℝ) -
      (X : ℝ) * ∏ p ∈ P, (1 - (m : ℝ) / p)| ≤
        (sieveEpsilon m k / 2) * (X : ℝ) * (∏ p ∈ P, (1 - (m : ℝ) / p)) +
          N ^ (1 / 4 : ℝ) * (Real.log N) ^ (m + 1) := by
  let r : ∀ p : ↥P, Fin m → Fin p.val := fun p =>
    AffineResidueClasses.site p.val Q (hP p.val p.property).1 (hPQ p.val p.property) a h
  have hr (p : ↥P) : Function.Injective (r p) :=
    AffineResidueClasses.site_injective p.val Q (hP p.val p.property).1
      (hPQ p.val p.property) a h (hincon p.val p.property)
  have hcnt (S : Finset ℕ) (hSP : S ⊆ P) :
      |(∑ n ∈ range X, allHits S (residueClassesHits P r n)) -
        (X : ℝ) * ∏ p ∈ S, ((m : ℝ) / p)| ≤ (m : ℝ) ^ S.card := by
    simpa only [Fintype.card_fin] using
      all_hits_residue_classes_sum_error X P S (fun p hp => (hP p hp).1) hSP r hr
  have hsieve := sieve_window N z hN hlog hz k hk m hm hkm hε hupper P hP
    (range X) (residueClassesHits P r) (X : ℝ) (Nat.cast_nonneg X) hcnt
  have hhit (j p : ℕ) (hp : p ∈ P) :
      residueClassesHits P r j p ↔
        ∃ i : Fin m, (p : ℤ) ∣ progressionsTerm a Q j + h i := by
    apply (residue_classes_hits_val P r j ⟨p, hp⟩).trans
    apply exists_congr
    intro i
    exact (AffineResidueClasses.divisible_iff p Q (hP p hp).1 (hPQ p hp) a h j i).symm
  have hset : (range X).filter (fun j => ∀ p ∈ P, ¬residueClassesHits P r j p) =
      (range X).filter (fun j => ∀ p ∈ P,
        ¬∃ i : Fin m, (p : ℤ) ∣ progressionsTerm a Q j + h i) := by
    apply Finset.filter_congr
    intro j hj
    exact forall_congr' fun p => forall_congr' fun hp => not_congr (hhit j p hp)
  have hcard : ((range X).filter
      (fun j => ∀ p ∈ P, ¬residueClassesHits P r j p)).card =
      ((progressionSet a Q X).filter
        (fun n => ∀ p ∈ P, ¬ (p : ℤ) ∣ (∏ i, (n + h i)))).card := by
    calc
      _ = _ := congrArg Finset.card hset
      _ = _ := by
        convert (sieve_progression_card_eq_index a Q X hQ h P
          (fun p hp => (hP p hp).1)).symm using 1 <;> congr 1
        all_goals
          ext n
          simp only [Finset.mem_filter]
  rw [hcard] at hsieve
  exact hsieve

/-- Exactly X consecutive terms of a progression of common difference Q.
The witness is its first term; the progression cardinality theorem
establishes that its cardinality is X. -/
def isArithmeticProgression (I : Finset ℤ) (Q X : ℕ) : Prop :=
  ∃ a : ℤ, I = progressionSet a Q X

/-- The complete quantified statement of the printed Lemma.
-/
def sieveLemmaA6 : Prop :=
  ∃ w₁ : ℝ, 2 ≤ w₁ ∧
    ∀ m k : ℕ, 1 ≤ m → 2 * m ≤ k → Even k → sieveEpsilon m k ≤ 1 →
      ∀ N z : ℝ, w₁ ≤ N → 2 ≤ z → z ≤ N ^ ((8 * (k : ℝ) + 16)⁻¹) →
        ∀ P : Finset ℕ,
          (∀ p ∈ P, p.Prime ∧ max (2 * (m : ℝ)) w₁ < (p : ℝ) ∧ (p : ℝ) ≤ z) →
          ∀ Q X : ℕ, 0 < Q → 1 ≤ X → (∀ p ∈ P, p.Coprime Q) →
            ∀ I : Finset ℤ, isArithmeticProgression I Q X →
              ∀ h : Fin m → ℤ,
                (∀ p ∈ P, ∀ i j : Fin m, i ≠ j →
                  ¬Int.ModEq (p : ℤ) (h i) (h j)) →
                |((I.filter (fun n => ∀ p ∈ P,
                    ¬ (p : ℤ) ∣ (∏ i, (n + h i)))).card : ℝ) -
                    (X : ℝ) * ∏ p ∈ P, (1 - (m : ℝ) / p)| ≤
                  (sieveEpsilon m k / 2) * (X : ℝ) *
                    (∏ p ∈ P, (1 - (m : ℝ) / p)) +
                      N ^ (1 / 4 : ℝ) * (Real.log N) ^ (m + 1)

/-- Lemma without a sieve import or any other mathematical input.
-/
theorem sieve_lemma_a6 : sieveLemmaA6 := by
  refine ⟨max sieveThreshold (Real.exp 2),
    sieve_threshold_ge_two.trans (le_max_left _ _), ?_⟩
  intro m k hm hkm hk hε N z hN hz hupper P hP Q X hQ _hX hPQ I hI h hincon
  obtain ⟨a, rfl⟩ := hI
  have hNexp : Real.exp 2 ≤ N := (le_max_right _ _).trans hN
  have hN1 : 1 ≤ N :=
    (Real.one_le_exp_iff.mpr (by norm_num : (0 : ℝ) ≤ 2)).trans hNexp
  have hlog : 2 ≤ Real.log N := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 2) hNexp
  have hP' : ∀ p ∈ P, p.Prime ∧ max (2 * (m : ℝ)) sieveThreshold < (p : ℝ) ∧
      (p : ℝ) ≤ z := by
    intro p hp
    refine ⟨(hP p hp).1, ?_, (hP p hp).2.2⟩
    exact max_lt_iff.mpr
      ⟨(le_max_left _ _).trans_lt (hP p hp).2.1,
        (le_max_left _ _).trans_lt ((le_max_right _ _).trans_lt (hP p hp).2.1)⟩
  exact sieve_lemma_a6_progression N z hN1 hlog (by linarith) m k hm hkm hk hε
    hupper P hP' Q X hQ hPQ a h hincon

#print axioms sieve_lemma_a6_progression
#print axioms sieve_lemma_a6

end LambertDigits.Sieve
