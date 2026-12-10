import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.SieveTransfer

/-!
# Factorial hit moments derived from raw sieve patterns

`sieve_factorial_moment_bounds` takes a bound for each individual tuple of
exact cores.  The binomial moment, its product-model elementary symmetric
sum, its collision subtraction, and its CRT remainder count are derived by
finite expansions.  None of these quantities is assumed as a moment input.
-/

open Finset
open scoped Classical

namespace LambertDigits.Digits.Foundation.Resonant

theorem powersetCard_filter_eq {ι : Type*} [DecidableEq ι] (J : Finset ι) (p : ι → Prop) (r : ℕ) :
    (J.filter p).powersetCard r =
      (J.powersetCard r).filter (fun u => ∀ i ∈ u, p i) := by
  ext u
  simp only [mem_powersetCard, mem_filter]
  constructor
  · rintro ⟨hu, hr⟩
    exact ⟨⟨fun i hi => (mem_filter.mp (hu hi)).1, hr⟩,
      fun i hi => (mem_filter.mp (hu hi)).2⟩
  · rintro ⟨⟨hu, hr⟩, hp⟩
    exact ⟨fun i hi => mem_filter.mpr ⟨hu hi, hp i hi⟩, hr⟩

theorem choose_hit_count {ι : Type*} [DecidableEq ι] (J : Finset ι) (p : ι → Prop) (r : ℕ) :
    (((J.filter p).card.choose r : ℕ) : ℝ) =
      ∑ u ∈ J.powersetCard r, if ∀ i ∈ u, p i then (1 : ℝ) else 0 := by
  have hn : (J.filter p).card.choose r =
      ∑ u ∈ J.powersetCard r, if ∀ i ∈ u, p i then (1 : ℕ) else 0 := by
    rw [← card_powersetCard, powersetCard_filter_eq, card_filter]
  exact_mod_cast hn

noncomputable def hitCount {ι κ : Type*} [DecidableEq ι] (J : Finset ι)
    (F : ι → Finset κ) (c : ι → Option κ) : ℕ :=
  (J.filter (fun i => coreHit (F i) (c i))).card

theorem binomial_hit_moment_expansion {Ω ι κ : Type*} [DecidableEq ι]
    (s : Finset Ω) (w : Ω → ℝ) (J : Finset ι)
    (F : ι → Finset κ) (c : Ω → ι → Option κ) (r : ℕ) :
    (∑ n ∈ s, w n * ((hitCount J F (c n)).choose r : ℝ)) =
      ∑ u ∈ J.powersetCard r,
        jointHitMass s w (fun n (i : u) => c n i) (fun (i : u) => F i) := by
  unfold hitCount
  simp_rw [choose_hit_count, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro u hu
  unfold jointHitMass
  apply sum_congr rfl
  intro n hn
  congr 1
  simp only [Subtype.forall]

noncomputable def elementarySum {ι : Type*} [DecidableEq ι] (J : Finset ι) (a : ι → ℝ) (r : ℕ) : ℝ :=
  ∑ u ∈ J.powersetCard r, ∏ i ∈ u, a i

noncomputable def collisionMoment {ι κ : Type*} [DecidableEq ι] (J : Finset ι)
    (F : ι → Finset κ) (kappa : ι → κ → ℝ)
    (Good : ∀ u : Finset ι, (u → κ) → Prop) (r : ℕ) : ℝ :=
  ∑ u ∈ J.powersetCard r,
    ∑ d ∈ (Fintype.piFinset (fun (i : u) => F i)).filter (fun d => ¬Good u d),
      ∏ i : u, kappa i (d i)

noncomputable def admissiblePatternCount {ι κ : Type*} [DecidableEq ι] (J : Finset ι)
    (F : ι → Finset κ) (Good : ∀ u : Finset ι, (u → κ) → Prop) (r : ℕ) : ℕ :=
  ∑ u ∈ J.powersetCard r,
    ((Fintype.piFinset (fun (i : u) => F i)).filter (Good u)).card

theorem sieve_factorial_moment_bounds {Ω ι κ : Type*} [DecidableEq ι]
    (s : Finset Ω) (w : Ω → ℝ) (J : Finset ι)
    (F : ι → Finset κ) (c : Ω → ι → Option κ)
    (kappa : ι → κ → ℝ) (Good : ∀ u : Finset ι, (u → κ) → Prop)
    (r : ℕ) (ε R : ℝ)
    (hsupport : ∀ u ∈ J.powersetCard r,
      ∀ d ∈ Fintype.piFinset (fun (i : u) => F i), ∀ n ∈ s,
        (∀ i : u, c n i = some (d i)) → Good u d)
    (hraw : ∀ u ∈ J.powersetCard r,
      ∀ d ∈ Fintype.piFinset (fun (i : u) => F i), Good u d →
        |patternMass s w (fun n (i : u) => c n i) d - ∏ i : u, kappa i (d i)| ≤
          ε * (∏ i : u, kappa i (d i)) + R) :
    let E := elementarySum J (fun i => ∑ d ∈ F i, kappa i d) r
    let C := collisionMoment J F kappa Good r
    let Q : ℝ := admissiblePatternCount J F Good r
    (1 - ε) * (E - C) - Q * R ≤
      (∑ n ∈ s, w n * ((hitCount J F (c n)).choose r : ℝ)) ∧
    (∑ n ∈ s, w n * ((hitCount J F (c n)).choose r : ℝ)) ≤
      (1 + ε) * (E - C) + Q * R := by
  dsimp only
  rw [binomial_hit_moment_expansion]
  have htuple (u : Finset ι) (hu : u ∈ J.powersetCard r) :=
    jointHitMass_bounds_from_raw s w (fun n (i : u) => c n i) (fun (i : u) => F i)
      (Good u) (fun (i : u) d => kappa i d) ε R (hsupport u hu) (hraw u hu)
  have hlo := sum_le_sum (fun u hu => (htuple u hu).1)
  have hhi := sum_le_sum (fun u hu => (htuple u hu).2)
  have hE : (∑ u ∈ J.powersetCard r, ∏ i : u, ∑ d ∈ F i, kappa i d) =
      elementarySum J (fun i => ∑ d ∈ F i, kappa i d) r := by
    unfold elementarySum
    apply sum_congr rfl
    intro u hu
    rw [univ_eq_attach]
    exact prod_attach u (fun i => ∑ d ∈ F i, kappa i d)
  have hQ : (∑ u ∈ J.powersetCard r,
      (((Fintype.piFinset (fun (i : u) => F i)).filter (Good u)).card : ℝ)) =
      (admissiblePatternCount J F Good r : ℝ) := by
    simp only [admissiblePatternCount, Nat.cast_sum]
  constructor
  · simpa only [sum_sub_distrib, ← mul_sum, ← sum_mul, hE, hQ, collisionMoment] using hlo
  · simpa only [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, hE, hQ,
      collisionMoment] using hhi

end LambertDigits.Digits.Foundation.Resonant
