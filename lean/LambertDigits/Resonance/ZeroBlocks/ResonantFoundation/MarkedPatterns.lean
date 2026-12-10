import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.MarkedTuples

/-!
# Extra-prime sieve patterns and the good-tuple first moment

`RawExtraPrimePatternUpper` is an estimate for the actual conjunction of an
exact core pattern and one further divisibility condition.  No conditional
moment is assumed.  Summing these raw counts proves the marked-tuple loss.
-/

open Finset
open scoped Classical

namespace LambertDigits.Digits.Foundation.Resonant

def primeCountIn (Q : Finset ℕ) (m : ℕ) : ℕ :=
  (Q.filter (fun p => p ∣ m)).card

theorem primeCountIn_eq_sum (Q : Finset ℕ) (m : ℕ) :
    (primeCountIn Q m : ℝ) = ∑ p ∈ Q, if p ∣ m then (1 : ℝ) else 0 := by
  simp only [primeCountIn, card_filter, Nat.cast_sum, Nat.cast_ite,
    Nat.cast_one, Nat.cast_zero]

theorem jointHitMass_upper_one_sided {Ω ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset Ω) (w : Ω → ℝ) (c : Ω → ι → Option κ) (F : ι → Finset κ)
    (Good : (ι → κ) → Prop) (kappa : ι → κ → ℝ) (A R : ℝ)
    (hA : 0 ≤ A) (hk : ∀ i d, 0 ≤ kappa i d)
    (hsupport : ∀ d ∈ Fintype.piFinset F, ∀ n ∈ s,
      (∀ i, c n i = some (d i)) → Good d)
    (hraw : ∀ d ∈ Fintype.piFinset F, Good d →
      patternMass s w c d ≤ A * (∏ i, kappa i (d i)) + R) :
    jointHitMass s w c F ≤
      A * (∏ i, ∑ d ∈ F i, kappa i d) +
        ((Fintype.piFinset F).filter Good).card * R := by
  rw [jointHitMass_eq_supported s w c F Good hsupport]
  calc
    _ ≤ ∑ d ∈ (Fintype.piFinset F).filter Good,
        (A * (∏ i, kappa i (d i)) + R) := by
      apply sum_le_sum
      intro d hd
      exact hraw d (mem_filter.mp hd).1 (mem_filter.mp hd).2
    _ = A * (∑ d ∈ (Fintype.piFinset F).filter Good, ∏ i, kappa i (d i)) +
        ((Fintype.piFinset F).filter Good).card * R := by
      simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      gcongr
      calc
        _ ≤ ∑ d ∈ Fintype.piFinset F, ∏ i, kappa i (d i) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by
            intro d hd hnot
            exact prod_nonneg fun i hi => hk i (d i))
        _ = _ := model_pattern_product F kappa

namespace ArithmeticSieveData

def RawExtraPrimePatternUpper (D : ArithmeticSieveData) (M : ℕ)
    (Q : Finset ℕ) (ε remainder : ℝ) : Prop :=
  ∀ u ∈ D.shifts.powersetCard M,
    ∀ d ∈ Fintype.piFinset (fun (j : u) => D.family j), DisjointPattern u d →
      ∀ i ∈ u, ∀ p ∈ Q,
        patternMass D.sample (fun n => D.weight n * if p ∣ n + i then 1 else 0)
            (fun n (j : u) => D.core n j) d ≤
          (1 + ε) * (∏ j : u, coreWeight D.primes (d j)) / (p : ℝ) + remainder

theorem marked_pattern_upper (D : ArithmeticSieveData) (M : ℕ)
    (Q : Finset ℕ) (F : ℕ → ℕ → ℕ) (L : ℕ)
    (ε₀ R₀ ε₁ R₁ : ℝ)
    (hbase : D.RawExactPatternEstimate M ε₀ R₀)
    (hextra : D.RawExtraPrimePatternUpper M Q ε₁ R₁)
    (hF : ∀ n ∈ D.sample, ∀ i ∈ D.shifts,
      F n i ≤ L + primeCountIn Q (n + i))
    (u : Finset ℕ) (hu : u ∈ D.shifts.powersetCard M)
    (d : u → Finset ℕ) (hd : d ∈ Fintype.piFinset (fun (j : u) => D.family j))
    (hg : DisjointPattern u d) (i : ℕ) (hi : i ∈ u) :
    patternMass D.sample (fun n => D.weight n * (F n i : ℝ))
        (fun n (j : u) => D.core n j) d ≤
      ((L : ℝ) * (1 + ε₀) + (1 + ε₁) * (∑ p ∈ Q, (p : ℝ)⁻¹)) *
        (∏ j : u, coreWeight D.primes (d j)) +
          ((L : ℝ) * R₀ + Q.card * R₁) := by
  let model : ℝ := ∏ j : u, coreWeight D.primes (d j)
  have hb : patternMass D.sample D.weight (fun n (j : u) => D.core n j) d ≤
      (1 + ε₀) * model + R₀ := by
    have h := (abs_le.mp (hbase u hu d hd hg)).2
    dsimp only [model]
    linarith
  have he : (∑ p ∈ Q,
      patternMass D.sample (fun n => D.weight n * if p ∣ n + i then 1 else 0)
        (fun n (j : u) => D.core n j) d) ≤
      (1 + ε₁) * model * (∑ p ∈ Q, (p : ℝ)⁻¹) + Q.card * R₁ := by
    have h := sum_le_sum (fun p hp => hextra u hu d hd hg i hi p hp)
    simpa only [div_eq_mul_inv, sum_add_distrib, ← mul_sum, sum_const,
      nsmul_eq_mul, model] using h
  have hp : patternMass D.sample (fun n => D.weight n * (F n i : ℝ))
      (fun n (j : u) => D.core n j) d ≤
      (L : ℝ) * patternMass D.sample D.weight (fun n (j : u) => D.core n j) d +
        ∑ p ∈ Q,
          patternMass D.sample (fun n => D.weight n * if p ∣ n + i then 1 else 0)
            (fun n (j : u) => D.core n j) d := by
    unfold patternMass
    rw [mul_sum, sum_comm, ← sum_add_distrib]
    apply sum_le_sum
    intro n hn
    have hf : (F n i : ℝ) ≤ (L : ℝ) + primeCountIn Q (n + i) := by
      exact_mod_cast hF n hn i ((mem_powersetCard.mp hu).1 hi)
    have hw := D.weight_nonneg n hn
    by_cases hpat : ∀ j : u, D.core n j = some (d j)
    · simp only [if_pos hpat, mul_one]
      rw [← mul_sum, ← primeCountIn_eq_sum]
      nlinarith
    · simp only [if_neg hpat, mul_zero, sum_const_zero, add_zero, le_refl]
  have hLb := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg L)
  dsimp only [model] at *
  nlinarith

theorem marked_coordinate_upper (D : ArithmeticSieveData) (M : ℕ)
    (Q : Finset ℕ) (F : ℕ → ℕ → ℕ) (L : ℕ)
    (ε₀ R₀ ε₁ R₁ : ℝ) (hε₀ : 0 ≤ ε₀) (hε₁ : 0 ≤ ε₁)
    (hbase : D.RawExactPatternEstimate M ε₀ R₀)
    (hextra : D.RawExtraPrimePatternUpper M Q ε₁ R₁)
    (hF : ∀ n ∈ D.sample, ∀ i ∈ D.shifts,
      F n i ≤ L + primeCountIn Q (n + i))
    (u : Finset ℕ) (hu : u ∈ D.shifts.powersetCard M) (i : ℕ) (hi : i ∈ u) :
    (∑ n ∈ D.sample, D.weight n * (if D.allHits n u then 1 else 0) * (F n i : ℝ)) ≤
      ((L : ℝ) * (1 + ε₀) + (1 + ε₁) * (∑ p ∈ Q, (p : ℝ)⁻¹)) *
        (∏ j ∈ u, D.intensity j) +
          (((Fintype.piFinset (fun (j : u) => D.family j)).filter
            (DisjointPattern u)).card : ℝ) * ((L : ℝ) * R₀ + Q.card * R₁) := by
  have h := jointHitMass_upper_one_sided D.sample
    (fun n => D.weight n * (F n i : ℝ)) (fun n (j : u) => D.core n j)
    (fun (j : u) => D.family j) (DisjointPattern u)
    (fun (_j : u) d => coreWeight D.primes d)
    ((L : ℝ) * (1 + ε₀) + (1 + ε₁) * (∑ p ∈ Q, (p : ℝ)⁻¹))
    ((L : ℝ) * R₀ + Q.card * R₁)
    (by positivity) (fun _ d => D.coreWeight_nonneg d)
    (fun d hd n hn hpat => D.actual_pattern_disjoint (mem_powersetCard.mp hu).1 d n hpat)
    (fun d hd hg => D.marked_pattern_upper M Q F L ε₀ R₀ ε₁ R₁ hbase hextra hF u hu d hd hg i hi)
  have hjoint : jointHitMass D.sample (fun n => D.weight n * (F n i : ℝ))
      (fun n (j : u) => D.core n j) (fun (j : u) => D.family j) =
      ∑ n ∈ D.sample, D.weight n * (if D.allHits n u then 1 else 0) * (F n i : ℝ) := by
    unfold jointHitMass
    apply sum_congr rfl
    intro n hn
    have hiff : (∀ j : u, coreHit (D.family j) (D.core n j)) ↔ D.allHits n u := by
      exact Subtype.forall
    rw [if_congr hiff rfl rfl]
    ring
  rw [hjoint] at h
  have hprod : (∏ j : u, ∑ d ∈ D.family j, coreWeight D.primes d) =
      ∏ j ∈ u, D.intensity j := by
    rw [Finset.univ_eq_attach]
    exact prod_attach u D.intensity
  rw [hprod] at h
  exact h

end ArithmeticSieveData

end LambertDigits.Digits.Foundation.Resonant
