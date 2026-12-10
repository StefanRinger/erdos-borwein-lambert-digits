/- Module paths and namespaces were relocated; see PROVENANCE.md. -/

import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.CompletionError
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.Proposition

namespace LambertDigits.Correlation.Construction

open Finset
open LambertDigits.Correlation.Interface LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations
open scoped Classical

/-- All primes in the supply interval used by PropP. -/
noncomputable def completionPrimes (L : ℝ) : Finset ℕ :=
  (range (⌊Real.exp L⌋₊ + 1)).filter (fun p => p.Prime ∧ L < (p : ℝ))

theorem mem_completionPrimes {L : ℝ} {p : ℕ} :
    p ∈ completionPrimes L ↔ p.Prime ∧ L < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp L := by
  constructor
  · intro hp
    obtain ⟨hr, hprime, hlo⟩ := mem_filter.mp hp
    have hpf : p ≤ ⌊Real.exp L⌋₊ := by have := mem_range.mp hr; omega
    exact ⟨hprime, hlo, (Nat.le_floor_iff (Real.exp_pos L).le).mp hpf⟩
  · rintro ⟨hp, hlo, hhi⟩
    apply mem_filter.mpr
    refine ⟨?_, hp, hlo⟩
    apply mem_range.mpr
    have hpf : p ≤ ⌊Real.exp L⌋₊ := Nat.le_floor hhi
    omega

theorem completionPrimes_prime (L : ℝ) : ∀ p ∈ completionPrimes L, p.Prime :=
  fun _ hp => (mem_completionPrimes.mp hp).1

theorem completionPrimes_above_floor (L : ℝ) (hL : 0 ≤ L) :
    ∀ p ∈ completionPrimes L, ⌊L⌋₊ < p := by
  intro p hp
  have hlt : (⌊L⌋₊ : ℝ) < p :=
    (Nat.floor_le hL).trans_lt (mem_completionPrimes.mp hp).2.1
  exact_mod_cast hlt

/-- Multiplicativity on positive inputs, together with f(1)=1, also covers
the coprime boundary cases with a zero argument. -/
theorem normalized_multiplicative_all {f : ℕ → ℂ}
    (hfm : Multiplicative f) (hf1 : f 1 = 1) :
    ∀ m n : ℕ, m.Coprime n → f (m * n) = f m * f n := by
  intro m n hcop
  by_cases hm : m = 0
  · subst m
    have hn : n = 1 := by simpa using hcop
    subst n
    simp [hf1]
  by_cases hn : n = 0
  · subst n
    have hm : m = 1 := by simpa using hcop
    subst m
    simp [hf1]
  exact hfm m n (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero hn) hcop

theorem powerCompletion_unitBoundedMultiplicative (g : ℕ → ℂ)
    (hg : UnitBoundedMultiplicative g) (P : Finset ℕ) :
    UnitBoundedMultiplicative (powerCompletion g P) := by
  refine ⟨powerCompletion_norm_le_one g (unitBoundedMultiplicative_oneBounded hg) P,
    powerCompletion_one g P, ?_⟩
  exact normalized_multiplicative_all (powerCompletion_multiplicative g P)
    (powerCompletion_one g P)

theorem randomCompletion_unitBoundedMultiplicative (g : ℕ → ℂ)
    (hg : UnitBoundedMultiplicative g) (P : Finset ℕ) (ω : P → Bool) :
    UnitBoundedMultiplicative (randomCompletion g P ω) := by
  refine ⟨randomCompletion_norm_le_one g (unitBoundedMultiplicative_oneBounded hg) P ω,
    randomCompletion_one g P ω, ?_⟩
  exact normalized_multiplicative_all (randomCompletion_multiplicative g P ω)
    (randomCompletion_one g P ω)

theorem powerCompletion_fullyActive {A X ϑ : ℝ} {g : ℕ → ℂ}
    (hg : FullyActive A X g ϑ) (P : Finset ℕ) :
    FullyActive A X (powerCompletion g P) ϑ := by
  intro p hp hlo hhi
  rw [powerCompletion_prime g P hp]
  exact hg p hp hlo hhi

theorem powerCompletion_powerOnReserveInterval (g : ℕ → ℂ) (hg1 : g 1 = 1)
    (L : ℝ) (hunit : ∀ p ∈ completionPrimes L, ‖g p‖ = 1) :
    PowerOnReserveInterval L (powerCompletion g (completionPrimes L)) := by
  intro p hp hlo hhi
  have hpP : p ∈ completionPrimes L := mem_completionPrimes.mpr ⟨hp, hlo, hhi⟩
  exact ⟨by rw [powerCompletion_prime g _ hp]; exact hunit p hpP,
    powerCompletion_prime_power g hg1 _ hp hpP⟩

theorem completion_norm_ePhase (ϑ : ℝ) : ‖ePhase ϑ‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem powerCompletion_powerOnReserveInterval_of_fullyActive
    {A X ϑ L : ℝ} {g : ℕ → ℂ} (hg1 : g 1 = 1)
    (hg : FullyActive A X g ϑ) (hlo : lam X ^ A ≤ L)
    (hhi : Real.exp L ≤ X ^ (2 : ℕ)) :
    PowerOnReserveInterval L (powerCompletion g (completionPrimes L)) := by
  apply powerCompletion_powerOnReserveInterval g hg1 L
  intro p hp
  obtain ⟨hprime, hlow, hhigh⟩ := mem_completionPrimes.mp hp
  rw [hg p hprime (hlo.trans_lt hlow) (hhigh.trans hhi), completion_norm_ePhase]

theorem randomCompletion_powerOnReserveInterval (g : ℕ → ℂ) (hg1 : g 1 = 1)
    (L : ℝ) (ω : completionPrimes L → Bool) :
    PowerOnReserveInterval L (randomCompletion g (completionPrimes L) ω) := by
  intro p hp hlo hhi
  have hpP : p ∈ completionPrimes L := mem_completionPrimes.mpr ⟨hp, hlo, hhi⟩
  have he : randomCompletion g (completionPrimes L) ω p =
      unitCoin (g p) (ω ⟨p, hpP⟩) := by
    simpa only [pow_one] using randomCompletion_prime_power g hg1 _ ω hp hpP 1
  refine ⟨by rw [he, norm_unitCoin], ?_⟩
  intro v
  rw [randomCompletion_prime_power g hg1 _ ω hp hpP v, he]

noncomputable def completionProgressionSites (hℓ : ℕ) (b : ℤ) (x : ℝ) : Finset ℕ :=
  (Ioc 0 ⌊x⌋₊).filter (fun n : ℕ => (n : ℤ) % (hℓ : ℤ) = b % (hℓ : ℤ))

theorem pPrefix_eq_completion_sum (f g : ℕ → ℂ) (h ℓ : ℕ) (b : ℤ) (x : ℝ) :
    pPrefix f g h ℓ b x =
      ∑ n ∈ completionProgressionSites ℓ b x, f n * g (n + h) := by
  unfold pPrefix progressionCorrelationSum completionProgressionSites
  apply Finset.sum_congr rfl
  intro n hn
  have hn0 : 0 < n := (mem_Ioc.mp (mem_filter.mp hn).1).1
  have hnz : (0 : ℤ) < n := by exact_mod_cast hn0
  have hnh : (0 : ℤ) < ((n + h : ℕ) : ℤ) := by exact_mod_cast (show 0 < n + h by omega)
  simp only [extendByZero, add_zero, hnz, ↓reduceIte, Int.toNat_natCast, ← Nat.cast_add, hnh]

/-- §9. Completion with a good lower factor and an arbitrary progression filter. -/
theorem pPrefix_completion_transfer_lower (f g : ℕ → ℂ)
    (hf : UnitBoundedMultiplicative f) (hg : UnitBoundedMultiplicative g)
    (L x : ℝ) (hL : 1 ≤ L) (h ℓ : ℕ) (b : ℤ) (C : ℝ)
    (hbound : ∀ ω : completionPrimes L → Bool,
      ‖pPrefix (powerCompletion f (completionPrimes L))
        (randomCompletion g (completionPrimes L) ω) h ℓ b x‖ ≤ C) :
    ‖pPrefix f g h ℓ b x‖ ≤
      C + 4 * ((⌊x⌋₊ + h : ℕ) : ℝ) / (⌊L⌋₊ : ℝ) := by
  simp_rw [pPrefix_eq_completion_sum] at hbound ⊢
  exact completion_transfer_lower f g
    (unitBoundedMultiplicative_multiplicative hf)
    (unitBoundedMultiplicative_multiplicative hg) hf.2.1 hg.2.1
    (unitBoundedMultiplicative_oneBounded hf) (unitBoundedMultiplicative_oneBounded hg)
    (completionPrimes L) (completionPrimes_prime L)
    (completionProgressionSites ℓ b x) ⌊x⌋₊ h ⌊L⌋₊ (filter_subset _ _)
    ((Nat.one_le_floor_iff L).mpr hL) (completionPrimes_above_floor L (by linarith)) C hbound

/-- Good upper factor: the order of the arguments is preserved. -/
theorem pPrefix_completion_transfer_upper (f g : ℕ → ℂ)
    (hf : UnitBoundedMultiplicative f) (hg : UnitBoundedMultiplicative g)
    (L x : ℝ) (hL : 1 ≤ L) (h ℓ : ℕ) (b : ℤ) (C : ℝ)
    (hbound : ∀ ω : completionPrimes L → Bool,
      ‖pPrefix (randomCompletion f (completionPrimes L) ω)
        (powerCompletion g (completionPrimes L)) h ℓ b x‖ ≤ C) :
    ‖pPrefix f g h ℓ b x‖ ≤
      C + 4 * ((⌊x⌋₊ + h : ℕ) : ℝ) / (⌊L⌋₊ : ℝ) := by
  simp_rw [pPrefix_eq_completion_sum] at hbound ⊢
  exact completion_transfer_upper f g
    (unitBoundedMultiplicative_multiplicative hf)
    (unitBoundedMultiplicative_multiplicative hg) hf.2.1 hg.2.1
    (unitBoundedMultiplicative_oneBounded hf) (unitBoundedMultiplicative_oneBounded hg)
    (completionPrimes L) (completionPrimes_prime L)
    (completionProgressionSites ℓ b x) ⌊x⌋₊ h ⌊L⌋₊ (filter_subset _ _)
    ((Nat.one_le_floor_iff L).mpr hL) (completionPrimes_above_floor L (by linarith)) C hbound

end LambertDigits.Correlation.Construction
