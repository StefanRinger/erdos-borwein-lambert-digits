
import LambertDigits.Partial.ActivePhaseTest
import LambertDigits.Collision.MarkTest

/-! # Periodic factors as a finite sum over progressions

The two periodic factors are taken out jointly. Their product is
not treated as a multiplicative function.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.NumberFields.Galois
open LambertDigits.Collision

theorem correlation_nat_progression (g₁ g₂ : ℕ → ℂ)
    (W ξ b : ℕ) (u : ℝ) :
    normalizedCorrelation g₁ g₂ W (ξ : ℤ) 0 (b : ℤ) u =
      ((W : ℂ) / (u : ℂ)) *
        ∑ n ∈ (Ioc ⌊u⌋₊ ⌊2 * u⌋₊).filter (fun n => n % W = ξ % W),
          g₁ n * g₂ (n + b) := by
  unfold normalizedCorrelation
  congr 1
  have hset : (Ioc ⌊u⌋₊ ⌊2 * u⌋₊).filter
      (fun n : ℕ => (n : ℤ) % (W : ℤ) = (ξ : ℤ) % (W : ℤ)) =
        (Ioc ⌊u⌋₊ ⌊2 * u⌋₊).filter (fun n => n % W = ξ % W) := by
    ext n
    simp only [mem_filter, ← Int.natCast_mod, Nat.cast_inj]
  rw [hset]
  apply sum_congr rfl
  intro n hn
  have hn0 : 0 < n := lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp (mem_filter.mp hn).1).1
  have hnZ : (0 : ℤ) < n := by exact_mod_cast hn0
  have hnbZ : (0 : ℤ) < (n : ℤ) + b := by omega
  simp only [integerValuedExtension, add_zero]
  rw [if_pos hnZ, if_pos hnbZ]
  have hcast : ((n : ℤ) + (b : ℤ)).toNat = n + b := by omega
  simp only [Int.toNat_natCast, hcast]

theorem correlation_periodic_decomposition {Q : ℕ} (hQ : 0 < Q)
    (f g₁ g₂ : ℕ → ℂ) (hper : Function.Periodic f Q)
    (b : ℕ) (u : ℝ) :
    normalizedCorrelation (fun n => f n * g₁ n) (fun n => f n * g₂ n) 1 0 0 (b : ℤ) u =
      (1 / (Q : ℂ)) * ∑ s : Fin Q,
        (f s * f (s + b)) * normalizedCorrelation g₁ g₂ Q (s : ℤ) 0 (b : ℤ) u := by
  let S := Ioc ⌊u⌋₊ ⌊2 * u⌋₊
  let residue : ℕ → Fin Q := fun n => ⟨n % Q, Nat.mod_lt n hQ⟩
  have hf (s : Fin Q) {n : ℕ} (hn : n ∈ S.filter (fun n => residue n = s)) :
      f n * f (n + b) = f s * f (s + b) := by
    have hm : n % Q = (s : ℕ) := congrArg Fin.val (mem_filter.mp hn).2
    have hn' : f n = f s := by rw [← hper.map_mod_nat n, hm]
    have hnb : f (n + b) = f (s + b) := by
      rw [← hper.map_mod_nat (n + b), ← hper.map_mod_nat (s + b)]
      simp only [Nat.add_mod, hm, Nat.mod_eq_of_lt s.isLt, Nat.mod_mod]
    rw [hn', hnb]
  have hset (s : Fin Q) : S.filter (fun n => n % Q = (s : ℕ) % Q) =
      S.filter (fun n => residue n = s) := by
    ext n
    simp [residue, Fin.ext_iff, Nat.mod_eq_of_lt s.isLt]
  have hsum : (∑ s : Fin Q, (f s * f (s + b)) *
      ∑ n ∈ S.filter (fun n => residue n = s), g₁ n * g₂ (n + b)) =
        ∑ n ∈ S, (f n * g₁ n) * (f (n + b) * g₂ (n + b)) := by
    calc
      _ = ∑ s : Fin Q, ∑ n ∈ S.filter (fun n => residue n = s),
          (f n * g₁ n) * (f (n + b) * g₂ (n + b)) := by
        apply sum_congr rfl
        intro s hs
        rw [mul_sum]
        apply sum_congr rfl
        intro n hn
        rw [← hf s hn]
        ring
      _ = _ := Finset.sum_fiberwise S residue _
  have hbase : normalizedCorrelation (fun n => f n * g₁ n)
      (fun n => f n * g₂ n) 1 0 0 (b : ℤ) u =
        (1 / (u : ℂ)) * ∑ n ∈ S,
          (f n * g₁ n) * (f (n + b) * g₂ (n + b)) := by
    simpa only [Nat.cast_zero, Nat.mod_one, filter_true, Nat.cast_one] using
      correlation_nat_progression (fun n => f n * g₁ n) (fun n => f n * g₂ n) 1 0 b u
  rw [hbase]
  symm
  calc
    _ = (1 / (Q : ℂ)) * (((Q : ℂ) / (u : ℂ)) *
        ∑ s : Fin Q, (f s * f (s + b)) *
          ∑ n ∈ S.filter (fun n => residue n = s), g₁ n * g₂ (n + b)) := by
      congr 1
      rw [mul_sum]
      apply sum_congr rfl
      intro s hs
      rw [correlation_nat_progression g₁ g₂ Q s b u, hset s]
      ring
    _ = (1 / (u : ℂ)) * ∑ n ∈ S,
        (f n * g₁ n) * (f (n + b) * g₂ (n + b)) := by
      rw [hsum]
      have hQc : (Q : ℂ) ≠ 0 := by exact_mod_cast hQ.ne'
      have hcancel : (1 / (Q : ℂ)) * ((Q : ℂ) / (u : ℂ)) = 1 / (u : ℂ) := by
        calc
          _ = ((1 / (Q : ℂ)) * Q) * (1 / (u : ℂ)) := by ring
          _ = _ := by rw [one_div_mul_cancel hQc, one_mul]
      rw [← mul_assoc, hcancel]

#print axioms correlation_periodic_decomposition

end LambertDigits.NumberFields.Galois
