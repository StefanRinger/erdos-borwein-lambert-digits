import LambertDigits.Additive.PrimePreservingTruncation
import LambertDigits.Additive.ActiveParameters
import LambertDigits.Arithmetic.Model.Moment
import LambertDigits.Arithmetic.Model.Exceptions
import LambertDigits.Additive.Model.TameOutsideSources

/-! # The active exponential moment for the actual prime-preserving truncation -/
noncomputable section
open Filter Finset Real
open scoped Classical Topology BigOperators
namespace LambertDigits.Additive.Active
open LambertDigits.Arithmetic.Model LambertDigits.Additive.Model.TameModel

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the actual truncation is bounded by the number of active prime divisors plus a fixed small-prime correction. -/
theorem truncationLeActiveCount (w : ℕ → ℕ) (C P k n : ℕ)
    (hC : ∀ p : ℕ, p.Prime → w p ≤ C) :
    primePreservingTruncation w P k n ≤
      primePreservingBound w C P k *
        ((n.primeFactors.filter (fun p => p ∈ primeSet w)).card + P.primesLE.card) := by
  let B := primePreservingBound w C P k
  have hCbound : C ≤ B := (primePreservingBoundLower w C P k).2
  have hsmall : (n.primeFactors.filter (fun p => p ≤ P)) ⊆ P.primesLE := by
    intro p hp
    exact Nat.mem_primesLE.mpr ⟨(mem_filter.mp hp).2,
      Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1⟩
  have hpoint (p : ℕ) (hp : p ∈ n.primeFactors) :
      (if p ≤ P then w (p ^ min (n.factorization p) k) else w p) ≤
        (if p ∈ primeSet w then B else 0) + (if p ≤ P then B else 0) := by
    have hprime := Nat.prime_of_mem_primeFactors hp
    by_cases hpP : p ≤ P
    · have hmem : (p,min (n.factorization p) k) ∈ P.primesLE ×ˢ range (k+1) :=
        mem_product.mpr ⟨Nat.mem_primesLE.mpr ⟨hpP,hprime⟩,
          mem_range.mpr (Nat.lt_succ_of_le (Nat.min_le_right _ _))⟩
      have hb : w (p ^ min (n.factorization p) k) ≤ B :=
        (Finset.le_sup (f := fun pj : ℕ × ℕ => w (pj.1 ^ pj.2)) hmem).trans
          ((le_max_right _ _).trans (le_max_right _ _))
      simp only [hpP,ite_true]
      exact hb.trans (Nat.le_add_left _ _)
    · simp only [hpP,ite_false,add_zero]
      by_cases ha : p ∈ primeSet w
      · simp only [ha,ite_true]
        exact (hC p hprime).trans hCbound
      · have hz : w p = 0 := by
          by_contra hn
          exact ha ⟨hprime,hn⟩
        simp [ha,hz]
  calc
    _ = ∑ p ∈ n.primeFactors,
        if p ≤ P then w (p ^ min (n.factorization p) k) else w p :=
      primePreservingTruncationSum w P k n
    _ ≤ ∑ p ∈ n.primeFactors,
        ((if p ∈ primeSet w then B else 0) + (if p ≤ P then B else 0)) :=
      sum_le_sum hpoint
    _ = (n.primeFactors.filter (fun p => p ∈ primeSet w)).card * B +
        (n.primeFactors.filter (fun p => p ≤ P)).card * B := by
      rw [sum_add_distrib,←sum_filter,←sum_filter]
      simp
    _ ≤ (n.primeFactors.filter (fun p => p ∈ primeSet w)).card * B + P.primesLE.card * B :=
      Nat.add_le_add_left (Nat.mul_le_mul_right B (card_le_card hsmall)) _
    _ = _ := by dsimp [B]; ring

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), only the active-prime Omega moment is needed for the true truncation; the small-prime cost is fixed. -/
theorem truncationLeActiveOmega (w : ℕ → ℕ) (C P k n : ℕ)
    (hC : ∀ p : ℕ, p.Prime → w p ≤ C) :
    primePreservingTruncation w P k n ≤
      primePreservingBound w C P k * (OmegaIn (primeSet w) n + P.primesLE.card) :=
  (truncationLeActiveCount w C P k n hC).trans
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right
      (restricted_primeFactors_card_le_OmegaIn (primeSet w) n) _))

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the true exterior-source prefix has an active-prime exponential tail, with a fixed cutoff correction. -/
theorem truncatedExteriorPrefixLe (w : ℕ → ℕ) (C P k U x₀ : ℕ)
    (hC : ∀ p : ℕ, p.Prime → w p ≤ C) {z : ℝ} (hz1 : 1 < z) (hz2 : z < 2) :
    ((outsideSources (primePreservingTruncation w P k) U x₀).card : ℝ) ≤
      z ^ ((P.primesLE.card : ℝ) - (x₀ : ℝ) / primePreservingBound w C P k) *
        (U : ℝ) * Real.exp ((z-1) *
          ∑ p ∈ U.primesLE.filter (fun p => p ∈ primeSet w), (p : ℝ)⁻¹ + momentError z) := by
  let B := primePreservingBound w C P k
  have hB : (0 : ℝ) < B := by exact_mod_cast (primePreservingBoundLower w C P k).1
  have hpoint (q : ℕ) (hq : q ∈ outsideSources (primePreservingTruncation w P k) U x₀) :
      (1 : ℝ) ≤ z ^ ((P.primesLE.card : ℝ) - (x₀ : ℝ)/B) * z ^ OmegaIn (primeSet w) q := by
    have hvalue := (mem_filter.mp hq).2
    have hΩ := truncationLeActiveOmega w C P k q hC
    have hlt : (x₀ : ℝ)/B-(P.primesLE.card : ℝ) < (OmegaIn (primeSet w) q : ℝ) := by
      have hh : (x₀ : ℝ) < (B : ℝ) * ((OmegaIn (primeSet w) q : ℝ)+(P.primesLE.card : ℝ)) := by
        exact_mod_cast hvalue.trans_le hΩ
      apply (sub_lt_iff_lt_add).mpr
      apply (div_lt_iff₀ hB).mpr
      nlinarith
    have h := omega_deletion_le (b := 1) (B := (x₀ : ℝ)/B-(P.primesLE.card : ℝ))
      (k := OmegaIn (primeSet w) q) (by norm_num) hz1
    convert (show (1 : ℝ) ≤ z ^ (-((x₀ : ℝ)/B-(P.primesLE.card : ℝ))) *
      z ^ OmegaIn (primeSet w) q from by simpa only [if_pos hlt,mul_one] using h) using 1 <;> congr 2 <;> ring
  have hm := moment_prefix_nat_le (primeSet w) hz1.le hz2 U
  calc
    _ = ∑ _q ∈ outsideSources (primePreservingTruncation w P k) U x₀, (1 : ℝ) := by simp
    _ ≤ ∑ q ∈ outsideSources (primePreservingTruncation w P k) U x₀,
        z ^ ((P.primesLE.card : ℝ) - (x₀ : ℝ)/B) * z ^ OmegaIn (primeSet w) q := sum_le_sum hpoint
    _ ≤ ∑ q ∈ Icc 1 U,
        z ^ ((P.primesLE.card : ℝ) - (x₀ : ℝ)/B) * z ^ OmegaIn (primeSet w) q :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    _ = z ^ ((P.primesLE.card : ℝ) - (x₀ : ℝ)/B) * ∑ q ∈ Icc 1 U, z ^ OmegaIn (primeSet w) q := by rw [mul_sum]
    _ ≤ z ^ ((P.primesLE.card : ℝ) - (x₀ : ℝ)/B) * ((U : ℝ) * Real.exp ((z-1)*
        ∑ p ∈ U.primesLE.filter (fun p => p ∈ primeSet w), (p : ℝ)⁻¹ + momentError z)) :=
      mul_le_mul_of_nonneg_left hm (by positivity)
    _ = _ := by dsimp [B]; ring

end LambertDigits.Additive.Active
#print axioms LambertDigits.Additive.Active.truncationLeActiveCount
#print axioms LambertDigits.Additive.Active.truncatedExteriorPrefixLe
