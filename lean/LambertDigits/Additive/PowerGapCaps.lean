import LambertDigits.Collision.GlobalRates

/-! # One actual outer-prime cap for an arbitrary finite nonlinear gap set

The finite counting proof is copied from `LambertDigits.Collision.GlobalEvent`,
with its fixed interval of gaps replaced by the actual finite gap set.
-/
noncomputable section
open Filter Finset Real LambertDigits.Arithmetic.Model LambertDigits.Collision
open scoped Classical Topology BigOperators
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), one true good
event simultaneously caps the exterior prime count at every required gap. -/
def gapCapGood (X u : ℝ) (B : Finset ℕ) (n : ℕ) : Prop :=
  ∀ b ∈ B, outsideCount X u (n+b) ≤ LambertDigits.Collision.w X

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the actual
finite source exception set of the common gap cap. -/
def gapCapBadSet (X u : ℝ) (B S : Finset ℕ) : Finset ℕ :=
  S.filter (fun n => ¬gapCapGood X u B n)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the failure
mass is measured in the unchanged original dyadic source window. -/
def gapCapFailure (X u : ℝ) (B : Finset ℕ) : ℝ :=
  ((gapCapBadSet X u B (sample u)).card : ℝ)/u

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the common
good event supplies the exact two source caps without independence. -/
theorem gapCapAtZeroAndGap {X u : ℝ} {B : Finset ℕ} {n b : ℕ}
    (hn : gapCapGood X u B n) (h0 : 0 ∈ B) (hb : b ∈ B) :
    outsideCount X u n ≤ LambertDigits.Collision.w X ∧
      outsideCount X u (n+b) ≤ LambertDigits.Collision.w X := by
  exact ⟨by simpa only [Nat.add_zero] using hn 0 h0,hn b hb⟩

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the existing
arithmetic prime-factor exponential moment bounds the actual finite union
over the required gaps, with its cardinality counted exactly once. -/
theorem gapCapBadCardLe (X u : ℝ) (B S : Finset ℕ) (V : ℕ)
    (hS : ∀ n ∈ S, ∀ b ∈ B, 1 ≤ n+b ∧ n+b ≤ V)
    {z : ℝ} (hz1 : 1 < z) (hz2 : z < 2) :
    ((gapCapBadSet X u B S).card : ℝ) ≤
      (B.card : ℝ)*z^(-(LambertDigits.Collision.w X : ℝ))*(V : ℝ)*
        exp ((z-1)*∑ p ∈ V.primesLE.filter (fun p => p ∈ outsidePrimes X u),
          (p : ℝ)⁻¹+momentError z) := by
  have hh := weighted_shifted_distinct_tail_le (outsidePrimes X u) S
    B (fun _ => (1 : ℝ)) V (β := 1) (B := (LambertDigits.Collision.w X : ℝ))
    (by norm_num) (by intro n hn; constructor <;> norm_num) hS hz1 hz2
  simp only [one_mul] at hh
  refine le_trans ?_ hh
  rw [gapCapBadSet,Finset.card_filter]
  simp only [Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  apply sum_le_sum
  intro n hn
  by_cases hg : gapCapGood X u B n
  · have hevent : ¬∃ b ∈ B, (LambertDigits.Collision.w X : ℝ) <
        (((n+b).primeFactors.filter (fun p => p ∈ outsidePrimes X u)).card : ℝ) := by
      rintro ⟨b,hb,hlt⟩
      have hle : (((n+b).primeFactors.filter
          (fun p => p ∈ outsidePrimes X u)).card : ℝ) ≤ (LambertDigits.Collision.w X : ℝ) := by
        exact_mod_cast hg b hb
      exact not_lt_of_ge hle hlt
    simp only [hg,not_true_eq_false,ite_false,hevent,le_refl]
  · have hevent : ∃ b ∈ B, (LambertDigits.Collision.w X : ℝ) <
        (((n+b).primeFactors.filter (fun p => p ∈ outsidePrimes X u)).card : ℝ) := by
      simpa only [gapCapGood,outsideCount,not_forall,not_le,Nat.cast_lt,exists_prop] using hg
    simp only [hg,not_false_eq_true,ite_true,hevent,le_refl]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the same
finite cap has the true normalized source bound whenever every required
gap is at most the inner scale. -/
theorem gapCapFailureMomentLe {X u : ℝ} (hu : 1 ≤ u) (B : Finset ℕ)
    (hB : ∀ b ∈ B, (b : ℝ) ≤ u) {z : ℝ} (hz1 : 1 < z) (hz2 : z < 2) :
    gapCapFailure X u B ≤ 3*(B.card : ℝ)*z^(-(LambertDigits.Collision.w X : ℝ))*
      exp ((z-1)*outsidePrimeSum X u+momentError z) := by
  have hu0 : 0 < u := by linarith
  have hs : ∀ n ∈ sample u, ∀ b ∈ B, 1 ≤ n+b ∧ n+b ≤ ⌊3*u⌋₊ := by
    intro n hn b hb
    have hnn := mem_Ioc.mp hn
    refine ⟨by omega,?_⟩
    apply (Nat.le_floor_iff (by positivity : 0 ≤ 3*u)).mpr
    have hnu : (n : ℝ) ≤ 2*u :=
      (by exact_mod_cast hnn.2 : (n : ℝ) ≤ ⌊2*u⌋₊).trans (Nat.floor_le (by positivity))
    have hbu := hB b hb
    push_cast
    linarith
  have hh := gapCapBadCardLe X u B (sample u) ⌊3*u⌋₊ hs hz1 hz2
  have hfloor : (⌊3*u⌋₊ : ℝ) ≤ 3*u := Nat.floor_le (by positivity)
  calc
    gapCapFailure X u B ≤
        ((B.card : ℝ)*z^(-(LambertDigits.Collision.w X : ℝ))*(⌊3*u⌋₊ : ℝ)*
          exp ((z-1)*outsidePrimeSum X u+momentError z))/u :=
      div_le_div_of_nonneg_right hh hu0.le
    _ ≤ ((B.card : ℝ)*z^(-(LambertDigits.Collision.w X : ℝ))*(3*u)*
          exp ((z-1)*outsidePrimeSum X u+momentError z))/u := by gcongr
    _ = _ := by field_simp

end LambertDigits.Additive

#print axioms LambertDigits.Additive.gapCapFailureMomentLe
