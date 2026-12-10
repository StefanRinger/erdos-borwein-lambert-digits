import LambertDigits.Additive.UnfilteredCollisionExpectation

/-! # The unfiltered phase pairs are bounded by actual dyadic source collisions -/
noncomputable section
open Finset LambertDigits.Arithmetic.Model LambertDigits.Additive.Model LambertDigits.Arithmetic.Model.ModelImport LambertDigits.Sieve.PrimeClasses
open scoped Classical BigOperators
namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)),
the actual ordered source-pair count is twice the original oriented count. -/
theorem orderedSourcePairCardEqTwice (f : ℕ → ℕ) (S : Finset ℕ) :
    (orderedSourcePairs f S).card=2*(plusPairsF f S).card :=
  ordered_collision_f_card_finset f S

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)),
the unchanged AP source law transfers literal ordered word pairs to
the actual C_f dyadic source statistics, with their proved endpoint error. -/
theorem sampleSourcePairSumLeCollisions {f : ℕ → ℕ} (hf : additive f) {Csmall : ℕ}
    (hbound : ∀ p v : ℕ, p.Prime → 1≤v → f (p^v)≤Csmall*v)
    {N : ℝ} {Q : ℕ} (hQ : 0<Q) (hN : 4*(Q : ℝ)≤N)
    (ds : Finset ℕ) (hpos : ∀ d∈ds, 0<d) (L : ℕ) :
    samplesMean N Q (fun n =>
      ∑ d∈ds, ((orderedSourcePairs f (Ioc (coverIndex d n) (coverIndex d n+L))).card : ℝ)) ≤
      2*(L : ℝ)*(1+4*Q/N)*∑ d∈ds,
        (C_f f (N/d)+TameModel.collisionBoundary_f Csmall (N/d) L) := by
  rw [←sum_point_mass_mul hQ]
  simp_rw [orderedSourcePairCardEqTwice,Nat.cast_mul,Nat.cast_ofNat]
  calc
    _ = 2*∑ d∈ds, ∑ n∈sample N, pointMass N Q n*
        intervalCollisionCount_f f (coverIndex d n) (coverIndex d n+L) := by
      simp only [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro d hd
      apply sum_congr rfl
      intro n hn
      unfold intervalCollisionCount_f
      ring
    _ ≤ 2*∑ d∈ds, (L : ℝ)*(1+4*Q/N)*
        (C_f f (N/d)+TameModel.collisionBoundary_f Csmall (N/d) L) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact sum_le_sum (fun d hd => sample_window_collision_f_le hf hbound hQ hN (hpos d hd) L)
    _ = _ := by rw [←mul_sum]; ring

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)),
the sum of all actual phase second factorial moments is controlled by
the true source collision means, the source boundary and one common
coupling exception.  No phasewise collision law is assumed. -/
theorem coloredFieldPairSumLeCollisions {f : ℕ → ℕ} (hf : additive f)
    (C cap Q cutoff Csmall : ℕ) (upper : ℝ) (ds T primes : Finset ℕ)
    (hC : ∀ p∈primes, f p≤C)
    (hbound : ∀ p v : ℕ, p.Prime → 1≤v → f (p^v)≤Csmall*v)
    (x₀ ell L : ℕ) (hQ : 0<Q) {g : ℕ} (hg : 0<g)
    (hx : x₀≤ell) (hphase : g∣ell-x₀)
    (read : Fin Q → ℕ → Prop) {N ξ : ℝ}
    (K : ∀ a : Fin Q, ColorModelCoupling N ξ Q T primes (valueColor f C primes hC) a)
    (E : ℕ → Prop) (hN : 4*(Q : ℝ)≤N)
    (hpos : ∀ d∈ds, 0<d) (hdQ : ∀ d∈ds, d∣Q)
    (honly : ∀ p : ℕ, p.Prime → p∣Q → p≤cutoff)
    (hupper : (cutoff : ℝ)≤upper)
    (hwindow : ∀ p : ℕ, p∈primes ↔ p.Prime ∧ cutoff<p ∧ (p : ℝ)≤upper ∧ f p≠0)
    (hgood : ∀ n : ℕ, ¬E n → ∀ t : Offset T,
      coloredArithmeticGood f C cap Q cutoff upper n t.val) :
    (∑ b : Fin g,
      (coloredPhaseField f C cap upper ds T primes hC x₀ ell L Q hQ hg hx hphase b K read).Ptwo) ≤
      2*(L : ℝ)*(1+4*Q/N)*
        (∑ d∈ds, (C_f f (N/d)+TameModel.collisionBoundary_f Csmall (N/d) L))+
      (g : ℝ)*L*(ds.card*L)*
        (samplesMean N Q (fun n => if E n then (1 : ℝ) else 0)+4/ξ^4) :=
  (coloredFieldPairSumLeSources hf C cap Q cutoff upper ds T primes hC x₀ ell L
    hQ hg hx hphase read K E hpos hdQ honly hupper hwindow hgood).trans
      (add_le_add (sampleSourcePairSumLeCollisions hf hbound hQ hN ds hpos L) le_rfl)

end LambertDigits.Additive
#print axioms LambertDigits.Additive.sampleSourcePairSumLeCollisions
#print axioms LambertDigits.Additive.coloredFieldPairSumLeCollisions
