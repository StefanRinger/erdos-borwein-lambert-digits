import LambertDigits.Pairs.FixedGap.TauNaturalRatio

/-! # Signed binary powers in the literal rational τ ratio -/

noncomputable section
open Filter Finset
open scoped Classical Topology

namespace LambertDigits.Pairs.FixedGap

/-- Paper: cor:single-gap (Corollary 4.7), extraction of every
signed binary shift in a real-valued ratio of positive natural numbers. -/
theorem binaryRealRatio {A B a a' : ℕ} (hA : A ≠ 0) (hB : B ≠ 0)
    (ha : Odd a) (ha' : Odd a') (m : ℤ) :
    (B : ℝ)=(2 : ℝ)^m*(a : ℝ)/(a' : ℝ)*(A : ℝ) ↔
      a'*(ordCompl[2] B)=a*(ordCompl[2] A) ∧
        (B.factorization 2 : ℤ)-(A.factorization 2 : ℤ)=m := by
  have ha'0 : a' ≠ 0 := by intro h; exact Nat.not_odd_zero (h ▸ ha')
  have ha'R : (a' : ℝ) ≠ 0 := by exact_mod_cast ha'0
  cases m with
  | ofNat k =>
    simp only [Int.ofNat_eq_natCast]
    have he : ((B : ℝ)=(2 : ℝ)^(k : ℤ)*(a : ℝ)/(a' : ℝ)*(A : ℝ)) ↔
        a'*B=2^k*a*A := by
      rw [zpow_natCast, div_mul_eq_mul_div, eq_div_iff ha'R]
      norm_cast
      rw [Nat.mul_comm B a']
    rw [he, binaryNaturalRatio hA hB ha ha' k]
    constructor
    · rintro ⟨hu, hv⟩
      exact ⟨hu, by omega⟩
    · rintro ⟨hu, hv⟩
      exact ⟨hu, by omega⟩
  | negSucc k =>
    have hp : (2 : ℝ)^(k+1) ≠ 0 := by positivity
    have he : ((B : ℝ)=(2 : ℝ)^Int.negSucc k*(a : ℝ)/(a' : ℝ)*(A : ℝ)) ↔
        a*A=2^(k+1)*a'*B := by
      rw [zpow_negSucc]
      constructor
      · intro h
        have hr : (a : ℝ)*(A : ℝ)=(2 : ℝ)^(k+1)*(a' : ℝ)*(B : ℝ) := by
          field_simp [ha'R, hp] at h
          nlinarith
        exact_mod_cast hr
      · intro h
        have hr : (a : ℝ)*(A : ℝ)=(2 : ℝ)^(k+1)*(a' : ℝ)*(B : ℝ) := by exact_mod_cast h
        field_simp [ha'R, hp]
        nlinarith
    rw [he, binaryNaturalRatio hB hA ha' ha (k+1)]
    constructor
    · rintro ⟨hu, hv⟩
      exact ⟨hu.symm, by omega⟩
    · rintro ⟨hu, hv⟩
      exact ⟨hu.symm, by omega⟩

/-- Paper: cor:single-gap (Corollary 4.7), the exact pure-data
event is literally τ(n+1)=rτ(n), for every signed binary exponent of r. -/
theorem tauRatioExactEvent {n a a' : ℕ} (hn : n ≠ 0)
    (ha : Odd a) (ha' : Odd a') (m : ℤ) :
    exactEvent tauFactors 1 m (tauOddRatioSet a a') n ↔
      (LambertDigits.Digits.Foundation.BinaryObstruction.tau (n+1) : ℝ)=
        (2 : ℝ)^m*(a : ℝ)/(a' : ℝ)*(LambertDigits.Digits.Foundation.BinaryObstruction.tau n : ℝ) := by
  have hn1 : n+1 ≠ 0 := by omega
  rw [binaryRealRatio (LambertDigits.Digits.Laws.tau_pos hn).ne' (LambertDigits.Digits.Laws.tau_pos hn1).ne' ha ha' m]
  simp only [exactEvent, tauOddRatioSet, Set.mem_setOf_eq, markPair,
    tauUnitMark hn, tauUnitMark hn1, ← Nat.cast_mul, Int.natCast_inj,
    exponentDifference, tauExponent hn, tauExponent hn1,
    LambertDigits.Digits.Laws.vTau, Nat.factorization_def _ Nat.prime_two,
    LambertDigits.Digits.Laws.markU]

end LambertDigits.Pairs.FixedGap

#print axioms LambertDigits.Pairs.FixedGap.binaryRealRatio
#print axioms LambertDigits.Pairs.FixedGap.tauRatioExactEvent
