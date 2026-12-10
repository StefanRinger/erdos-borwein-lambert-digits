import LambertDigits.Additive.ConstantPrimePeriodic

/-! # Exact phase densities and collision-defect residues of the constant-prime truncation -/
noncomputable section
open Filter Finset Real LambertDigits.Arithmetic.Model LambertDigits.Additive.Model
open scoped Classical Topology BigOperators
namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the genuine fixed remainder has the explicit finite absolute bound in the integer domain. -/
theorem constantPrimeRemainderAbsLe (w : ℕ → ℕ) {c : ℕ} (hc : 0 < c) (P k n : ℕ) :
    |constantPrimeRemainder w c P k n| ≤ (constantPrimeRemainderBound w c P k : ℤ) := by
  have h : ((constantPrimeRemainder w c P k n).natAbs : ℤ) ≤
      (constantPrimeRemainderBound w c P k : ℤ) := by
    exact_mod_cast constantPrimeRemainderNatAbsLe w hc P k n
  simpa only [Int.natCast_natAbs] using h

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the same genuine finite remainder bound is available for the analytic kernel shift. -/
theorem constantPrimeRemainderRealAbsLe (w : ℕ → ℕ) {c : ℕ} (hc : 0 < c) (P k n : ℕ) :
    |(constantPrimeRemainder w c P k n : ℝ)| ≤ (constantPrimeRemainderBound w c P k : ℝ) := by
  exact_mod_cast constantPrimeRemainderAbsLe w hc P k n

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the true additive pair defect is exactly the omega difference plus the bounded fixed periodic correction difference. -/
theorem constantPrimeDefectEq {w : ℕ → ℕ} (c P k : ℕ)
    (hprime : ∀ p : ℕ, p.Prime → w p=c) {n : ℕ} (hn : 0 < n) (b : ℕ) :
    plusDefectF (primePreservingTruncation w P k) n b =
      (c : ℤ)*((LambertDigits.Arithmetic.Model.omega (n+b) : ℤ)-(LambertDigits.Arithmetic.Model.omega n : ℤ))+
        constantPrimeRemainder w c P k (n+b)-constantPrimeRemainder w c P k n+(b : ℤ) := by
  unfold plusDefectF
  rw [constantPrimeTruncationEq c P k hprime (by omega : 0 < n+b),
    constantPrimeTruncationEq c P k hprime hn]
  ring

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the c-divisibility gate in the exact arc kernel is the equality of the two literal periodic source phases. -/
theorem constantPrimeDefectDivisibleIff {w : ℕ → ℕ} (c P k : ℕ)
    (hprime : ∀ p : ℕ, p.Prime → w p=c) {n : ℕ} (hn : 0 < n) (b : ℕ) :
    (c : ℤ) ∣ plusDefectF (primePreservingTruncation w P k) n b ↔
      constantPrimeResidue w c P k (n+b)=constantPrimeResidue w c P k n := by
  rw [←constantPrimeShiftResidueEq c P k hprime (by omega : 0 < n+b),
    ←constantPrimeShiftResidueEq c P k hprime hn]
  have he : plusDefectF (primePreservingTruncation w P k) n b =
      ((n+b+primePreservingTruncation w P k (n+b) : ℕ) : ℤ)-
        ((n+primePreservingTruncation w P k n : ℕ) : ℤ) := by
    unfold plusDefectF
    push_cast
    ring
  rw [he,←Nat.modEq_iff_dvd]
  exact eq_comm

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the actual positive-prefix phase proportions equal their explicit periodic counterparts at every finite prefix. -/
theorem constantPrimeResidueProportionEq {w : ℕ → ℕ} (c P k : ℕ)
    (hprime : ∀ p : ℕ, p.Prime → w p=c) (b N : ℕ) :
    LambertDigits.Resonance.ZeroBlocks.predicateProportion
      (fun n => (n+primePreservingTruncation w P k n)%c=b) N =
      LambertDigits.Resonance.ZeroBlocks.predicateProportion (fun n => constantPrimeResidue w c P k n=b) N := by
  unfold LambertDigits.Resonance.ZeroBlocks.predicateProportion
  apply congrArg (fun s : Finset ℕ => (s.card : ℝ)/(N : ℝ))
  ext n
  by_cases hn : n ∈ Ioc 0 N
  · simp only [mem_filter,hn,true_and]
    rw [constantPrimeShiftResidueEq c P k hprime (mem_Ioc.mp hn).1]
  · simp only [mem_filter,hn,false_and]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the actual truncated shift phase has the exact finite-period density, without an exceptional-set limit. -/
theorem constantPrimeResidueProportionTendsto {w : ℕ → ℕ} {c : ℕ} (hc : 0 < c) (P k : ℕ)
    (hprime : ∀ p : ℕ, p.Prime → w p=c) (b : ℕ) :
    Tendsto (LambertDigits.Resonance.ZeroBlocks.predicateProportion
      (fun n => (n+primePreservingTruncation w P k n)%c=b)) atTop
      (𝓝 (LambertDigits.Resonance.ZeroBlocks.predicateResidueDensity
        (fun n => constantPrimeResidue w c P k n=b) (LambertDigits.Binary.typeModulus c P k))) := by
  have h := LambertDigits.Resonance.ZeroBlocks.predicateProportion_tendsto_of_periodic
    (fun n => constantPrimeResidue w c P k n=b) (LambertDigits.Binary.typeModulus_pos hc P k)
    (fun n => by rw [constantPrimeResiduePeriodic])
  exact h.congr (fun N => (constantPrimeResidueProportionEq c P k hprime b N).symm)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the already named natural phase density is literally the finite-period density used by the c-arc kernel. -/
theorem constantPrimeResidueDensityEq {w : ℕ → ℕ} {c : ℕ} (hc : 0 < c) (P k : ℕ)
    (hprime : ∀ p : ℕ, p.Prime → w p=c) (b : ℕ) :
    shiftResidueDensity (primePreservingTruncation w P k) c b =
      LambertDigits.Resonance.ZeroBlocks.predicateResidueDensity
        (fun n => constantPrimeResidue w c P k n=b) (LambertDigits.Binary.typeModulus c P k) :=
  (constantPrimeResidueProportionTendsto hc P k hprime b).liminf_eq

end LambertDigits.Additive
#print axioms LambertDigits.Additive.constantPrimeDefectDivisibleIff
#print axioms LambertDigits.Additive.constantPrimeResidueDensityEq
