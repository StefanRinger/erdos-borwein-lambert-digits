import LambertDigits.Additive.PhaseNonvalueCounts
import LambertDigits.Additive.TruncationResidueDensity
import LambertDigits.Resonance.Natural.HittingLaws

/-! # Genuine phase atom counts and removal of the fixed prime-power cuts -/
noncomputable section
open Filter Finset LambertDigits.Arithmetic.Model LambertDigits.Additive.Model
open scoped Classical BigOperators Topology
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)),
the actual multiplicity atom in a fixed output phase on a real dyadic interval. -/
def phaseDyadicAtomCount (w : ℕ → ℕ) (g : ℕ) (b : Fin g) (v : ℕ) (Y : ℝ) : ℕ :=
  ((Ioc ⌊Y⌋₊ ⌊2*Y⌋₊).filter (fun m => m%g=b.val ∧ H w m=v)).card

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)),
the same original multiplicity atom under positive-prefix sampling. -/
def phasePrefixAtomCount (w : ℕ → ℕ) (g : ℕ) (b : Fin g) (v : ℕ) (X : ℝ) : ℕ :=
  prefixCount (fun m => m%g=b.val ∧ H w m=v) X

/-- The literal Poisson mass at a nonnegative integer, with a real rate. -/
def poissonAtomValue (rate : ℝ) (v : ℕ) : ℝ :=
  Real.exp (-rate)*rate^v/(Nat.factorial v : ℝ)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)),
the stated phase rate uses the natural residue density of the same shift. -/
def phasePoissonAtom (w : ℕ → ℕ) (g : ℕ) (b : Fin g) (v : ℕ) : ℝ :=
  poissonAtomValue ((g : ℝ)*shiftResidueDensity w g b) v

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)),
the phase atom probability is continuous also at rate zero. -/
theorem poissonAtomValueContinuous (v : ℕ) : Continuous (fun rate => poissonAtomValue rate v) := by
  unfold poissonAtomValue
  fun_prop

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)),
the literal conditional Poisson masses converge when the original
prime-preserving residue approximations converge. -/
theorem phasePoissonAtomTruncationTendsto {w : ℕ → ℕ} (hw : additive w)
    {g : ℕ} (hg : 0<g) (hs : Summable (primeResidueErrorWeight w g))
    (b : Fin g) (v : ℕ) :
    Tendsto (fun P : ℕ => phasePoissonAtom (primePreservingTruncation w P (2*P)) g b v)
      atTop (𝓝 (phasePoissonAtom w g b v)) :=
  (poissonAtomValueContinuous v).continuousAt.tendsto.comp
    ((truncationResidueDensityTendsto hw hg hs b).const_mul (g : ℝ))

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)),
the two-sided phase atom count error is charged to the actual disagreeing
fibres, hence to at most twice the wild source count. -/
theorem phaseAtomTransferOfAgreement (w f : ℕ → ℕ) (P k : ℕ)
    (hagree : ∀ n : ℕ, n≠0 → ¬Wild P k n → w n=f n)
    (g : ℕ) (b : Fin g) (v : ℕ) {Y : ℝ} (hY : 0≤Y) :
    |(phaseDyadicAtomCount w g b v Y : ℝ)-phaseDyadicAtomCount f g b v Y| ≤
      4*Y*Delta P k := by
  let A := Ioc ⌊Y⌋₊ ⌊2*Y⌋₊
  have hone (m : ℕ) :
      |(if m%g=b.val ∧ H w m=v then (1 : ℝ) else 0)-
        (if m%g=b.val ∧ H f m=v then (1 : ℝ) else 0)| ≤
      if H w m≠H f m then (1 : ℝ) else 0 := by
    by_cases h : H w m=H f m
    · simp [h]
    · simp only [h,ne_eq,not_false_eq_true,ite_true]
      split_ifs <;> norm_num
  have hsum : (∑ m∈A, if H w m≠H f m then (1 : ℝ) else 0) ≤
      (prefixCount (fun m => H w m≠H f m) (2*Y) : ℝ) := by
    have hsub : A.filter (fun m => H w m≠H f m) ⊆
        (Icc 1 ⌊2*Y⌋₊).filter (fun m => H w m≠H f m) := by
      intro m hm
      have hh := mem_filter.mp hm
      have hmA := mem_Ioc.mp hh.1
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hmA.2⟩,hh.2⟩
    rw [sum_boole]
    unfold prefixCount
    exact_mod_cast card_le_card hsub
  have hbad := H_disagreement_prefix_le w f P k hagree (x := 2*Y) (by positivity)
  have hcounts (u : ℕ → ℕ) : (phaseDyadicAtomCount u g b v Y : ℝ)=
      ∑ m∈A, if m%g=b.val ∧ H u m=v then (1 : ℝ) else 0 := by
    simp only [phaseDyadicAtomCount,A,card_filter,Nat.cast_sum,Nat.cast_ite,
      Nat.cast_one,Nat.cast_zero]
  rw [hcounts w,hcounts f,←sum_sub_distrib]
  calc
    _ ≤ ∑ m∈A, |(if m%g=b.val ∧ H w m=v then (1 : ℝ) else 0)-
        (if m%g=b.val ∧ H f m=v then (1 : ℝ) else 0)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ m∈A, if H w m≠H f m then (1 : ℝ) else 0 := sum_le_sum (fun m _ => hone m)
    _ ≤ (prefixCount (fun m => H w m≠H f m) (2*Y) : ℝ) := hsum
    _ ≤ _ := by linarith

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)),
the actual g/Y-normalized phase atom changes by at most 4g times the
fixed wild-source error, uniformly in the chosen multiplicity. -/
theorem primePreservingPhaseAtomTransfer {w : ℕ → ℕ} (hw : additive w)
    (P k g : ℕ) (b : Fin g) (v : ℕ) {Y : ℝ} (hY : 0<Y) :
    |(g : ℝ)/Y*(phaseDyadicAtomCount w g b v Y : ℝ)-
      (g : ℝ)/Y*(phaseDyadicAtomCount (primePreservingTruncation w P k) g b v Y : ℝ)| ≤
      4*(g : ℝ)*Delta P k := by
  have h := phaseAtomTransferOfAgreement w (primePreservingTruncation w P k) P k
    (fun n hn hgood => primePreservingTruncationAgrees hw P k hn hgood) g b v hY.le
  rw [←mul_sub,abs_mul,abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hY.le)]
  calc
    _ ≤ (g : ℝ)/Y*(4*Y*Delta P k) :=
      mul_le_mul_of_nonneg_left h (div_nonneg (Nat.cast_nonneg _) hY.le)
    _ = _ := by field_simp

end LambertDigits.Additive
#print axioms LambertDigits.Additive.primePreservingPhaseAtomTransfer
#print axioms LambertDigits.Additive.phasePoissonAtomTruncationTendsto
