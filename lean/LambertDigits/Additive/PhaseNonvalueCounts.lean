import LambertDigits.Additive.PhaseOutputPositions
import LambertDigits.Additive.PrimePreservingTransfer
import LambertDigits.Additive.Model.TameRecovery
import LambertDigits.Arithmetic.Model.Globalization

/-! # Literal phase nonvalue counts and removal of the fixed truncation

These are counts of the original arithmetic fibres on every real dyadic
scale.  The phase restriction costs no extra wild-source error.
-/
noncomputable section
open Filter Finset Real LambertDigits.Arithmetic.Model LambertDigits.Additive.Model
open scoped Classical BigOperators Topology
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the actual
nonvalue count in one residue class on a real dyadic interval. -/
def phaseDyadicVoidCount (w : ℕ → ℕ) (g : ℕ) (b : Fin g) (Y : ℝ) : ℕ :=
  ((Ioc ⌊Y⌋₊ ⌊2*Y⌋₊).filter (fun m => m % g = b.val ∧ H w m = 0)).card

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the actual
prefix count in one residue class. -/
def phasePrefixVoidCount (w : ℕ → ℕ) (g : ℕ) (b : Fin g) (X : ℝ) : ℕ :=
  prefixCount (fun m => m % g = b.val ∧ H w m = 0) X

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), exact
identification of the phase output test with the arithmetic count. -/
theorem phaseVoidDyadicMean (w : ℕ → ℕ) (g : ℕ) (b : Fin g) (Y : ℝ) :
    dyadicMean (phaseOutputTest (LambertDigits.Additive.Model.TameModel.emptyIndicator w) g b) Y =
      (phaseDyadicVoidCount w g b Y : ℝ) / Y := by
  simp [dyadicMean, intervalSum, phaseOutputTest, LambertDigits.Additive.Model.TameModel.emptyIndicator,
    phaseDyadicVoidCount, Finset.sum_ite, Finset.filter_filter, and_comm]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), restricting
to a target phase does not enlarge the bad-source transfer loss. -/
theorem phaseVoidTransferOfAgreement (w f : ℕ → ℕ) (P k : ℕ)
    (hagree : ∀ n : ℕ, n ≠ 0 → ¬ Wild P k n → w n = f n)
    (g : ℕ) (b : Fin g) {Y : ℝ} (hY : 1 ≤ Y) :
    (phaseDyadicVoidCount f g b Y : ℝ) - 2*Y*Delta P k ≤
      (phaseDyadicVoidCount w g b Y : ℝ) := by
  let s := (Ioc ⌊Y⌋₊ ⌊2*Y⌋₊).filter (fun m => m % g = b.val)
  have hfinite := void_count_le_add_bad_count w f (Wild P k) hagree
    ⌊2*Y⌋₊ s (fun m hm => (mem_Ioc.mp (mem_filter.mp hm).1).2)
  have hcount (f : ℕ → ℕ) :
      (s.filter (fun m => H f m = 0)).card = phaseDyadicVoidCount f g b Y := by
    simp only [s, phaseDyadicVoidCount, filter_filter]
  rw [hcount f, hcount w] at hfinite
  have hreal : (phaseDyadicVoidCount f g b Y : ℝ) ≤
      (phaseDyadicVoidCount w g b Y : ℝ) +
      (prefixCount (Wild P k) (2*Y) : ℝ) := by
    exact_mod_cast hfinite
  have hbad := wild_prefix_count_le P k (x := 2*Y) (by linarith)
  linarith

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the true
prime-preserving truncation transfers each phase nonvalue count. -/
theorem primePreservingPhaseVoidTransfer {w : ℕ → ℕ} (hw : additive w)
    (P k g : ℕ) (b : Fin g) {Y : ℝ} (hY : 1 ≤ Y) :
    (phaseDyadicVoidCount (primePreservingTruncation w P k) g b Y : ℝ) -
      2*Y*Delta P k ≤ (phaseDyadicVoidCount w g b Y : ℝ) :=
  phaseVoidTransferOfAgreement w (primePreservingTruncation w P k) P k
    (fun n hn hgood => primePreservingTruncationAgrees hw P k hn hgood) g b hY

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), exact
partition of the phase prefix by one genuine dyadic interval. -/
theorem phaseVoidPrefixPartition (w : ℕ → ℕ) (g : ℕ) (b : Fin g)
    {Y : ℝ} (hY : 0 ≤ Y) :
    phasePrefixVoidCount w g b Y + phaseDyadicVoidCount w g b Y =
      phasePrefixVoidCount w g b (2*Y) := by
  have he : phaseDyadicVoidCount w g b Y =
      dyadicCount (fun m => m % g = b.val ∧ H w m = 0) Y := by
    unfold phaseDyadicVoidCount dyadicCount
    congr 1
    ext m
    simp
  unfold phasePrefixVoidCount
  rw [he]
  exact prefixCount_add_dyadicCount (fun m => m % g = b.val ∧ H w m = 0) Y hY

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), every-real-
scale dyadic lower bounds imply the literal natural lower bound in the
same phase, with no density-existence assumption. -/
theorem phaseVoidPrefixLowerOfDyadic (w : ℕ → ℕ) (g : ℕ) (b : Fin g) (d : ℝ)
    (hlocal : ∀ ε : ℝ, 0 < ε → ∃ Y₀ : ℝ, 1 ≤ Y₀ ∧
      ∀ Y : ℝ, Y₀ ≤ Y → (d-ε)*Y ≤ (phaseDyadicVoidCount w g b Y : ℝ)) :
    ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℝ, 1 ≤ X₀ ∧
      ∀ X : ℝ, X₀ ≤ X → (d-ε)*X ≤ (phasePrefixVoidCount w g b X : ℝ) := by
  apply global_lower_of_dyadic_increment (fun X => (phasePrefixVoidCount w g b X : ℝ)) d
    (fun X => Nat.cast_nonneg _)
  intro ε hε
  obtain ⟨Y₀, hY₀, h⟩ := hlocal ε hε
  refine ⟨Y₀, hY₀, fun Y hY => ?_⟩
  have hp : (phasePrefixVoidCount w g b Y : ℝ) +
      (phaseDyadicVoidCount w g b Y : ℝ) =
      (phasePrefixVoidCount w g b (2*Y) : ℝ) := by
    exact_mod_cast phaseVoidPrefixPartition w g b (show 0 ≤ Y by linarith)
  have hh := h Y hY
  linarith

end LambertDigits.Additive
#print axioms LambertDigits.Additive.phaseVoidDyadicMean
#print axioms LambertDigits.Additive.primePreservingPhaseVoidTransfer
#print axioms LambertDigits.Additive.phaseVoidPrefixLowerOfDyadic
