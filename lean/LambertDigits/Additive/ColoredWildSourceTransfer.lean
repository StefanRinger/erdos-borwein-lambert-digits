import LambertDigits.Additive.ColoredCappedWild
import LambertDigits.Additive.ColoredWildPhaseLists
import LambertDigits.Additive.ColoredPhaseCollisionTransfer

/-! # Wild-filtered model paths land at the original arithmetic source values -/
noncomputable section
open Finset LambertDigits.Arithmetic.Model LambertDigits.Additive.Model LambertDigits.Arithmetic.Model.ModelImport LambertDigits.Sieve.PrimeClasses
open scoped Classical BigOperators
namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), each actual filtered model target is a true original-source target on the common arithmetic and coupling event. -/
theorem coloredWildModelTargetsOriginalSourceSubset {f w : ℕ → ℕ} (hf : additive f)
    (P k : ℕ) (hagree : ∀ n : ℕ, 0 < n → ¬LambertDigits.Binary.badType P k n → w n=f n)
    (C cap Q cutoff : ℕ) (upper : ℝ) (ds T primes : Finset ℕ)
    (x₀ ell L a n g : ℕ) (b : Fin g) (read : ℕ → Prop)
    (z : Offset T × Fin (C+1) → ℕ) (t : Offset T)
    (hQ : Q ≠ 0) (hpos : ∀ d ∈ ds, 0 < d) (hdQ : ∀ d ∈ ds, d ∣ Q)
    (hna : Nat.ModEq Q n a) (hP : P ≤ cutoff)
    (honly : ∀ p : ℕ, p.Prime → p ∣ Q → p ≤ cutoff)
    (hupper : (cutoff : ℝ) ≤ upper)
    (hwindow : ∀ p : ℕ, p ∈ primes ↔ p.Prime ∧ cutoff < p ∧ (p : ℝ) ≤ upper ∧ f p ≠ 0)
    (hgood : coloredArithmeticGood f C cap Q cutoff upper n t.val)
    (hmodel : weightedPrimeCounts f T primes n t=collapseColors C T z t) :
    coloredWildModelPhaseTargets f P k C cap upper ds T x₀ ell L Q a g b read (n,z) t ⊆
      arithmeticPhaseTargets w ds x₀ ell L a n g b (fun _ => True) t.val := by
  intro dx hdx
  rcases dx with ⟨d,x⟩
  obtain ⟨hraw,hgoodsmall⟩ := mem_filter.mp hdx
  have hactual : (d,x) ∈ arithmeticPhaseTargets f ds x₀ ell L a n g b read t.val := by
    rw [arithmeticPhaseTargetsEqModel hf C cap Q cutoff upper ds T primes x₀ ell L a n g b read z t
      hQ hpos hdQ hna honly hupper hwindow hgood hmodel]
    exact hraw
  obtain ⟨_,hcell,j,hj,ht,hland⟩ :=
    (memArithmeticPhaseTargets f ds x₀ ell L a n g b read t.val d x).mp hactual
  have hd := ((memPhaseCells ds x₀ ell a g b d x).mp hcell).1
  have hnwild := nonwildCeilingSourceOfCappedGood hQ (hpos d hd) (mem_Icc.mp hj).1
    (hdQ d hd) hna ht hP hgood.1 hgood.2.1 hgoodsmall
  have hvalue := hagree (coverIndex d n+j) (by have := (mem_Icc.mp hj).1; omega) hnwild
  exact (memArithmeticPhaseTargets w ds x₀ ell L a n g b (fun _ => True) t.val d x).mpr
    ⟨trivial,hcell,j,hj,ht,by rw [hvalue]; exact hland⟩

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the whole true filtered model path is a subpath of original-source arithmetic lists; no false collision transfer across wild sources occurs. -/
theorem coloredWildModelPathOriginalSourceSubset {f w : ℕ → ℕ} (hf : additive f)
    (P k : ℕ) (hagree : ∀ n : ℕ, 0 < n → ¬LambertDigits.Binary.badType P k n → w n=f n)
    (C cap Q cutoff : ℕ) (upper : ℝ) (ds T primes : Finset ℕ)
    (x₀ ell L : ℕ) {g : ℕ} (hg : 0 < g) (hx : x₀ ≤ ell) (hphase : g ∣ ell-x₀)
    (a : ℕ) (b : Fin g) (read : ℕ → Prop) (nz : ℕ × (Offset T × Fin (C+1) → ℕ))
    (hQ : Q ≠ 0) (hpos : ∀ d ∈ ds, 0 < d) (hdQ : ∀ d ∈ ds, d ∣ Q)
    (hna : Nat.ModEq Q nz.1 a) (hP : P ≤ cutoff)
    (honly : ∀ p : ℕ, p.Prime → p ∣ Q → p ≤ cutoff)
    (hupper : (cutoff : ℝ) ≤ upper)
    (hwindow : ∀ p : ℕ, p ∈ primes ↔ p.Prime ∧ cutoff < p ∧ (p : ℝ) ≤ upper ∧ f p ≠ 0)
    (hgood : ∀ t : Offset T, coloredArithmeticGood f C cap Q cutoff upper nz.1 t.val)
    (hmodel : weightedPrimeCounts f T primes nz.1=collapseColors C T nz.2)
    (i : Fin T.card) :
    coloredWildModelPhasePath f P k C cap upper ds T x₀ ell L Q hg hx hphase a b read nz i ⊆
      arithmeticPhasePath w ds T x₀ ell L hg hx hphase a nz.1 b (fun _ => True) i := by
  intro c hc
  apply (memEncodePhaseCells ds x₀ ell hg hx hphase a b _ c).mpr
  exact coloredWildModelTargetsOriginalSourceSubset hf P k hagree C cap Q cutoff upper ds T primes
    x₀ ell L a nz.1 g b read nz.2 (coloredOffsetEquiv T i) hQ hpos hdQ hna hP honly hupper hwindow
    (hgood _) (congrFun hmodel _) ((memEncodePhaseCells ds x₀ ell hg hx hphase a b _ c).mp hc)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the actual all-phase filtered model collision count is bounded by the original ordered arithmetic source pairs on the comparison event. -/
theorem coloredWildModelPairSumLeOriginalSources {f w : ℕ → ℕ} (hf : additive f)
    (P k : ℕ) (hagree : ∀ n : ℕ, 0 < n → ¬LambertDigits.Binary.badType P k n → w n=f n)
    (C cap Q cutoff : ℕ) (upper : ℝ) (ds T primes : Finset ℕ)
    (x₀ ell L : ℕ) {g : ℕ} (hg : 0 < g) (hx : x₀ ≤ ell) (hphase : g ∣ ell-x₀)
    (a : ℕ) (read : ℕ → Prop) (nz : ℕ × (Offset T × Fin (C+1) → ℕ))
    (hQ : Q ≠ 0) (hpos : ∀ d ∈ ds, 0 < d) (hdQ : ∀ d ∈ ds, d ∣ Q)
    (hna : Nat.ModEq Q nz.1 a) (hP : P ≤ cutoff)
    (honly : ∀ p : ℕ, p.Prime → p ∣ Q → p ≤ cutoff)
    (hupper : (cutoff : ℝ) ≤ upper)
    (hwindow : ∀ p : ℕ, p ∈ primes ↔ p.Prime ∧ cutoff < p ∧ (p : ℝ) ≤ upper ∧ f p ≠ 0)
    (hgood : ∀ t : Offset T, coloredArithmeticGood f C cap Q cutoff upper nz.1 t.val)
    (hmodel : weightedPrimeCounts f T primes nz.1=collapseColors C T nz.2) :
    (∑ b : Fin g, pairStatistic
      (coloredWildModelPhasePath f P k C cap upper ds T x₀ ell L Q hg hx hphase a b read nz)) ≤
        ∑ d ∈ ds, ((orderedSourcePairs w (Ioc (coverIndex d nz.1) (coverIndex d nz.1+L))).card : ℝ) :=
  phasePathsPairSumLeSourcePairs w ds T x₀ ell L hg hx hphase a nz.1 hpos _
    (fun b i => coloredWildModelPathOriginalSourceSubset hf P k hagree C cap Q cutoff upper ds T primes
      x₀ ell L hg hx hphase a b read nz hQ hpos hdQ hna hP honly hupper hwindow hgood hmodel i)

end LambertDigits.Additive
#print axioms LambertDigits.Additive.coloredWildModelPathOriginalSourceSubset
#print axioms LambertDigits.Additive.coloredWildModelPairSumLeOriginalSources
