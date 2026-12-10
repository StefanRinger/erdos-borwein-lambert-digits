import LambertDigits.Additive.ConstantPrimeResidueDensity
import LambertDigits.Additive.FinitePhaseAutocorrelation

/-! # The literal finite phase map for the actual constant-prime truncation -/
noncomputable section
open Filter Finset Real LambertDigits.Arithmetic.Model LambertDigits.Additive.Model LambertDigits.Collision
open scoped Classical Topology BigOperators
namespace LambertDigits.Additive
set_option backward.isDefEq.respectTransparency false

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the exact periodic source-image phase as a map between its two genuine finite residue alphabets. -/
def constantPrimeFinitePhase (w : ℕ → ℕ) {c : ℕ} (hc : 0 < c) (P k : ℕ)
    (a : ZMod (LambertDigits.Binary.typeModulus c P k)) : Fin c :=
  ⟨constantPrimeResidue w c P k a.val,constantPrimeResidueLt w hc P k a.val⟩

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the finite map is exactly the original explicit periodic phase on every natural residue representative. -/
theorem constantPrimeFinitePhaseNatVal (w : ℕ → ℕ) {c : ℕ} (hc : 0 < c) (P k n : ℕ) :
    (constantPrimeFinitePhase w hc P k (n : ZMod (LambertDigits.Binary.typeModulus c P k))).val =
      constantPrimeResidue w c P k n := by
  change constantPrimeResidue w c P k (n : ZMod (LambertDigits.Binary.typeModulus c P k)).val = _
  rw [ZMod.val_natCast]
  exact constantPrimeResidueModEq w c P k _ _ (by simp [Nat.ModEq])

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), each finite phase mass in the genuine periodic autocorrelation is literally the already named natural density of the truncated original shift. -/
theorem constantPrimeFiniteMassEq {w : ℕ → ℕ} {c : ℕ} (hc : 0 < c) (P k : ℕ)
    (hprime : ∀ p : ℕ, p.Prime → w p=c) (b : Fin c) :
    letI : NeZero (LambertDigits.Binary.typeModulus c P k) := ⟨(LambertDigits.Binary.typeModulus_pos hc P k).ne'⟩
    finiteColorMass (constantPrimeFinitePhase w hc P k) b =
      shiftResidueDensity (primePreservingTruncation w P k) c b.val := by
  letI : NeZero (LambertDigits.Binary.typeModulus c P k) := ⟨(LambertDigits.Binary.typeModulus_pos hc P k).ne'⟩
  rw [constantPrimeResidueDensityEq hc P k hprime b]
  unfold finiteColorMass
  rw [sum_zmod_eq_sum_fin]
  have he (a : Fin (LambertDigits.Binary.typeModulus c P k)) :
      constantPrimeFinitePhase w hc P k (a.val : ZMod (LambertDigits.Binary.typeModulus c P k))=b ↔
        constantPrimeResidue w c P k a.val=b.val := by
    rw [←Fin.val_inj,constantPrimeFinitePhaseNatVal]
  simp_rw [he]
  rw [Fin.sum_univ_eq_sum_range (fun n => if constantPrimeResidue w c P k n=b.val then (1 : ℝ) else 0)]
  unfold LambertDigits.Resonance.ZeroBlocks.predicateResidueDensity
  simp only [card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  ring

end LambertDigits.Additive
#print axioms LambertDigits.Additive.constantPrimeFiniteMassEq
