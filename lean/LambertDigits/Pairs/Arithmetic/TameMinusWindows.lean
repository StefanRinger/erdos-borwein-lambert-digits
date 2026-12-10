import LambertDigits.Pairs.Arithmetic.TameMinusSelection
import LambertDigits.Pairs.Arithmetic.TameMinusSignedExcess
import LambertDigits.Pairs.Arithmetic.CountingVectorSelection
import LambertDigits.Pairs.Arithmetic.CountingWindowCharacteristic
import LambertDigits.Pairs.Arithmetic.SignedSourceWindows
import LambertDigits.Pairs.Arithmetic.UnmarkedNaturalLaws

/-! # Original tame-minus Poisson windows on the prescribed scales -/

noncomputable section
open Finset Filter LambertDigits.Arithmetic.Model LambertDigits.Poisson.Hits
open scoped BigOperators Topology Classical NNReal
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Pairs.Arithmetic
open LambertDigits.NumberFields.Galois LambertDigits.NumberFields.Galois.PartiallyActiveUWindowTransfer

variable (f : ℕ → ℕ) (hf : LambertDigits.Additive.Model.Class f) (C : ℕ) (hC1 : 1 ≤ C)
  (hC : ∀ p v : ℕ, p.Prime → 1 ≤ v → f (p^v) ≤ C*v)

/-- Paper: prop:arith-interface (Proposition 3.3(ii)), the actual
selected marked phase mean is exactly the original unmarked minus mean. -/
theorem tameMinusSelectedMean (H : ℕ) (theta : Fin H → ℝ) (Y : ℝ) :
    centeredMarkedPhaseMean (tamePureData f hf C hC1 hC) 1 1 H 0
      (Function.extend (tameMinusSelection H) theta (fun _ => 0)) Y =
    LambertDigits.Digits.Laws.scaleMean (fun m => windowVectorTest theta
      (fun j => additiveMinusCount f (m+(j.val+1)))) Y := by
  have htest : centeredMarkedTest (tamePureData f hf C hC1 hC) 1 1 H
      (Function.extend (tameMinusSelection H) theta (fun _ => 0)) =
      fun m => windowVectorTest theta (fun j => additiveMinusCount f (m+(j.val+1))) := by
    funext m
    unfold centeredMarkedTest
    rw [selectedVectorTest]
    congr 1
    funext j
    exact tameMinusSelectedCount f hf C hC1 hC H m j
  simp only [centeredMarkedPhaseMean,htest,LambertDigits.Digits.Laws.scaleMean]
  simp [LambertDigits.Binary.phasePeriod,LambertDigits.Binary.phasePositions,Nat.mod_one,div_eq_mul_inv,mul_comm]

/-- Paper: prop:arith-interface (Proposition 3.3(ii)), the actual
selected marked Poisson characteristic function is Pois(1) to each power. -/
theorem tameMinusSelectedPoisson (H : ℕ) (theta : Fin H → ℝ) :
    poissonVectorCF (centeredMarkedRates (tamePureData f hf C hC1 hC) 1 1 H 0)
      (Function.extend (tameMinusSelection H) theta (fun _ => 0)) =
      LambertDigits.Digits.Laws.poissonMinus H theta := by
  rw [selectedPoissonCF]
  have hr : (fun j => centeredMarkedRates (tamePureData f hf C hC1 hC)
      1 1 H 0 (tameMinusSelection H j)) = fun _ => (1 : ℝ≥0) := by
    funext j
    exact tameMinusSelectedRate f hf C hC1 hC H 0 j
  rw [hr,poisson_vector_cf_one]

include hf C hC1 hC

/-- Paper: prop:arith-interface (Proposition 3.3(ii)), final paragraph.
Every actual joint characteristic window of the original integer minus
map converges on the unchanged filter under its actual positive excess. -/
theorem tameMinusCharacteristicOfExcess {l : Filter ℝ} (hl : l ≤ atTop)
    (hex : Tendsto (additiveMinusExcess f) l (𝓝 0))
    (H : ℕ) (hH : 0 < H) (theta : Fin H → ℝ) :
    Tendsto (LambertDigits.Digits.Laws.scaleMean (fun m => windowVectorTest theta
      (fun j => additiveMinusCount f (m+(j.val+1))))) l
      (𝓝 (LambertDigits.Digits.Laws.poissonMinus H theta)) := by
  have hd : Tendsto ((tamePureData f hf C hC1 hC).paperExcess 1 1) l (𝓝 0) := by
    rw [tamePureExcess f hf C hC1 hC 1 le_rfl]
    exact hex
  have hp := centeredPhaseCharacteristic (tamePureData f hf C hC1 hC)
    1 1 H (by norm_num) (by norm_num) hH hl hd ⟨0,by decide⟩
    (Function.extend (tameMinusSelection H) theta (fun _ => 0))
  rw [tameMinusSelectedPoisson] at hp
  exact hp.congr (fun Y => tameMinusSelectedMean f hf C hC1 hC H theta Y)

/-- Paper: prop:arith-interface (Proposition 3.3(ii)), final paragraph.
The weaker signed mean limsup hypothesis also gives all actual minus
window characteristics on the same original filter of scales. -/
theorem tameMinusCharacteristicOfSignedUpper {l : Filter ℝ} (hl : l ≤ atTop)
    (hu : limsup (fun Y : ℝ => (tameMinusSignedExcess f Y : EReal)) l ≤ 0)
    (H : ℕ) (hH : 0 < H) (theta : Fin H → ℝ) :
    Tendsto (LambertDigits.Digits.Laws.scaleMean (fun m => windowVectorTest theta
      (fun j => additiveMinusCount f (m+(j.val+1))))) l
      (𝓝 (LambertDigits.Digits.Laws.poissonMinus H theta)) := by
  let d := tamePureData f hf C hC1 hC
  have hd : limsup (fun Y : ℝ => (signedPaperExcess d 1 1 Y : EReal)) l ≤ 0 := by
    simpa only [d,tamePureSignedExcess f hf C hC1 hC 1 le_rfl] using hu
  obtain ⟨C₀,hC₀⟩ := exists_nat_ge ((d.initialExponent:ℝ)+d.C)
  let C₁ := max C₀ 2
  have hC₁ : (d.initialExponent:ℝ)+d.C ≤ C₁ :=
    hC₀.trans (by exact_mod_cast le_max_left C₀ 2)
  have hs := jointSourceWindowsOfSignedMeanUpper d (r:=1) (by norm_num)
    C₁ 1 (by norm_num) hC₁ (by exact le_max_right _ _)
    hl hd (2*(1*H)) (by omega)
    (fun _ => Function.extend (tameMinusSelection H) theta (fun _ => 0))
  have hp := centeredPhaseCharacteristicOfSource d 1 C₁ 1 H
    (by norm_num) hH hl
    (Function.extend (tameMinusSelection H) theta (fun _ => 0)) hs ⟨0,by decide⟩
  change Tendsto (centeredMarkedPhaseMean (tamePureData f hf C hC1 hC) 1 1 H 0
    (Function.extend (tameMinusSelection H) theta (fun _ => 0))) l
    (𝓝 (poissonVectorCF (centeredMarkedRates (tamePureData f hf C hC1 hC) 1 1 H 0)
      (Function.extend (tameMinusSelection H) theta (fun _ => 0)))) at hp
  rw [tameMinusSelectedPoisson] at hp
  exact hp.congr (fun Y => tameMinusSelectedMean f hf C hC1 hC H theta Y)

end LambertDigits.Pairs.Arithmetic

#print axioms LambertDigits.Pairs.Arithmetic.tameMinusCharacteristicOfExcess
#print axioms LambertDigits.Pairs.Arithmetic.tameMinusCharacteristicOfSignedUpper
