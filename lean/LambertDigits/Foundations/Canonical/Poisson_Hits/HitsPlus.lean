import LambertDigits.Poisson.Hits.WindowCharacteristic
import LambertDigits.Foundations.Canonical.Poisson_Hits.Assumptions
import LambertDigits.Arithmetic.Model.Foundations

/-! # The optional plus branch: literal full representation counts -/

noncomputable section
open Finset Filter
open scoped BigOperators Topology Classical

namespace LambertDigits.Poisson.Hits

def sourcesPlus (a : ℕ) : Finset ℕ :=
  (Icc 1 a).filter fun n => LambertDigits.Arithmetic.Model.hPlus n = a

@[simp] theorem mem_sourcesPlus {n a : ℕ} :
    n ∈ sourcesPlus a ↔ 1 ≤ n ∧ LambertDigits.Arithmetic.Model.hPlus n = a := by
  simp only [sourcesPlus, mem_filter, mem_Icc]
  constructor
  · exact fun h => ⟨h.1.1, h.2⟩
  · intro h
    exact ⟨⟨h.1, h.2 ▸ LambertDigits.Arithmetic.Model.source_le_height n⟩, h.2⟩

@[simp] theorem card_sourcesPlus (a : ℕ) : (sourcesPlus a).card = LambertDigits.Arithmetic.Model.Hplus a := rfl

def hitPlus (j m : ℕ) : ℕ := LambertDigits.Arithmetic.Model.Hplus (m + j)

def testPlus (R : ℕ) (theta : Fin R → ℝ) (m : ℕ) : ℂ :=
  LambertDigits.Digits.Laws.expI (∑ j : Fin R, theta j * (hitPlus (j.val + 1) m : ℝ))

theorem norm_testPlus (R : ℕ) (theta : Fin R → ℝ) (m : ℕ) :
    ‖testPlus R theta m‖ = 1 := LambertDigits.Digits.Laws.norm_expI _

theorem window_vector_test_hit_plus {R : ℕ} (theta : Fin R → ℝ) (m : ℕ) :
    windowVectorTest theta (fun j => hitPlus (j.val + 1) m) = testPlus R theta m := rfl

def hitsPlusOn (scales : Set ℝ) : Prop :=
  ∀ R : ℕ, 1 ≤ R → ∀ theta : Fin R → ℝ,
    Tendsto (LambertDigits.Digits.Laws.scaleMean (testPlus R theta))
      (atTop ⊓ 𝓟 scales) (𝓝 (LambertDigits.Digits.Laws.poissonMinus R theta))

def hitLawPlusScales : Prop :=
  ∃ scales : Set ℝ, LambertDigits.Digits.Laws.LogFullScaleSet scales ∧ hitsPlusOn scales

#print axioms mem_sourcesPlus
#print axioms norm_testPlus

end LambertDigits.Poisson.Hits
