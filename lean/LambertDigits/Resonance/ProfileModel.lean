import LambertDigits.MultiValue.Model.Exponential.Model

/-! # Count-dependent reading of a multicolour Poisson model -/

noncomputable section
open Filter Finset
open scoped Classical Topology BigOperators

namespace LambertDigits.Resonance.Lattice
open LambertDigits.MultiValue.Model
open LambertDigits.MultiValue.Model.Exponential
open LambertDigits.Digits.Foundation.EntropyTransfer
open LambertDigits.Digits.Foundation.Resonant

variable {rank : ℕ} {a : Fin rank → ℕ} {d : MultiValueData a}
variable (C : ModelData d)

/-- A site reads its class counts and the same finite remainder as the multiplicative model. -/
abbrev SiteFunction :=
  ∀ Y s, C.Remainder Y s → C.Dilation Y → ↥(Ioc 0 (C.J Y)) → (Fin rank → ℕ) → ℝ

variable (F : SiteFunction C)

def modelSum (B Y s : ℕ) (w : C.Remainder Y s) (x : C.Source Y)
    (r : C.Dilation Y) : ℝ :=
  ∑ j : ↥(Ioc 0 (C.J Y)),
    F Y s w r j (fun b => x (C.site Y s r j, b)) / (B : ℝ) ^ (j : ℕ)

def modelCode {B : ℕ} (hB : 0 < B) (Y s : ℕ)
    (w : C.Remainder Y s) (x : C.Source Y) : JointWordAlphabet B (C.L Y) (C.D Y) :=
  fun r => wordCodeFin hB (C.L Y) (modelSum C F B Y s w x r)

/-- Exact arithmetic readout before digit coding. -/
def Reads (u : ℕ → ℤ) : Prop :=
  ∀ᶠ Y in atTop, ∀ s ∈ range (C.Q Y), ∀ n ∈ apClass (C.scale Y) (C.Q Y) s,
    ∀ r : C.Dilation Y, ∀ j : ↥(Ioc 0 (C.J Y)),
      (u (ceilIndex (r : ℕ) n + (j : ℕ)) : ℝ) =
        F Y s (C.remainder Y s n) r j (fun b => C.counts Y n (C.site Y s r j, b))

/-- Marginal atom bound for the actual pivot counts, with arbitrary site functions. -/
def LocalAtoms {B : ℕ} (hB : 0 < B) : Prop :=
  ∀ᶠ Y in atTop, ∀ s ∈ range (C.Q Y), ∀ w : C.Remainder Y s,
    ∀ c : JointWordAlphabet B (C.L Y) (C.D Y), ∀ e : C.PivotRecord Y,
      weightedEventMass (C.reference Y)
          {x | modelCode C F hB Y s w x = c ∧ C.pivotCounts Y s w x = e} ≤
        weightedEventMass (C.reference Y) {x | C.pivotCounts Y s w x = e} *
          Real.exp (-C.score Y e)

theorem code_eq_actual {B : ℕ} (hB : 0 < B) (u : ℕ → ℤ) (Y s n : ℕ)
    (hread : ∀ r : C.Dilation Y, ∀ j : ↥(Ioc 0 (C.J Y)),
      (u (ceilIndex (r : ℕ) n + (j : ℕ)) : ℝ) =
        F Y s (C.remainder Y s n) r j (fun b => C.counts Y n (C.site Y s r j, b))) :
    truncatedSignedCeilingWord hB u (C.L Y) (C.J Y) (C.D Y) n =
      modelCode C F hB Y s (C.remainder Y s n) (C.counts Y n) := by
  funext r
  unfold truncatedSignedCeilingWord modelCode
  congr 1
  unfold signedTruncatedSeriesTail modelSum
  rw [← Finset.sum_coe_sort]
  exact sum_congr rfl (fun j _ => by rw [hread r j])

end LambertDigits.Resonance.Lattice
