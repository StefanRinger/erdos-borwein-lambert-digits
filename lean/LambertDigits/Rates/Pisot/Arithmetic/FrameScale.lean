import LambertDigits.Rates.Pisot.Arithmetic.Names
import LambertDigits.Rates.Pisot.Arithmetic.PivotRecord
import LambertDigits.Rates.Pisot.Arithmetic.AtomCap

noncomputable section
open LambertDigits.Normality.Divergence LambertDigits.Normality.Divergence.Pisot
open Finset Filter LambertDigits.Resonance.ZeroBlocks LambertDigits.Foundations.Entropy LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer
open scoped Classical BigOperators Topology

namespace LambertDigits.Rates.Pisot.Arithmetic

/-- The literal measurable frame on all natural output scales. -/
def multiplicativeNatFrameworkScale {a q : ℕ} (d : MStarDataDiv a) (padding bottom : ℝ) 
    (A : Matrix (Fin q) (Fin q) ℤ) (β : ℝ) (v : Fin q → ℝ)
    (kernel : ℕ → Fin q → ℝ) (κ : ℝ) (J : ℕ) (hJ : 0 < J) (Y : ℕ) :
    FrameworkScale (CubeTheta q J) where
  D := multiplicativeD d padding Y
  ell := multiplicativeEll d padding Y
  p := multiplicativeMassNat d padding Y
  source := multiplicativeSourceNat d padding Y
  Z := multiplicativeZNat d padding Y
  zStar := multiplicativeZStarNat d padding Y
  W := multiplicativeWNat d padding Y
  restAlphabet := multiplicativeRemainderAlphabet d padding Y
  modelName := multiplicativeModelName d padding A β v kernel J hJ Y
  eta := multiplicativeEtaNat d padding bottom β κ Y
  gain := multiplicativeGainNat d padding bottom β κ Y

/-- The selected frame uses the literal optimized residue sample. -/
theorem natFrameworkScale_source_fields {a q : ℕ} (d : MStarDataDiv a)
    (padding bottom : ℝ) (hpadding : 0 ≤ padding)
    (A : Matrix (Fin q) (Fin q) ℤ) (β : ℝ) (v : Fin q → ℝ)
    (kernel : ℕ → Fin q → ℝ) (κ : ℝ) (J : ℕ) (hJ : 0 < J) :
    ∀ᶠ Y in atTop,
      let S := multiplicativeNatFrameworkScale d padding bottom A β v kernel κ J hJ Y
      (∀ s ω, 0 ≤ S.p s ω) ∧ (∀ s, HasSum (S.p s) 1) ∧
      (∀ s n, imageMass (S.p s) (S.source s) n =
        uniformMass (residueClassesSample (S.N (Y : ℝ)) (frameworkModulus S.D) s) n) ∧
      (∀ s, finiteEntropy (S.p s) (S.zStar s)) ∧
      (∀ s, (∑' ω, if S.Z s ω ≠ S.zStar s ω then S.p s ω else 0) ≤
        4 / multiplicativeLambda d padding Y^4) := by
  filter_upwards [eventually_multiplicative_source_fields d padding hpadding] with Y hY
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro s; exact (hY s).1
  · intro s; exact (hY s).2.1
  · intro s n
    have he :
        (multiplicativeNatFrameworkScale d padding bottom A β v kernel κ J hJ Y).N (Y : ℝ) =
          (multiplicativeN d padding Y : ℝ) := by
      change (multiplicativeD d padding Y : ℝ) * (Y : ℝ) =
        ((multiplicativeD d padding Y * Y : ℕ) : ℝ)
      simp only [Nat.cast_mul]
    rw [he]
    exact congrFun (hY s).2.2.1 n
  · intro s; exact (hY s).2.2.2.1
  · intro s; exact (hY s).2.2.2.2

/-- Every coded finite signed remainder belongs to the actual finite alphabet. -/
theorem natFrameworkScale_remainder_mem {a q : ℕ} (d : MStarDataDiv a)
    (padding bottom : ℝ) (A : Matrix (Fin q) (Fin q) ℤ) (β : ℝ) (v : Fin q → ℝ)
    (kernel : ℕ → Fin q → ℝ) (κ : ℝ) (J : ℕ) (hJ : 0 < J) (Y : ℕ) :
    let S := multiplicativeNatFrameworkScale d padding bottom A β v kernel κ J hJ Y
    ∀ s ω, S.W s ω ∈ S.restAlphabet :=
  multiplicative_w_nat_mem d padding Y

/-- The model names are genuine finite cube itineraries. -/
theorem natFrameworkScale_model_alphabet {a q : ℕ} (d : MStarDataDiv a)
    (padding bottom : ℝ) (A : Matrix (Fin q) (Fin q) ℤ) (β : ℝ) (v : Fin q → ℝ)
    (kernel : ℕ → Fin q → ℝ) (κ : ℝ) (J : ℕ) (hJ : 0 < J) (Y : ℕ) :
    let S := multiplicativeNatFrameworkScale d padding bottom A β v kernel κ J hJ Y
    ∀ θ s w z r, S.modelName θ s w z r ∈ cubeFrameAlphabet A J hJ S.ell θ :=
  multiplicative_model_name_alphabet d padding A β v kernel J hJ Y

/-- The actual selected frame has a nonnegative binary score. -/
theorem natFrameworkScale_gain_nonneg {a q : ℕ} (d : MStarDataDiv a)
    (padding bottom : ℝ) (A : Matrix (Fin q) (Fin q) ℤ) {β κ : ℝ}
    (hβ : 1 < β) (hκ : 0 < κ) (v : Fin q → ℝ)
    (kernel : ℕ → Fin q → ℝ) (J : ℕ) (hJ : 0 < J) :
    ∀ᶠ Y in atTop,
      let S := multiplicativeNatFrameworkScale d padding bottom A β v kernel κ J hJ Y
      ∀ s w e, 0 ≤ S.gain s w e :=
  eventually_multiplicative_gain_nat_nonneg d padding bottom hβ hκ

/-- The actual frame atom bound includes every signed coordinate. -/
theorem natFrameworkScale_atom_bound {a q : ℕ} (d : MStarDataDiv a)
    (padding bottom : ℝ) (hpadding : 0 ≤ padding) (hbottom : 0 < bottom)
    {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ} {v : Fin q → ℝ}
    {J : ℕ} {hJ : 0 < J} (G : CubeExchangeGeometry A β v J hJ)
    {κ c₀ : ℝ} (hβ : 1 < β) (hk : 2 ≤ κ) (hc₀ : 0 < c₀)
    (htype : ∀ p : ℤ, ∀ q : ℕ, 1 ≤ q →
      c₀ * (q : ℝ)^(-κ) ≤ |multiplicativeAngle a β - (p : ℝ)/q|)
    (kernel : ℕ → Fin q → ℝ) :
    ∀ᶠ Y in atTop,
      let S := multiplicativeNatFrameworkScale d padding bottom A β v kernel κ J hJ Y
      ∀ θ s w c e,
        (∑' ω, if S.modelName θ s w (S.zStar s ω) = c ∧
          S.eta s w (S.zStar s ω) = e then S.p s ω else 0) ≤
        (∑' ω, if S.eta s w (S.zStar s ω) = e then S.p s ω else 0) *
          (2 : ℝ)^(-S.gain s w e) :=
  eventually_multiplicative_atom_bound d padding bottom hpadding hbottom G hβ hk hc₀ htype kernel

#print axioms natFrameworkScale_source_fields
#print axioms natFrameworkScale_atom_bound
end LambertDigits.Rates.Pisot.Arithmetic
