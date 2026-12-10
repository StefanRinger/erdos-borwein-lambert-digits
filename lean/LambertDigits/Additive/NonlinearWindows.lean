import LambertDigits.Additive.NonlinearField
import LambertDigits.Poisson.Hits.Window
import LambertDigits.Poisson.Hits.KernelAdapter

/-! # The unchanged consecutive window geometry of the nonlinear field -/
noncomputable section
open Filter Finset LambertDigits.Arithmetic.Model LambertDigits.Poisson.Hits
open scoped Classical BigOperators Topology
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)),
a hypothetical nonlinear read list hits a consecutive window at most
once, since every source offset has only one target in each dilation. -/
theorem nonlinearWindowSingleHit (transform : ℕ → ℕ) (ds : Finset ℕ)
    (x₀ ell R L a : ℕ) (hpos : ∀ d∈ds,0<d)
    (κ : ℕ → ℕ → ℕ) (read : ℕ → Prop) (t y : ℕ)
    (v : {v // v∈windowStarts ds x₀ ell R}) :
    (univ.filter (fun j => encodedWindow ds x₀ ell R v j ∈
      nonlinearList transform ds x₀ ell L a κ read t y)).card≤1 := by
  apply card_le_one.mpr
  intro j hj j' hj'
  have hx := memNonlinearList.mp (mem_filter.mp hj).2
  have hx' := memNonlinearList.mp (mem_filter.mp hj').2
  simp only [encodedWindow,Equiv.symm_apply_apply] at hx hx'
  have he := nonlinearOneTargetPerDilation hpos hx hx'
  apply Fin.ext
  omega

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)),
the original consecutive windows form a genuine S-W schema for every
nonlinear alphabet, before drawing any realized read value. -/
def nonlinearWindowSchema {S : Type} [Fintype S]
    (transform : ℕ → ℕ) (ds : Finset ℕ) (x₀ ell R L k : ℕ)
    (hR : 0<R) (hwide : 2*R≤ell-x₀) (hpos : ∀ d∈ds,0<d)
    (sourceClass : S → ℕ) (κ : S → ℕ → ℕ → ℕ) (read : S → ℕ → Prop)
    (offset : Fin k → ℕ) (F : LambertDigits.Probability.ReadField S (ds.card*(ell-x₀)) k)
    (halphabet : ∀ s i,F.admissible s i=nonlinearAlphabet transform ds x₀ ell L
      (sourceClass s) (κ s) (read s) (offset i)) :
    LambertDigits.Probability.WindowScheme F R (1/2) R where
  window := fun _ => windowFamily ds x₀ ell R
  distinct := by
    intro s w hw
    obtain ⟨v,_,rfl⟩ := mem_image.mp hw
    exact encoded_window_distinct ds x₀ ell R v
  density := fun _ => window_family_density ds x₀ ell R hR hwide
  overlap := by
    intro s a
    exact_mod_cast window_family_overlap ds x₀ ell R hR a
  singleHits := by
    intro s i z hz w hw
    rw [halphabet s i] at hz
    obtain ⟨y,rfl⟩ := memNonlinearAlphabet.mp hz
    obtain ⟨v,_,rfl⟩ := mem_image.mp hw
    exact nonlinearWindowSingleHit transform ds x₀ ell R L (sourceClass s)
      hpos (κ s) (read s) (offset i) y v

namespace Nonlinear

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)),
every fixed consecutive window fits in the actual nonlinear interior
at all sufficiently large real scales. -/
theorem windowWidthEventually {alpha : ℝ} (ha : 0<alpha) (ha3 : alpha<3) (R : ℕ) :
    ∀ᶠ Y : ℝ in atTop,2*R≤wordLength alpha Y-margin alpha Y := by
  filter_upwards [(marginOverWordLength ha ha3).eventually
      (ge_mem_nhds (by norm_num : (0 : ℝ)<1/2)),
    (wordLengthTendsto ha).eventually_ge_atTop (4*R+1)] with Y hm hL
  have hLp : (0 : ℝ)<wordLength alpha Y := by exact_mod_cast (show 0<wordLength alpha Y by omega)
  have hm' := (div_le_iff₀ hLp).mp hm
  have htwice : 2*margin alpha Y≤wordLength alpha Y := by
    have h : (2 : ℝ)*(margin alpha Y : ℝ)≤wordLength alpha Y := by linarith
    exact_mod_cast h
  omega

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)),
the complete genuine nonlinear field uses the exact original cell code,
all consecutive starts, and the original initial-class weights. -/
def fieldWindowSchema (alpha η Y : ℝ) (K : Couplings alpha Y)
    (R : ℕ) (hR : 0<R) (hwide : 2*R≤wordLength alpha Y-margin alpha Y) :
    LambertDigits.Probability.WindowScheme (arithToKernel (field alpha η Y K)) R (1/2) R :=
  nonlinearWindowSchema (powerValue alpha) (words η Y) (margin alpha Y)
    (wordLength alpha Y) R (readLength alpha Y) (offsets alpha Y).card hR hwide
    (fun _ hd => dilations_pos hd) Fin.val
    (fun a d t => omega (coloredSmallPart (PaperParameter.Q Y) a.val t/d))
    (readMask alpha η Y) (fun i => (coloredOffsetEquiv (offsets alpha Y) i).val)
    (arithToKernel (field alpha η Y K)) (fun _ _ => rfl)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)),
the schema's family is the literal unchanged family of consecutive
windows for every initial class, including discarded classes. -/
theorem fieldWindowSchemaFamily (alpha η Y : ℝ) (K : Couplings alpha Y)
    (R : ℕ) (hR : 0<R) (hwide : 2*R≤wordLength alpha Y-margin alpha Y)
    (a : Fin (PaperParameter.Q Y)) :
    (fieldWindowSchema alpha η Y K R hR hwide).window a=
      windowFamily (words η Y) (margin alpha Y) (wordLength alpha Y) R := rfl

end Nonlinear
end LambertDigits.Additive
#print axioms LambertDigits.Additive.Nonlinear.fieldWindowSchema
#print axioms LambertDigits.Additive.Nonlinear.windowWidthEventually
