import LambertDigits.Additive.NonlinearFieldLaw
import LambertDigits.Additive.NonlinearField

/-! # Actual central source incidences land in the nonlinear interior -/
noncomputable section
open Finset LambertDigits.Arithmetic.Model
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)),
the exact central source fiber reserves one full nonlinear margin at
both ends before applying the model shift. -/
def nonlinearCentralFiber (ds : Finset ℕ) (x₀ ell a t : ℕ) : Finset (ℕ×ℕ) :=
  (ds×ˢIoc x₀ (ell-x₀)).filter (fun dj => sourceShift dj.1 a dj.2=t)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)),
every central source incidence is an original read incidence. -/
theorem nonlinearCentralFiberSubset {ds : Finset ℕ} {x₀ ell L a t : ℕ}
    (hL : ell≤L) :
    nonlinearCentralFiber ds x₀ ell a t⊆shiftIncidences ds L a t := by
  intro dj hdj
  obtain ⟨hdj,ht⟩ := mem_filter.mp hdj
  obtain ⟨hd,hj⟩ := mem_product.mp hdj
  obtain ⟨hjlo,hjhi⟩ := mem_Ioc.mp hj
  exact mem_filter.mpr ⟨mem_product.mpr ⟨hd,mem_Icc.mpr ⟨by omega,by omega⟩⟩,ht⟩

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)),
the exact central fiber injects into the true nonlinear target list
whenever that same read is retained and each of its heights fits the margin. -/
theorem nonlinearCentralFiberCardLe (transform : ℕ → ℕ) (ds : Finset ℕ)
    (x₀ ell L a : ℕ) (κ : ℕ → ℕ → ℕ) (read : ℕ → Prop) (t y : ℕ)
    (hL : ell≤L) (hread : read t)
    (hheight : ∀ dj∈nonlinearCentralFiber ds x₀ ell a t,
      transform (y+κ dj.1 t)≤x₀) :
    (nonlinearCentralFiber ds x₀ ell a t).card≤
      (nonlinearRawTargets transform ds x₀ ell L a κ read t y).card := by
  let land : ℕ×ℕ → ℕ×ℕ := fun dj => (dj.1,dj.2+transform (y+κ dj.1 t))
  have hinj : Function.Injective land := by
    intro u v huv
    have hd := congrArg Prod.fst huv
    have hj := congrArg Prod.snd huv
    dsimp only [land] at hd hj
    apply Prod.ext hd
    rw [hd] at hj
    omega
  have hsub : (nonlinearCentralFiber ds x₀ ell a t).image land⊆
      nonlinearRawTargets transform ds x₀ ell L a κ read t y := by
    intro dx hdx
    obtain ⟨dj,hdj,rfl⟩ := mem_image.mp hdx
    obtain ⟨hf,ht⟩ := mem_filter.mp hdj
    obtain ⟨hd,hj⟩ := mem_product.mp hf
    obtain ⟨hjlo,hjhi⟩ := mem_Ioc.mp hj
    have hh := hheight dj hdj
    apply memNonlinearRawTargets.mpr
    exact ⟨hread,hd,by omega,by omega,dj.2,by omega,by omega,ht,rfl⟩
  exact (card_image_of_injective _ hinj).symm.le.trans (card_le_card hsub)

namespace Nonlinear

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)),
the scalar floor-power of a genuine capped read fits the original
ceil((12 lambda)^alpha) margin. No linearity of the transform is used. -/
theorem centralHeightLeMargin {alpha Y : ℝ} (ha : 0≤alpha) (hlambda : 1≤scale Y)
    (hcap : 2*(PaperParameter.w Y : ℝ)≤scale Y) {z rest small : ℕ}
    (hz : z≤⌈6*scale Y⌉₊) (hr : rest≤PaperParameter.w Y)
    (hs : small≤PaperParameter.w Y) :
    powerValue alpha (z+rest+small)≤margin alpha Y := by
  have hceil := (Nat.ceil_lt_add_one (show 0≤6*scale Y by positivity)).le
  have hzR : (z : ℝ)≤6*scale Y+1 := (Nat.cast_le.mpr hz).trans hceil
  have hrR : (rest : ℝ)≤PaperParameter.w Y := by exact_mod_cast hr
  have hsR : (small : ℝ)≤PaperParameter.w Y := by exact_mod_cast hs
  have hsum : ((z+rest+small : ℕ) : ℝ)≤12*scale Y := by push_cast; linarith
  exact (Nat.floor_mono (Real.rpow_le_rpow (Nat.cast_nonneg _) hsum ha)).trans
    (Nat.floor_le_ceil _)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)),
every retained actual central fiber lands on the real common coupling
when its own Poisson coordinate satisfies the scalar cutoff. -/
theorem centralFiberCardLeModel {alpha η Y : ℝ} (ha : 0≤alpha)
    (hlambda : 1≤scale Y) (hnu : 1≤PaperParameter.nu Y)
    (hcap : 2*(PaperParameter.w Y : ℝ)≤scale Y)
    (a : Fin (PaperParameter.Q Y))
    (nz : ℕ×(LambertDigits.Arithmetic.Model.ModelImport.Offset (offsets alpha Y)×Fin 2→ℕ))
    (t : LambertDigits.Arithmetic.Model.ModelImport.Offset (offsets alpha Y))
    (hread : readMask alpha η Y a t.val)
    (hz : collapseColors 1 (offsets alpha Y) nz.2 t≤⌈6*scale Y⌉₊) :
    (nonlinearCentralFiber (words η Y) (margin alpha Y) (wordLength alpha Y) a.val t.val).card≤
      (nonlinearModelTargets (powerValue alpha) (PaperParameter.w Y)
        (PaperParameter.windowUpper Y) (words η Y) (offsets alpha Y)
        (margin alpha Y) (wordLength alpha Y) (readLength alpha Y)
        (PaperParameter.Q Y) a.val (readMask alpha η Y a) nz t).card := by
  apply nonlinearCentralFiberCardLe _ _ _ _ _ _ _ _ _ _
    (show wordLength alpha Y≤readLength alpha Y by unfold readLength; omega) hread
  intro dj hdj
  obtain ⟨hf,ht⟩ := mem_filter.mp hdj
  have hd := (mem_product.mp hf).1
  have hdA : dj.1∣coloredSmallPart (PaperParameter.Q Y) a.val t.val :=
    Nat.dvd_gcd (dilationDividesModulus hlambda hnu (dilations_pos hd) (dilations_le hd))
      (ht ▸ dvd_add_source_shift (dilations_pos hd))
  have hs := smallPartCountLeCap hread.1.1 t.property hdA
  have hr : cappedWeightedPrimeRest omega 1 (PaperParameter.w Y)
      (PaperParameter.windowUpper Y) nz.1 t.val≤PaperParameter.w Y := by
    simpa only [cappedWeightedPrimeRest,one_mul] using
      (Nat.min_le_left (PaperParameter.w Y)
        (weightedLargePrimeCount omega (PaperParameter.windowUpper Y) nz.1 t.val))
  exact centralHeightLeMargin ha hlambda hcap hz hr hs

end Nonlinear
end LambertDigits.Additive
#print axioms LambertDigits.Additive.Nonlinear.centralFiberCardLeModel
