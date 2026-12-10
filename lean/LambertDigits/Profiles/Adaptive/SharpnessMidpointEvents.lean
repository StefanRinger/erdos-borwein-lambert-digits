import LambertDigits.Profiles.Adaptive.SharpnessPoissonLattice
import LambertDigits.Profiles.Adaptive.ArithmeticGaussianError

/-! # The genuine arithmetic midpoint event under the original source law -/
noncomputable section
open Finset Filter Real LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport
open scoped Classical Topology BigOperators
namespace LambertDigits.Profiles.Adaptive.Sharpness
open LambertDigits.Arithmetic.Model.PaperParameter (lambda nu)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

/-- Paper: rem:profile-window-sharpness (Remark F.34), a small
nonnegative arithmetic remainder moves the actual root by at most δ.
-/
theorem rootRemainderSmall {μ z r δ : ℝ} (hμ : 0<μ) (hz : μ/2 ≤ z)
    (hr : 0 ≤ r) (hδ : 0 ≤ δ) (hsmall : r ≤ δ*sqrt μ/8) :
    |4*sqrt (z+r)-4*sqrt z| ≤ δ := by
  have hz0 : 0 ≤ z := by linarith
  have hzr : 0 ≤ z+r := by positivity
  have hmono : sqrt z ≤ sqrt (z+r) := sqrt_le_sqrt (by linarith)
  have hlo : sqrt μ/2 ≤ sqrt z := by
    nlinarith [sq_sqrt hμ.le,sq_sqrt hz0,sqrt_nonneg μ,sqrt_nonneg z]
  have hid : (sqrt (z+r)-sqrt z)*(sqrt (z+r)+sqrt z)=r := by
    nlinarith [sq_sqrt hz0,sq_sqrt hzr]
  have hd0 : 0 ≤ sqrt (z+r)-sqrt z := sub_nonneg.mpr hmono
  have hden : sqrt μ/2 ≤ sqrt (z+r)+sqrt z := by linarith [sqrt_nonneg (z+r)]
  have hm := mul_le_mul_of_nonneg_left hden hd0
  have hlast : (4*sqrt (z+r)-4*sqrt z)*sqrt μ ≤ δ*sqrt μ := by
    nlinarith
  have hle := (mul_le_mul_iff_left₀ (sqrt_pos.mpr hμ)).mp hlast
  rw [abs_of_nonneg (by linarith)]
  exact hle

/-- Paper: rem:profile-window-sharpness (Remark F.34), the original
source event is controlled by one coupling error, one true remainder moment,
and explicit phase-uniform Poisson terms.
-/
theorem midpointEventFinite {B : ℕ} {Y : ℝ} (hY : 2 ≤ Y)
    {f : ℕ → ℕ} (hf : IsFactorCount f)
    (C : ArithmeticCoupling Y (lambda Y) 1 (Window.offsets B Y)
      (Window.primeWindow Y) (0 : Fin 1))
    (j : Offset (Window.offsets B Y)) {R : ℕ} (hR : 0<R)
    {δ : ℝ} (hδ : 0<δ) (hδsmall : δ ≤ 1/2)
    (hμ : 2 ≤ Window.mu Y) (hlarge : 4*(R : ℝ)^2 ≤ Window.mu Y)
    (phase : ℝ) :
    sampleEvent (Window.sourceSample Y hY)
      (fun n=>nearInteger phase δ (4*sqrt (f (n+j.val) : ℝ))) ≤
      4/lambda Y^4+
      (Window.sourceSample Y hY).mean (fun n=>(Window.remainder f B Y n j : ℝ)^2)/
        (δ*sqrt (Window.mu Y)/8)^2+
      (8*(R : ℝ)+5)*(8*δ+2/sqrt (Window.mu Y))+2/(R : ℝ)^2 := by
  let μ := Window.mu Y
  have hμpos : 0<μ := by dsimp [μ]; linarith
  have hRpos : 0<(R : ℝ) := by exact_mod_cast hR
  let bad := fun nz : ℕ×(Offset (Window.offsets B Y)→ℕ)=>
    count (Window.offsets B Y) (Window.primeWindow Y) nz.1 ≠ nz.2
  let rest := fun nz : ℕ×(Offset (Window.offsets B Y)→ℕ)=>
    δ*sqrt μ/8 ≤ (Window.remainder f B Y nz.1 j : ℝ)
  let tail := fun nz : ℕ×(Offset (Window.offsets B Y)→ℕ)=>
    (R : ℝ)*sqrt μ ≤ |(nz.2 j : ℝ)-μ|
  let near := fun nz : ℕ×(Offset (Window.offsets B Y)→ℕ)=>
    nearInteger phase (2*δ) (4*sqrt (nz.2 j : ℝ))
  have htail : C.law.eventMass tail ≤ 1/(R : ℝ)^2 := by
    rw [←DiscreteDistribution.event_mass_image C.law (fun nz=>nz.2 j)
      (fun k=>(R : ℝ)*sqrt μ ≤ |(k : ℝ)-μ|),Window.couplingPoissonCoordinate C j]
    have h := LambertDigits.Digits.Foundation.EntropyTransfer.poisson_event_variance_bound hμpos.le
      {k|(R : ℝ)*sqrt μ ≤ |(k : ℝ)-μ|} (mul_pos hRpos (sqrt_pos.mpr hμpos)) (fun _ hk=>hk)
    have heq : μ/((R : ℝ)*sqrt μ)^2=1/(R : ℝ)^2 := by
      rw [mul_pow,sq_sqrt hμpos.le]
      field_simp
    rw [heq] at h
    exact h
  have hnear : C.law.eventMass near ≤
      (8*(R : ℝ)+5)*(8*δ+2/sqrt μ)+1/(R : ℝ)^2 := by
    rw [←DiscreteDistribution.event_mass_image C.law (fun nz=>nz.2 j)
      (fun k=>nearInteger phase (2*δ) (4*sqrt (k : ℝ))),Window.couplingPoissonCoordinate C j]
    convert poissonNearInteger (phase:=phase) hμ hR hlarge
      (by positivity : 0 ≤ 2*δ) (by linarith : 2*δ ≤ 1) using 1 <;> dsimp [μ] <;> ring
  have hrest := Window.couplingRemainderTail hY C f j
    (by positivity : 0<δ*sqrt μ/8)
  have hinclusion : ∀nz : ℕ×(Offset (Window.offsets B Y)→ℕ),
      nearInteger phase δ (4*sqrt (f (nz.1+j.val) : ℝ)) →
      bad nz ∨ rest nz ∨ tail nz ∨ near nz := by
    intro nz hnz
    by_cases hb : bad nz
    · exact Or.inl hb
    right
    by_cases hr : rest nz
    · exact Or.inl hr
    right
    by_cases ht : tail nz
    · exact Or.inl ht
    right
    have hgood : count (Window.offsets B Y) (Window.primeWindow Y) nz.1=nz.2 :=
      not_ne_iff.mp hb
    have hread : f (nz.1+j.val)=nz.2 j+Window.remainder f B Y nz.1 j := by
      have hh := (Window.counterAddRemainder hf B Y nz.1 j).symm
      rw [hgood] at hh
      exact hh
    have hdev : |(nz.2 j : ℝ)-μ| ≤ (R : ℝ)*sqrt μ := (not_le.mp ht).le
    have hhalf := centralRadiusLeHalf hμpos hlarge
    have hz : μ/2 ≤ (nz.2 j : ℝ) := by have hlo := (abs_le.mp hdev).1; linarith
    have hd := rootRemainderSmall hμpos hz (Nat.cast_nonneg (Window.remainder f B Y nz.1 j))
      hδ.le (not_le.mp hr).le
    obtain ⟨z,hz⟩ := hnz
    refine ⟨z,?_⟩
    rw [hread,Nat.cast_add] at hz
    have hd' : |4*sqrt (nz.2 j : ℝ)-
        4*sqrt ((nz.2 j : ℝ)+(Window.remainder f B Y nz.1 j : ℝ))| ≤ δ := by
      simpa only [abs_sub_comm] using hd
    have htri := abs_sub_le (4*sqrt (nz.2 j : ℝ))
      (4*sqrt ((nz.2 j : ℝ)+(Window.remainder f B Y nz.1 j : ℝ))) ((z : ℝ)+phase)
    exact htri.trans (by linarith)
  rw [←Window.couplingSourceEvent hY C]
  calc
    _ ≤ C.law.eventMass (fun nz=>bad nz ∨ rest nz ∨ tail nz ∨ near nz) :=
      C.law.event_mass_mono _ _ hinclusion
    _ ≤ C.law.eventMass bad+(C.law.eventMass rest+
        (C.law.eventMass tail+C.law.eventMass near)) := by
      apply (C.law.event_mass_or_le _ _).trans
      apply add_le_add le_rfl
      apply (C.law.event_mass_or_le _ _).trans
      exact add_le_add le_rfl (C.law.event_mass_or_le _ _)
    _ ≤ _ := by
      have hh := add_le_add C.error (add_le_add hrest (add_le_add htail hnear))
      convert hh using 1 <;> dsimp [μ] <;> ring

end LambertDigits.Profiles.Adaptive.Sharpness
#print axioms LambertDigits.Profiles.Adaptive.Sharpness.midpointEventFinite
