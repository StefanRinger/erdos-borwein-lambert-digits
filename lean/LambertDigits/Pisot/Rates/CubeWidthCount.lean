import LambertDigits.Pisot.Rates.AffineFloorNames

/-! # Half-open cube names from exact finite coordinate widths -/

noncomputable section
open Finset LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer
open scoped Classical

namespace LambertDigits.Pisot.Rates

/-- Every boundary value is retained in the finite threshold coding. -/
theorem cube_names_card_le_width {Ω : Type*} {q r : ℕ}
    (A : Matrix (Fin q) (Fin q) ℤ) (J : ℕ) (hJ : 0<J)
    (θ : Fin q→ℝ) (s : Finset Ω) (X : Ω→Fin q→ℝ)
    (D : Fin r × Fin q→ℝ) (hD : ∀ ij, 0≤D ij)
    (hwidth : ∀ n∈s, ∀ m∈s, ∀ ij : Fin r × Fin q,
      |realMatrixOrbit A (X n) ij.1.val ij.2-
        realMatrixOrbit A (X m) ij.1.val ij.2|≤D ij) :
    (s.image (fun n => cubeItinerary A J hJ θ (torusQuotient (X n)) r 0)).card ≤
      (q+1)*(⌊(r:ℝ)*q+J*∑ ij, D ij⌋₊+1)^q := by
  let L (ij : Fin r × Fin q) : (Fin q→ℝ)→ₗ[ℝ]ℝ :=
    (J:ℝ) • ((LinearMap.proj ij.2).comp (realMatrixMap A^ij.1.val))
  let b (ij : Fin r × Fin q) : ℝ := -(J:ℝ)*θ ij.2
  let W (x : Fin q→ℝ) (ij : Fin r × Fin q) : ℤ := ⌊L ij x+b ij⌋
  have hobs (ij : Fin r × Fin q) (z : Fin q→ℝ) :
      L ij z+b ij=(J:ℝ)*(realMatrixOrbit A z ij.1.val ij.2-θ ij.2) := by
    simp only [L,b,LinearMap.smul_apply,LinearMap.comp_apply,LinearMap.proj_apply,smul_eq_mul]
    change (J:ℝ)*realMatrixOrbit A z ij.1.val ij.2+(-(J:ℝ)*θ ij.2)=_
    ring
  have hJ0 : (0:ℝ)≤J := Nat.cast_nonneg _
  have hf := affine_floor_names_card_le (s.image X) L b (fun ij => (J:ℝ)*D ij)
    (fun ij => mul_nonneg hJ0 (hD ij)) (by
      intro x hx y hy ij
      obtain ⟨n,hn,rfl⟩ := mem_image.mp hx
      obtain ⟨m,hm,rfl⟩ := mem_image.mp hy
      simp_rw [hobs,mul_sub]
      change |(J:ℝ)*realMatrixOrbit A (X n) ij.1.val ij.2-(J:ℝ)*θ ij.2-
        ((J:ℝ)*realMatrixOrbit A (X m) ij.1.val ij.2-(J:ℝ)*θ ij.2)|≤_
      have he :
          (J:ℝ)*realMatrixOrbit A (X n) ij.1.val ij.2-(J:ℝ)*θ ij.2-
          ((J:ℝ)*realMatrixOrbit A (X m) ij.1.val ij.2-(J:ℝ)*θ ij.2)=
          (J:ℝ)*(realMatrixOrbit A (X n) ij.1.val ij.2-
            realMatrixOrbit A (X m) ij.1.val ij.2) := by ring
      rw [he,abs_mul,abs_of_nonneg hJ0]
      exact mul_le_mul_of_nonneg_left (hwidth n hn m hm ij) hJ0)
  have hcard :
      (s.image (fun n => cubeItinerary A J hJ θ (torusQuotient (X n)) r 0)).card ≤
        (s.image (fun n => W (X n))).card := by
    apply card_image_le_card_image_of_fibers
    intro n hn m hm hw
    funext k i
    simp only [cubeItinerary,Nat.zero_add,torus_iterate_eq_realMatrixOrbit,cubeLabel,torusQuotient]
    apply cubeCoordinate_eq_of_scaled_floor_eq J hJ
    have hh := congrFun hw (k,i)
    change ⌊L (k,i) (X n)+b (k,i)⌋=⌊L (k,i) (X m)+b (k,i)⌋ at hh
    simpa only [hobs] using hh
  apply hcard.trans
  simpa only [Finset.image_image,Function.comp_def,Fintype.card_prod,Fintype.card_fin,
    Nat.cast_mul,← Finset.mul_sum,W] using hf

#print axioms cube_names_card_le_width

end LambertDigits.Pisot.Rates
