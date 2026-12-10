import LambertDigits.Pisot.Rates.ConjugateWidths

/-! # Summing the exact coordinate widths of a digit fiber -/

noncomputable section
open Finset LambertDigits.Pisot.Geometry
open scoped Classical

namespace LambertDigits.Pisot.Rates

/-- The constant printed in `lem:itinerary-digits`.
-/
def itineraryWidthConstant {β : ℝ} (hβ : IsPisot β) : ℝ :=
  β^(pisotDegree β)/(β-1)^2+
    2*(pisotDegree β-1 : ℕ)*β/(1-conjugateRadius hβ)^3

def itineraryCoordinateWidth {β : ℝ} (hβ : IsPisot β) (r k j : ℕ) : ℝ :=
  β^(k+j)/β^r+
    2*(pisotDegree β-1 : ℕ)*β*conjugateRadius hβ^(k+j)/(1-conjugateRadius hβ)

theorem itineraryCoordinateWidth_nonneg {β : ℝ} (hβ : IsPisot β) (r k j : ℕ) :
    0 ≤ itineraryCoordinateWidth hβ r k j := by
  have hb : 0<β := zero_lt_one.trans hβ.1
  have hρ := conjugateRadius_nonneg hβ
  have hρ1 := sub_pos.mpr (conjugateRadius_lt_one hβ)
  unfold itineraryCoordinateWidth
  positivity

theorem finite_geometric_sum_le {b : ℝ} (hb : 1<b) (r : ℕ) :
    (∑ i : Fin r, b^i.val) ≤ b^r/(b-1) := by
  apply (le_div_iff₀ (sub_pos.mpr hb)).mpr
  rw [Fin.sum_univ_eq_sum_range,geom_sum_mul]
  linarith

theorem finite_contracting_sum_le {ρ : ℝ} (hρ : 0≤ρ) (hρ1 : ρ<1) (r : ℕ) :
    (∑ i : Fin r, ρ^i.val) ≤ 1/(1-ρ) := by
  rw [Fin.sum_univ_eq_sum_range]
  have hh := (summable_geometric_of_lt_one hρ hρ1).sum_le_tsum (range r)
    (fun i _ => pow_nonneg hρ i)
  simpa only [tsum_geometric_of_lt_one hρ hρ1,one_div] using hh

theorem itineraryCoordinateWidth_sum_le {β : ℝ} (hβ : IsPisot β) (r : ℕ) :
    (∑ ij : Fin r × Fin (pisotDegree β),
      itineraryCoordinateWidth hβ r ij.1.val ij.2.val) ≤ itineraryWidthConstant hβ := by
  let q := pisotDegree β
  let ρ := conjugateRadius hβ
  have hb : 0<β := zero_lt_one.trans hβ.1
  have hb1 : 0<β-1 := sub_pos.mpr hβ.1
  have hρ : 0≤ρ := conjugateRadius_nonneg hβ
  have hρ1 : 0<1-ρ := sub_pos.mpr (conjugateRadius_lt_one hβ)
  have hsum (a : ℝ) :
      (∑ ij : Fin r × Fin q, a^(ij.1.val+ij.2.val))=
        (∑ i : Fin r, a^i.val)*(∑ j : Fin q, a^j.val) := by
    rw [Fintype.sum_prod_type]
    simp_rw [pow_add,← Finset.mul_sum]
    rw [← Finset.sum_mul]
  have hexpand : (∑ ij : Fin r × Fin q, itineraryCoordinateWidth hβ r ij.1.val ij.2.val)=
      ((∑ i : Fin r, β^i.val)*(∑ j : Fin q, β^j.val))/β^r+
      (2*(q-1:ℕ)*β/(1-ρ))*
        ((∑ i : Fin r, ρ^i.val)*(∑ j : Fin q, ρ^j.val)) := by
    simp only [itineraryCoordinateWidth,Finset.sum_add_distrib,← Finset.sum_div,
      div_eq_mul_inv]
    simp_rw [mul_assoc,← Finset.mul_sum,← Finset.sum_mul]
    rw [hsum β,hsum ρ]
    dsimp [q,ρ]
    ring
  change (∑ ij : Fin r × Fin q, itineraryCoordinateWidth hβ r ij.1.val ij.2.val) ≤ _
  rw [hexpand]
  have hu : ((∑ i : Fin r, β^i.val)*(∑ j : Fin q, β^j.val))/β^r ≤
      β^q/(β-1)^2 := by
    calc
      _ ≤ ((β^r/(β-1))*(β^q/(β-1)))/β^r := by
        apply div_le_div_of_nonneg_right _ (pow_nonneg hb.le _)
        exact mul_le_mul (finite_geometric_sum_le hβ.1 r) (finite_geometric_sum_le hβ.1 q)
          (sum_nonneg (fun _ _ => pow_nonneg hb.le _)) (by positivity)
      _ = _ := by field_simp
  have hs : (2*(q-1:ℕ)*β/(1-ρ))*
      ((∑ i : Fin r, ρ^i.val)*(∑ j : Fin q, ρ^j.val)) ≤
      2*(q-1:ℕ)*β/(1-ρ)^3 := by
    calc
      _ ≤ (2*(q-1:ℕ)*β/(1-ρ))*((1/(1-ρ))*(1/(1-ρ))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul (finite_contracting_sum_le hρ (by linarith) r)
          (finite_contracting_sum_le hρ (by linarith) q)
          (sum_nonneg (fun _ _ => pow_nonneg hρ _)) (by positivity)
      _ = _ := by field_simp <;> ring
  exact add_le_add hu hs

#print axioms itineraryCoordinateWidth_nonneg
#print axioms finite_geometric_sum_le
#print axioms finite_contracting_sum_le
#print axioms itineraryCoordinateWidth_sum_le

end LambertDigits.Pisot.Rates
