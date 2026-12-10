import LambertDigits.Pisot.Rates.ConjugateCertificate

/-! # Evaluating the minimal polynomial by its certified roots -/

open LambertDigits.Pisot.Geometry
open Polynomial Finset

namespace LambertDigits.Pisot.Rates.Effective

theorem norm_aeval_eq_product {β : ℝ} (hβ : IsPisot β) (c : ConjugateCertificate β)
    (z : ℂ) : ‖Polynomial.aeval z (minpoly ℤ β)‖ = ∏ i, ‖z - c.value i‖ := by
  have hm := minpoly.monic hβ.2.1
  have heq : (univ : Finset (Fin (pisotDegree β))).val.map c.value =
      (minpoly ℤ β).aroots ℂ := by
    apply Multiset.eq_of_le_of_card_le
    · apply (Multiset.le_iff_subset (Multiset.Nodup.map c.injective univ.nodup)).mpr
      intro a ha
      obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp ha
      exact mem_aroots.mpr ⟨hm.ne_zero, c.root i⟩
    · rw [Multiset.card_map, Finset.card_val, card_univ, Fintype.card_fin]
      exact (minpoly ℤ β).card_roots_map_le_natDegree
  have hs : ((minpoly ℤ β).map (algebraMap ℤ ℂ)).Splits := IsAlgClosed.splits _
  rw [hs.aeval_eq_prod_aroots_of_monic hm z, ← heq, Multiset.map_map,
    Finset.prod_map_val, norm_prod]
  rfl

end LambertDigits.Pisot.Rates.Effective
