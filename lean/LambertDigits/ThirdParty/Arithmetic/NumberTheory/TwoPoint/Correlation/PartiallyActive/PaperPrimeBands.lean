/- Module paths and namespaces were relocated; see PROVENANCE.md. -/

import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.ActualPrimeScale
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.TruncatedOscillation

namespace LambertDigits.Correlation.Construction

open Finset
open LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations
open scoped Classical

/-- Paper: as:mass (Lemma E.3), the exact closed-open prime band used .
-/
noncomputable def paperModFivePrimeBand (E : Finset ℕ) (one : Bool) (a b : ℝ) : Finset ℕ :=
  (Ico ⌈a⌉₊ ⌈b⌉₊).filter (fun p => ModFivePrime one p ∧ p ∉ E)

/-- Paper: as:mass (Lemma E.3), literal endpoint membership. -/
theorem paperModFivePrimeBand_mem {E : Finset ℕ} {one : Bool} {a b : ℝ} {p : ℕ} :
    p ∈ paperModFivePrimeBand E one a b ↔
      a ≤ (p : ℝ) ∧ (p : ℝ) < b ∧ ModFivePrime one p ∧ p ∉ E := by
  simp only [paperModFivePrimeBand, mem_filter, mem_Ico, Nat.ceil_le, Nat.lt_ceil]
  tauto

/-- Paper: as:mass (Lemma E.3), changing one endpoint costs at most its reciprocal. -/
theorem primeHarmonicMassEndpointBound (S T : Finset ℕ) (a : ℝ) (ha : 0 < a)
    (hend : ∀ p ∈ S \ T, (p : ℝ) = a) :
    primeHarmonicMass S ≤ primeHarmonicMass T + 1 / a := by
  have hc : (S \ T).card ≤ 1 := card_le_one.mpr (fun p hp q hq => by
    exact_mod_cast (hend p hp).trans (hend q hq).symm)
  have hs : (∑ p ∈ S \ T, 1 / (p : ℝ)) ≤ 1 / a := by
    calc
      _ = ∑ _p ∈ S \ T, 1 / a := sum_congr rfl (fun p hp => by rw [hend p hp])
      _ = ((S \ T).card : ℝ) * (1 / a) := by simp
      _ ≤ 1 * (1 / a) := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
      _ = _ := one_mul _
  have hi : (∑ p ∈ S ∩ T, 1 / (p : ℝ)) ≤ ∑ p ∈ T, 1 / (p : ℝ) :=
    sum_le_sum_of_subset_of_nonneg inter_subset_right (fun _ _ _ => by positivity)
  have he : (∑ p ∈ S, 1 / (p : ℝ)) =
      (∑ p ∈ S \ T, 1 / (p : ℝ)) + ∑ p ∈ S ∩ T, 1 / (p : ℝ) := by
    rw [← sum_union (disjoint_sdiff_inter S T), sdiff_union_inter]
  rw [primeHarmonicMass_eq_sum, primeHarmonicMass_eq_sum, he]
  linarith

/-- Paper: as:mass (Lemma E.3), exact control of the endpoint convention. -/
theorem paperModFivePrimeBand_mass_comparison (E : Finset ℕ) (one : Bool)
    (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    |primeHarmonicMass (paperModFivePrimeBand E one a b) -
      primeHarmonicMass (modFivePrimeBand E one a b)| ≤ 1 / a := by
  have hb : 0 < b := ha.trans_le hab
  have hnew := primeHarmonicMassEndpointBound
    (paperModFivePrimeBand E one a b) (modFivePrimeBand E one a b) a ha (by
      intro p hp
      obtain ⟨hp, hn⟩ := mem_sdiff.mp hp
      obtain ⟨hlo, hhi, hs, he⟩ := paperModFivePrimeBand_mem.mp hp
      have hh : (p : ℝ) ≤ a := le_of_not_gt (fun hap =>
        hn ((modFivePrimeBand_mem ha.le hb.le).mpr ⟨hap, hhi.le, hs, he⟩))
      exact le_antisymm hh hlo)
  have hold := primeHarmonicMassEndpointBound
    (modFivePrimeBand E one a b) (paperModFivePrimeBand E one a b) b hb (by
      intro p hp
      obtain ⟨hp, hn⟩ := mem_sdiff.mp hp
      obtain ⟨hlo, hhi, hs, he⟩ := (modFivePrimeBand_mem ha.le hb.le).mp hp
      have hh : b ≤ (p : ℝ) := le_of_not_gt (fun hpb =>
        hn (paperModFivePrimeBand_mem.mpr ⟨hlo.le, hpb, hs, he⟩))
      exact le_antisymm hhi hh)
  have hinv : 1 / b ≤ 1 / a := one_div_le_one_div_of_le ha hab
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Paper: as:mass (Lemma E.3), prime columns with the endpoint convention.
-/
noncomputable def paperCenteredPrimeSupply (A W : ℝ) (i : ℕ) : Finset ℕ :=
  paperModFivePrimeBand ∅ true (Real.exp (primeSupplyEndpoint A W i))
    (Real.exp (primeSupplyEndpoint A W (i + 1)))

/-- Paper: as:mass (Lemma E.3), logarithmic membership of the actual columns. -/
theorem paperCenteredPrimeSupply_mem {A W : ℝ} {i p : ℕ} :
    p ∈ paperCenteredPrimeSupply A W i ↔
      p.Prime ∧ p % 5 = 1 ∧ primeSupplyEndpoint A W i ≤ Real.log p ∧
        Real.log p < primeSupplyEndpoint A W (i + 1) := by
  rw [paperCenteredPrimeSupply, paperModFivePrimeBand_mem]
  constructor
  · rintro ⟨hlo, hhi, hp, _⟩
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.1.pos
    refine ⟨hp.1, hp.2, ?_, ?_⟩
    · simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hlo
    · simpa only [Real.log_exp] using Real.log_lt_log hp0 hhi
  · rintro ⟨hp, hmod, hlo, hhi⟩
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    refine ⟨?_, ?_, ⟨hp, hmod⟩, by simp⟩
    · simpa only [Real.exp_log hp0] using Real.exp_le_exp.mpr hlo
    · simpa only [Real.exp_log hp0] using Real.exp_lt_exp.mpr hhi

/-- Paper: as:mass (Lemma E.3), disjointness remains literal at shared endpoints. -/
theorem paperCenteredPrimeSupply_disjoint (A W : ℝ) (hA : 0 ≤ A) (hW : 0 ≤ W) :
    Pairwise (fun i j => Disjoint (paperCenteredPrimeSupply A W i)
      (paperCenteredPrimeSupply A W j)) := by
  intro i j hij
  apply disjoint_left.mpr
  intro p hpi hpj
  have hi := paperCenteredPrimeSupply_mem.mp hpi
  have hj := paperCenteredPrimeSupply_mem.mp hpj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hh := primeSupplyEndpoint_mono A W hA hW (Nat.succ_le_of_lt hlt)
    linarith [hi.2.2.2, hj.2.2.1]
  · have hh := primeSupplyEndpoint_mono A W hA hW (Nat.succ_le_of_lt hgt)
    linarith [hj.2.2.2, hi.2.2.1]

#print axioms paperModFivePrimeBand_mem
#print axioms primeHarmonicMassEndpointBound
#print axioms paperModFivePrimeBand_mass_comparison
#print axioms paperCenteredPrimeSupply_mem
#print axioms paperCenteredPrimeSupply_disjoint

end LambertDigits.Correlation.Construction
