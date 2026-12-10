import LambertDigits.Foundations.Analytic.RecordCounts

/-! literal real-source adapter.  The source parameter N remains real,
and the row index j remains an arbitrary integer.
-/
noncomputable section
open Finset LambertDigits.Resonance.Geometry.Converse
open scoped Classical
namespace LambertDigits.Foundations.Analytic

/-- Paper: lem:unshared (Lemma F.7), the literal roughness condition
on the residue row, including signed row indices. -/
def signedRowRough (D d s : ℕ) (j : ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → p ≤ D → ¬(p : ℤ) ∣ LambertDigits.Pisot.Transfer.activeRowsValue d s j

/-- Paper: lem:unshared (Lemma F.7), signed roughness has exactly the
ordinary arithmetic meaning on the absolute value. -/
theorem signedRowRoughNatAbs {D d s : ℕ} {j : ℤ}
    (h : signedRowRough D d s j) :
    RoughAt D (LambertDigits.Pisot.Transfer.activeRowsValue d s j).natAbs := by
  intro p hp hpD hdiv
  exact h p hp hpD (Int.natCast_dvd.mpr hdiv)

/-- Paper: lem:unshared (Lemma F.7), d is the only retained dilation
dividing the actual residue plus the physical offset. -/
theorem signedRoughUniqueDilation {D d d' s : ℕ} {j : ℤ}
    (hd : d ∈ Ioc (D / 2) D) (hd' : d' ∈ Ioc (D / 2) D)
    (hrough : signedRowRough D d s j)
    (hdiv : (d' : ℤ) ∣ (s : ℤ) + LambertDigits.Pisot.Transfer.activeRowsOffset d s j) :
    d' = d := by
  have hd0 : 0 < d := by have := (mem_Ioc.mp hd).1; omega
  have hnum := LambertDigits.Pisot.Transfer.active_rows_offset_source_identity hd0
    (mem_Ioc.mp hd).2 (Nat.ModEq.refl s) j
  rw [hnum] at hdiv
  have hnat := Int.natCast_dvd.mp hdiv
  rw [Int.natAbs_mul, Int.natAbs_natCast] at hnat
  exact rough_unique_dilation hd hd' (signedRowRoughNatAbs hrough) hnat

/-- Paper: lem:unshared (Lemma F.7), a rough physical site belongs
to one retained dilation and one signed row index. -/
theorem signedRoughSiteUnshared {D d d' s : ℕ} {j j' : ℤ}
    (hd : d ∈ Ioc (D / 2) D) (hd' : d' ∈ Ioc (D / 2) D)
    (hrough : signedRowRough D d s j)
    (hsite : LambertDigits.Pisot.Transfer.activeRowsOffset d' s j' =
      LambertDigits.Pisot.Transfer.activeRowsOffset d s j) : d' = d ∧ j' = j := by
  have hd0 : 0 < d := by have := (mem_Ioc.mp hd).1; omega
  have hd'0 : 0 < d' := by have := (mem_Ioc.mp hd').1; omega
  have hdiv : (d' : ℤ) ∣ (s : ℤ) + LambertDigits.Pisot.Transfer.activeRowsOffset d s j := by
    rw [← hsite, LambertDigits.Pisot.Transfer.active_rows_offset_source_identity hd'0
      (mem_Ioc.mp hd').2 (Nat.ModEq.refl s) j']
    exact dvd_mul_right _ _
  have he := signedRoughUniqueDilation hd hd' hrough hdiv
  refine ⟨he, ?_⟩
  subst d'
  have hdZ : (d : ℤ) ≠ 0 := by exact_mod_cast hd0.ne'
  simpa only [LambertDigits.Pisot.Transfer.activeRowsOffset, add_right_inj,
    mul_right_inj' hdZ] using hsite

/-- Paper: lem:unshared (Lemma F.7), roughness transfers using only
the congruence of the original source point, without rounding N. -/
theorem signedRoughAtCongruentSource {D d n s : ℕ} {j : ℤ}
    (hd : 0 < d) (hdD : d ≤ D)
    (hns : Nat.ModEq (LambertDigits.Foundations.Entropy.frameworkModulus D) n s)
    (hrough : signedRowRough D d s j) : signedRowRough D d n j := by
  intro p hp hpD hdiv
  exact hrough p hp hpD
    ((LambertDigits.Pisot.Transfer.active_rows_value_small_prime_division hd hdD hns hp hpD j).mp hdiv)

/-- Paper: lem:unshared (Lemma F.7), every point of the literal real
AP source has a rough cofactor m_d+j. -/
theorem signedRoughAtRealSource {N : ℝ} {D d n s : ℕ} {j : ℤ}
    (hd : d ∈ Ioc (D / 2) D)
    (hn : n ∈ LambertDigits.Arithmetic.Model.initialClass N (LambertDigits.Foundations.Entropy.frameworkModulus D) s)
    (hrough : signedRowRough D d s j) : signedRowRough D d n j := by
  have hd0 : 0 < d := by have := (mem_Ioc.mp hd).1; omega
  exact signedRoughAtCongruentSource hd0 (mem_Ioc.mp hd).2
    (mem_filter.mp hn).2 hrough

/-- Paper: lem:unshared (Lemma F.7), the actual deterministic small
active-prime correction is zero at a rough signed row. -/
theorem signedRoughRowCorrectionZero (P₀ : Set ℕ) {D d s : ℕ} {j : ℤ}
    (hrough : signedRowRough D d s j) : rowActiveCorrection P₀ D d s j = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.filter_eq_empty_iff.mpr
  intro p hp hmem
  exact hrough p (Nat.mem_primesLE.mp hp).2 (Nat.mem_primesLE.mp hp).1 hmem.2

/-- Paper: lem:unshared (Lemma F.7), gamma at the actual physical
offset is zero; the decoder and correction are the existing ones. -/
theorem signedRoughOffsetCorrectionZero (P₀ : Set ℕ) {D d s : ℕ} {j : ℤ}
    (hd : 0 < d) (hrough : signedRowRough D d s j) :
    offsetActiveCorrection P₀ D d s (LambertDigits.Pisot.Transfer.activeRowsOffset d s j) = 0 := by
  rw [offsetActiveCorrectionOfRow P₀ D hd]
  exact signedRoughRowCorrectionZero P₀ hrough

/-- Paper: lem:unshared (Lemma F.7), all three literal conclusions
on the unchanged real source, including the actual gamma. -/
theorem unsharedRealSources (P₀ : Set ℕ) (N : ℝ) {D d s : ℕ} {j : ℤ}
    (hd : d ∈ Ioc (D / 2) D) (hrough : signedRowRough D d s j) :
    (∀ d' ∈ Ioc (D / 2) D,
      (d' : ℤ) ∣ (s : ℤ) + LambertDigits.Pisot.Transfer.activeRowsOffset d s j → d' = d) ∧
    (∀ n ∈ LambertDigits.Arithmetic.Model.initialClass N (LambertDigits.Foundations.Entropy.frameworkModulus D) s,
      signedRowRough D d n j) ∧
    offsetActiveCorrection P₀ D d s (LambertDigits.Pisot.Transfer.activeRowsOffset d s j) = 0 := by
  have hd0 : 0 < d := by have := (mem_Ioc.mp hd).1; omega
  exact ⟨fun _ hd' hdiv => signedRoughUniqueDilation hd hd' hrough hdiv,
    fun _ hn => signedRoughAtRealSource hd hn hrough,
    signedRoughOffsetCorrectionZero P₀ hd0 hrough⟩

end LambertDigits.Foundations.Analytic
