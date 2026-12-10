import LambertDigits.Thin.SparseWindow
import LambertDigits.Thin.SparseAsymptotics

/-! # The three actual exceptional events of Lemma

The selection variables and window offsets are integers. Transfer to the
natural indices of `fullDivisorSum` is performed only at the positions
proved positive here.
-/

noncomputable section
open Filter Finset
open scoped BigOperators Topology Classical

namespace LambertDigits.Thin
open LambertDigits.Applications.Classical LambertDigits.Averages

def sparseWindowOffsets (L₁ L₂ : ℕ) : Finset ℤ :=
  (Icc (-(L₁ : ℤ)) (L₂ : ℤ)).filter fun i => i ≠ 0

def sparseBadOne (c : ℕ → ℤ) (M L₁ L₂ : ℕ) (N : ℤ) : Prop :=
  ∃ a ∈ residualSupport c M, ∃ i ∈ sparseWindowOffsets L₁ L₂, (a : ℤ) ∣ N + i

def sparseBadTwo (c : ℕ → ℤ) (M b : ℕ) (N : ℤ) : Prop :=
  ∃ a ∈ residualSupport c M, a ≠ b ∧ (a : ℤ) ∣ N

def sparseBadThree (c : ℕ → ℤ) (M L₁ L₂ : ℕ) (N' : ℤ) : Prop :=
  ∃ a ∈ residualSupport c M,
    (a : ℤ) ∣ N' ∨ ∃ i ∈ sparseWindowOffsets L₁ L₂, (a : ℤ) ∣ N' + i

@[simp] theorem mem_sparseWindowOffsets {L₁ L₂ : ℕ} {i : ℤ} :
    i ∈ sparseWindowOffsets L₁ L₂ ↔ -(L₁ : ℤ) ≤ i ∧ i ≤ (L₂ : ℤ) ∧ i ≠ 0 := by
  simp only [sparseWindowOffsets, mem_filter, mem_Icc, and_assoc]

theorem sparseWindowOffsets_card (L₁ L₂ : ℕ) :
    (sparseWindowOffsets L₁ L₂).card = L₁ + L₂ := by
  have h := window_multiples_card L₁ L₂ 1
  simpa only [Nat.cast_one, one_dvd, and_true, Nat.div_one, sparseWindowOffsets] using h

theorem sparseWindowOffsets_dvd_count_le (L₁ L₂ d : ℕ) :
    ((sparseWindowOffsets L₁ L₂).filter (fun i => (d : ℤ) ∣ i)).card ≤ L₁ / d + L₂ / d := by
  have h := window_multiples_card L₁ L₂ d
  simpa only [sparseWindowOffsets, filter_filter] using h.le

/-- In the absence of all three events, the concrete windows force c_b = 0. -/
theorem sparse_three_events_cover {B q : ℕ} (hB : 2 ≤ B) (hq : 1 ≤ q)
    {c : ℕ → ℤ} (hc : IsThin c) (r : ℤ)
    (hx : lambertSeries B c = (r : ℝ) / q)
    {M b X L₁ L₂ : ℕ} {N N' : ℤ}
    (hb : b ∈ residualSupport c M) (hbn : (b : ℤ) ∣ N)
    (hM : N ≡ N' [ZMOD (M : ℤ)])
    (hN : (L₁ : ℤ) + 1 ≤ N) (hN' : (L₁ : ℤ) + 1 ≤ N')
    (hNX : N ≤ X) (hN'X : N' ≤ X)
    (hfirst : 2 * (q : ℝ) * reciprocalCoeffMass c * b < (B : ℝ) ^ (L₁ + 1))
    (hsecond : 2 * (q : ℝ) * reciprocalCoeffMass c * ((X : ℝ) + L₂ + 2) < (B : ℝ) ^ L₂) :
    sparseBadOne c M L₁ L₂ N ∨ sparseBadTwo c M b N ∨ sparseBadThree c M L₁ L₂ N' := by
  by_contra hall
  obtain ⟨hbad1, hbad2, hbad3⟩ := not_or.mp hall |>.imp_right not_or.mp
  have hN0 : 0 ≤ N := by omega
  have hN'0 : 0 ≤ N' := by omega
  have hNat : L₁ + 1 ≤ N.toNat := by omega
  have hNat' : L₁ + 1 ≤ N'.toNat := by omega
  have hcN : (N.toNat : ℤ) = N := Int.toNat_of_nonneg hN0
  have hcN' : (N'.toNat : ℤ) = N' := Int.toNat_of_nonneg hN'0
  have hMN : N.toNat ≡ N'.toNat [MOD M] := by
    apply Int.natCast_modEq_iff.mp
    simpa only [hcN, hcN'] using hM
  have hbnNat : b ∣ N.toNat := by
    rw [← Int.natCast_dvd_natCast, hcN]
    exact hbn
  have hleft : ∀ a ∈ residualSupport c M, a ≠ b → ¬ a ∣ N.toNat := by
    intro a ha hab hd
    have hdZ : (a : ℤ) ∣ N := by simpa only [hcN] using Int.natCast_dvd_natCast.mpr hd
    exact hbad2 ⟨a, ha, hab, hdZ⟩
  have hright : ∀ a ∈ residualSupport c M, ¬ a ∣ N'.toNat := by
    intro a ha hd
    have hdZ : (a : ℤ) ∣ N' := by simpa only [hcN'] using Int.natCast_dvd_natCast.mpr hd
    exact hbad3 ⟨a, ha, Or.inl hdZ⟩
  have hcenter := configuration_center_difference c (by omega : 1 ≤ N.toNat)
    (by omega : 1 ≤ N'.toNat) hMN hb hbnNat hleft hright
  have hzero : ∀ i : ℕ, 1 ≤ i → i ≤ L₁ + L₂ + 1 → i ≠ L₁ + 1 →
      LambertDigits.Pisot.Geometry.fullDivisorSum c (N.toNat - L₁ - 1 + i) =
        LambertDigits.Pisot.Geometry.fullDivisorSum c (N'.toNat - L₁ - 1 + i) := by
    intro i hi hiL hij
    let j : ℤ := (i : ℤ) - L₁ - 1
    have hj : j ∈ sparseWindowOffsets L₁ L₂ := by
      rw [mem_sparseWindowOffsets]
      dsimp [j]
      omega
    have hpos : 1 ≤ N.toNat - L₁ - 1 + i := by omega
    have hpos' : 1 ≤ N'.toNat - L₁ - 1 + i := by omega
    have hcast : ((N.toNat - L₁ - 1 + i : ℕ) : ℤ) = N + j := by dsimp [j]; omega
    have hcast' : ((N'.toNat - L₁ - 1 + i : ℕ) : ℤ) = N' + j := by dsimp [j]; omega
    have hm : N.toNat - L₁ - 1 + i ≡ N'.toNat - L₁ - 1 + i [MOD M] := by
      apply Int.natCast_modEq_iff.mp
      rw [hcast, hcast']
      exact hM.add_right j
    apply configuration_window_eq c hpos hpos' hm
    · intro a ha hd
      have hdZ : (a : ℤ) ∣ N + j := by simpa only [hcast] using Int.natCast_dvd_natCast.mpr hd
      exact hbad1 ⟨a, ha, j, hj, hdZ⟩
    · intro a ha hd
      have hdZ : (a : ℤ) ∣ N' + j := by simpa only [hcast'] using Int.natCast_dvd_natCast.mpr hd
      exact hbad3 ⟨a, ha, Or.inr ⟨j, hj, hdZ⟩⟩
  have hz := sparse_window_forces_zero hB hq hc r hx hb.1 hNat hNat'
    (by omega : N.toNat ≤ X) (by omega : N'.toNat ≤ X) hfirst hsecond hcenter hzero
  exact hb.2.1 hz

end LambertDigits.Thin
