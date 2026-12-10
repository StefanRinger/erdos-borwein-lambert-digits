import LambertDigits.Profiles.Adaptive.PositiveTailActual

/-! # The entire infinite tail at the genuine adaptive ceiling reads -/
noncomputable section
open Filter Finset Real
open scoped Classical Topology BigOperators
namespace LambertDigits.Profiles.Adaptive.Adaptive
open LambertDigits.Averages LambertDigits.Foundations.Entropy PositiveSource PositiveTail
set_option backward.isDefEq.respectTransparency false

/-- Paper: prop:positive (Proposition F.32), the actual positive ceiling read retains its integer value.
-/
theorem readNumberCast {s : ℕ → ℝ} {Y : ℝ} (hY : 0 < Y)
    (hN : 2*(frameworkModulus (dilation s Y) : ℝ) ≤ sampleScale s Y)
    {d : ℕ} (hhalf : (dilation s Y : ℝ)/2 < (d : ℝ))
    {an : ReadPoint s Y} (han : an ∈ (readSample s Y hN).s) (j : ℕ) :
    ((readNumber d j an.2 : ℕ) : ℤ) = readCeilingPosition d j an.2 := by
  have hb := mixtureReadSupportRaw (framework_modulus_pos _) hN hY rfl hhalf j han
  exact Int.natAbs_of_nonneg hb.1.le

/-- Paper: prop:positive (Proposition F.32), every shifted read has the actual point-mass bound 2/Y, including all far shifts.
-/
theorem shiftedReadNumberPointMass {s : ℕ → ℝ} {Y : ℝ} (hY : 0 < Y)
    (hN : 2*(frameworkModulus (dilation s Y) : ℝ) ≤ sampleScale s Y)
    {d : ℕ} (hd : 0 < d) (hdD : d ≤ dilation s Y)
    (hhalf : (dilation s Y : ℝ)/2 < (d : ℝ)) (j k : ℕ) :
    (readSample s Y hN).law (fun an => readNumber d 0 an.2+j) k ≤ 2/Y := by
  have he : (readSample s Y hN).law (fun an => readNumber d 0 an.2+j) k =
      (readSample s Y hN).law (fun an => readCeilingPosition d j an.2) (k : ℤ) := by
    unfold Sample.law
    congr 1
    apply filter_congr
    intro an han
    have hc := readNumberCast hY hN hhalf han 0
    simp only [readCeilingPosition,Nat.cast_zero,Int.add_zero] at hc
    change readNumber d 0 an.2+j=k ↔ ⌈(an.2 : ℝ)/(d : ℝ)⌉+(j : ℤ)=(k : ℤ)
    omega
  rw [he]
  exact mixtureReadPointMassScaleBound (framework_modulus_pos _) hN hd hdD hY rfl j k

/-- Paper: prop:positive (Proposition F.32), the exact tail mean bound on the actual residue-mixture source, uniformly for every genuine dilation row.
-/
theorem readProfileTailMeanBound {f : ℕ → ℕ} (hf : IsFactorCount f)
    {ψ : ℕ → ℤ} {C : ℝ} (hC : 0 ≤ C)
    (hψ : ∀ h : ℕ, |(ψ h : ℝ)| ≤ C*(2 : ℝ)^h)
    {B K J : ℕ} (hB : 2 ≤ B) (hKJ : K ≤ J)
    {s : ℕ → ℝ} {Y : ℝ} (hY : 1 ≤ Y) (hJ : (J : ℝ)+1 ≤ Y)
    (hN : 2*(frameworkModulus (dilation s Y) : ℝ) ≤ sampleScale s Y)
    {d : ℕ} (hd : 0 < d) (hdD : d ≤ dilation s Y)
    (hhalf : (dilation s Y : ℝ)/2 < (d : ℝ)) :
    (readSample s Y hN).mean (fun an =>
      |Window.profileTail B f ψ (readNumber d 0 an.2) K|) ≤
      (10*C*factorCountMeanConstant*(log (10*Y))^2)/(B : ℝ)^K+
        C*(4*Y+(J : ℝ)+3)/(B : ℝ)^J := by
  apply actualProfileTailMeanBound (readSample s Y hN)
    (fun an => readNumber d 0 an.2) hf hC hψ hB hKJ hY hJ
  · intro an han
    have hb := mixtureReadSupportRaw (framework_modulus_pos _) hN
      (by linarith : 0 < Y) rfl hhalf 0 han
    have hc := readNumberCast (by linarith : 0 < Y) hN hhalf han 0
    have he : (readNumber d 0 an.2 : ℝ)=(readCeilingPosition d 0 an.2 : ℝ) := by
      simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z : ℝ)) hc
    refine ⟨by omega, ?_⟩
    rw [he]
    simpa only [Nat.cast_zero,add_zero] using hb.2
  · exact shiftedReadNumberPointMass (by linarith : 0 < Y) hN hd hdD hhalf

end LambertDigits.Profiles.Adaptive.Adaptive
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.readNumberCast
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.shiftedReadNumberPointMass
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.readProfileTailMeanBound
