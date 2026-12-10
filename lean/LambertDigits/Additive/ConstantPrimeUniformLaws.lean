import LambertDigits.Additive.PhaseAtomUniform

/-! # Common multiplicity thresholds for prefix phases and Poisson mixtures -/
noncomputable section
open Filter Finset LambertDigits.Arithmetic.Model LambertDigits.Additive.Model
open scoped Classical BigOperators Topology
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)),
the literal positive-prefix mass of each output residue class tends to one
under its phase normalization, at every real cutoff. -/
theorem phasePrefixOneTendsto {g : ℕ} (hg : 0<g) (b : Fin g) :
    Tendsto (fun X : ℝ => (g : ℝ)/X*
      (prefixCount (fun m => m%g=b.val) X : ℝ)) atTop (𝓝 1) := by
  have hgR : (g : ℝ)≠0 := by exact_mod_cast hg.ne'
  have hd : Tendsto (fun Y : ℝ =>
      (dyadicCount (fun m => m%g=b.val) Y : ℝ)/Y)
      atTop (𝓝 (1/(g : ℝ))) := by
    apply ((phaseDyadicOneTendsto hg b).div_const (g : ℝ)).congr'
    filter_upwards [] with Y
    rw [phaseDyadicOneEqClass]
    have hc : initialClass Y g b.val =
        (Ioc ⌊Y⌋₊ ⌊2*Y⌋₊).filter (fun m => m%g=b.val) := by
      ext m
      simp [initialClass,sample,Nat.ModEq,Nat.mod_eq_of_lt b.isLt]
    rw [hc]
    unfold dyadicCount
    field_simp
    congr 1
    apply congrArg (fun s : Finset ℕ => (s.card : ℝ))
    ext m
    simp
  have hp := (LambertDigits.Correlation.Natural.natFrequencyReal_tendsto_of_dyadic
    (fun m => m%g=b.val) (1/(g : ℝ)) hd).const_mul (g : ℝ)
  have ht : (g : ℝ)*(1/(g : ℝ))=1 := by field_simp
  rw [ht] at hp
  apply hp.congr'
  filter_upwards [] with X
  unfold LambertDigits.Correlation.Natural.natFrequencyReal
  ring

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)),
pointwise prefix phase atom limits of a probability law have a single
threshold for every multiplicity. The finite total mass is the actual
residue-class count, including phases with limiting intensity zero. -/
theorem phasePrefixAtomsUniformOfPointwise (w : ℕ → ℕ) {g : ℕ} (hg : 0<g)
    (b : Fin g) (p : ℕ → ℝ) (hp0 : ∀ v, 0≤p v) (hp : HasSum p 1)
    (hpoint : ∀ v : ℕ,
      Tendsto (fun X : ℝ => (g : ℝ)/X*(phasePrefixAtomCount w g b v X : ℝ))
        atTop (𝓝 (p v))) (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ X : ℝ in atTop, ∀ v : ℕ,
      |(g : ℝ)/X*(phasePrefixAtomCount w g b v X : ℝ)-p v|<ε := by
  apply uniformAtomsOfPointwise
    (fun X v => (g : ℝ)/X*(phasePrefixAtomCount w g b v X : ℝ))
    (fun X => (g : ℝ)/X*(prefixCount (fun m => m%g=b.val) X : ℝ)) p
    hp0 hp _ _ (phasePrefixOneTendsto hg b) hpoint ε hε
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX v
    positivity
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX T
    have h := mul_le_mul_of_nonneg_left
      (phaseAtomSumLeClassCount w g b (Icc 1 ⌊X⌋₊) T)
      (show 0≤(g : ℝ)/X by positivity)
    simp only [mul_sum] at h
    unfold phasePrefixAtomCount prefixCount
    convert h using 1
    · apply sum_congr rfl
      intro v hv
      congr 1
      apply congrArg (fun s : Finset ℕ => (s.card : ℝ))
      ext m
      simp
    · congr 1
      apply congrArg (fun s : Finset ℕ => (s.card : ℝ))
      ext m
      simp

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)),
all original natural-prefix phase atoms use one threshold independent
of both the residue class and the multiplicity. -/
theorem constantPrimeNaturalAtomsUniform (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    {w : ℕ → ℕ} (hw : additive w) {c : ℕ} (hc : 0<c)
    (hprime : ∀ p : ℕ, p.Prime → w p=c) (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ X : ℝ in atTop, ∀ b : Fin c, ∀ v : ℕ,
      |(c : ℝ)/X*(phasePrefixAtomCount w c b v X : ℝ)-phasePoissonAtom w c b v|<ε := by
  have hs : Summable (primeResidueErrorWeight w c) := by
    rw [constantPrimeResidueErrorZero w c hprime]
    exact summable_zero
  apply Filter.eventually_all.mpr
  intro b
  have hr : 0≤(c : ℝ)*shiftResidueDensity w c b :=
    mul_nonneg (Nat.cast_nonneg _) (shiftResidueDensityBounds hw hc hs b).1
  apply phasePrefixAtomsUniformOfPointwise w hc b (phasePoissonAtom w c b)
    (fun v => by unfold phasePoissonAtom poissonAtomValue; positivity)
    (phasePoissonAtomHasSum hw hc hs b)
    (fun v => constantPrimeNaturalPhaseAtoms hAS hw hc hprime b v) ε hε

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)),
equal mixing of the finitely many phase errors preserves their common
upper bound. -/
theorem phaseAverageAbsLe {g : ℕ} (hg : 0<g) (a p : Fin g → ℝ)
    (δ : ℝ) (h : ∀ b : Fin g, |a b-p b|≤δ) :
    |(∑ b : Fin g, a b)/(g : ℝ)-(∑ b : Fin g, p b)/(g : ℝ)|≤δ := by
  have hgR : (0 : ℝ)<g := by exact_mod_cast hg
  rw [←sub_div,←sum_sub_distrib,abs_div,abs_of_pos hgR]
  apply (div_le_iff₀ hgR).mpr
  calc
    |∑ b : Fin g, (a b-p b)| ≤ ∑ b : Fin g, |a b-p b| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _b : Fin g, δ := sum_le_sum (fun b _ => h b)
    _ = δ*(g : ℝ) := by simp [mul_comm]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)),
the literal prefix phase atoms partition the unrestricted atom. -/
theorem phasePrefixAtomCountSum (w : ℕ → ℕ) {g : ℕ} (hg : 0<g)
    (v : ℕ) (X : ℝ) :
    (∑ b : Fin g, (phasePrefixAtomCount w g b v X : ℝ)) =
      (prefixCount (fun m => H w m=v) X : ℝ) := by
  unfold phasePrefixAtomCount prefixCount
  convert phasePartitionCount (Icc 1 ⌊X⌋₊) (fun m => H w m=v) hg using 1
  · apply sum_congr rfl
    intro b hb
    apply congrArg (fun s : Finset ℕ => (s.card : ℝ))
    ext m
    simp

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)),
the unrestricted dyadic Poisson mixture has one threshold for all
multiplicities, after removal of the fixed prime-power truncations. -/
theorem constantPrimeDyadicMixtureUniform (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    {w : ℕ → ℕ} (hw : additive w) {c : ℕ} (hc : 0<c)
    (hprime : ∀ p : ℕ, p.Prime → w p=c) (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ Y : ℝ in atTop, ∀ v : ℕ,
      |(((Ioc ⌊Y⌋₊ ⌊2*Y⌋₊).filter (fun m => H w m=v)).card : ℝ)/Y-
        (∑ b : Fin c, phasePoissonAtom w c b v)/(c : ℝ)|<ε := by
  have hcR : (c : ℝ)≠0 := by exact_mod_cast hc.ne'
  filter_upwards [constantPrimeDyadicAtomsUniform hAS hw hc hprime
    (ε/2) (by positivity)] with Y hY v
  have h := phaseAverageAbsLe hc
    (fun b => (c : ℝ)/Y*(phaseDyadicAtomCount w c b v Y : ℝ))
    (fun b => phasePoissonAtom w c b v) (ε/2) (fun b => (hY b v).le)
  rw [←mul_sum,phaseDyadicAtomCountSum w hc v Y] at h
  have he (x : ℝ) : ((c : ℝ)/Y*x)/(c : ℝ)=x/Y := by field_simp
  rw [he] at h
  exact h.trans_lt (by linarith)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)),
the unrestricted natural-prefix Poisson mixture has one threshold for
all multiplicities at the original source and at every real cutoff. -/
theorem constantPrimeNaturalMixtureUniform (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    {w : ℕ → ℕ} (hw : additive w) {c : ℕ} (hc : 0<c)
    (hprime : ∀ p : ℕ, p.Prime → w p=c) (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ X : ℝ in atTop, ∀ v : ℕ,
      |LambertDigits.Correlation.Natural.natFrequencyReal (fun m => H w m=v) X-
        (∑ b : Fin c, phasePoissonAtom w c b v)/(c : ℝ)|<ε := by
  have hcR : (c : ℝ)≠0 := by exact_mod_cast hc.ne'
  filter_upwards [constantPrimeNaturalAtomsUniform hAS hw hc hprime
    (ε/2) (by positivity)] with X hX v
  have h := phaseAverageAbsLe hc
    (fun b => (c : ℝ)/X*(phasePrefixAtomCount w c b v X : ℝ))
    (fun b => phasePoissonAtom w c b v) (ε/2) (fun b => (hX b v).le)
  rw [←mul_sum,phasePrefixAtomCountSum w hc v X] at h
  have he (x : ℝ) : ((c : ℝ)/X*x)/(c : ℝ)=x/X := by field_simp
  rw [he] at h
  exact h.trans_lt (by linarith)

end LambertDigits.Additive
#print axioms LambertDigits.Additive.constantPrimeNaturalAtomsUniform
#print axioms LambertDigits.Additive.constantPrimeDyadicMixtureUniform
#print axioms LambertDigits.Additive.constantPrimeNaturalMixtureUniform
