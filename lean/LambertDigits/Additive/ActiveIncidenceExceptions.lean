import LambertDigits.Additive.ActiveRemainderBounds
import LambertDigits.Additive.ResidueExceptionMass

/-! # Incidence-wise phase exceptions on the literal ceiling sources

The AP class is never fixed before averaging. A prefix estimate is pulled
back through each actual ceiling map, and only then summed over source
incidences. No union over the growing offset set occurs in this file.
-/
noncomputable section
open Filter Finset Real
open scoped Classical Topology BigOperators
namespace LambertDigits.Additive.Active
open LambertDigits.Arithmetic.Model
set_option backward.isDefEq.respectTransparency false

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), each exceptional positive-prefix source has at most d preimages under the shifted ceiling map. -/
theorem shiftedCeilingExceptionCardLe (E : ℕ → Prop) {δ : ℝ}
    (hprefix : ∀ V : ℕ, (((Ioc 0 V).filter E).card : ℝ) ≤ (V : ℝ) * δ)
    (S : Finset ℕ) {d : ℕ} (hd : 0 < d) (j V : ℕ)
    (hsource : ∀ n ∈ S, 0 < coverIndex d n + j ∧ coverIndex d n + j ≤ V) :
    ((S.filter (fun n => E (coverIndex d n + j))).card : ℝ) ≤ (d : ℝ) * V * δ := by
  let B := S.filter (fun n => E (coverIndex d n + j))
  let R := (Ioc 0 V).filter E
  have hmaps : ∀ n ∈ B, coverIndex d n + j ∈ R := by
    intro n hn
    exact mem_filter.mpr ⟨mem_Ioc.mpr (hsource n (mem_filter.mp hn).1),(mem_filter.mp hn).2⟩
  have hsum : B.card = ∑ m ∈ R, (B.filter (fun n => coverIndex d n + j = m)).card :=
    card_eq_sum_card_fiberwise hmaps
  have hcard : B.card ≤ R.card * d := by
    rw [hsum]
    calc
      _ ≤ ∑ _m ∈ R, d := by
        apply sum_le_sum
        intro m hm
        have hsub : B.filter (fun n => coverIndex d n + j = m) ⊆
            S.filter (fun n => coverIndex d n = m-j) := by
          intro n hn
          have he := (mem_filter.mp hn).2
          exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hn).1).1,by omega⟩
        exact (card_le_card hsub).trans (card_cover_fiber_le S hd (m-j))
      _ = _ := by simp
  have hcardR : (B.card : ℝ) ≤ (R.card : ℝ) * d := by exact_mod_cast hcard
  change (B.card : ℝ) ≤ _
  calc
    _ ≤ (R.card : ℝ) * d := hcardR
    _ ≤ ((V : ℝ) * δ) * d := mul_le_mul_of_nonneg_right (hprefix V) (Nat.cast_nonneg d)
    _ = _ := by ring

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the actual shifted ceiling source stays in its true positive prefix. -/
theorem shiftedCeilingSourceBounds {N : ℝ} {d n j : ℕ} (hd : 0 < d)
    (hn : n ∈ sample N) (hshift : (d : ℝ) * (j+1 : ℝ) ≤ N) :
    0 < coverIndex d n+j ∧ coverIndex d n+j ≤ ⌊3*N/(d : ℝ)⌋₊ := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hn0 : 0 < n := by have := (mem_Ioc.mp hn).1; omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hN0 : 0 ≤ N := (mul_nonneg hdR.le (by positivity)).trans hshift
  have hnup : (n : ℝ) ≤ 2*N :=
    (by exact_mod_cast (mem_Ioc.mp hn).2 : (n : ℝ) ≤ (⌊2*N⌋₊ : ℝ)).trans
      (Nat.floor_le (by positivity))
  have hceil0 : 0 < coverIndex d n := Nat.ceil_pos.mpr (div_pos hnR hdR)
  have hceil : (coverIndex d n : ℝ) ≤ (n : ℝ)/d+1 := (Nat.ceil_lt_add_one (by positivity)).le
  refine ⟨by omega,?_⟩
  apply (Nat.le_floor_iff (by positivity : 0 ≤ 3*N/(d : ℝ))).mpr
  rw [Nat.cast_add,le_div_iff₀ hdR]
  have hm := mul_le_mul_of_nonneg_right hceil hdR.le
  have hcancel : (n : ℝ)/d * d = n := div_mul_cancel₀ _ (ne_of_gt hdR)
  nlinarith

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), a uniform positive-prefix exception pulls back to at most six times its density under the unchanged AP source. -/
theorem sampleShiftedCeilingExceptionLe (E : ℕ → Prop) {δ N : ℝ} {Q d : ℕ}
    (hδ : 0 ≤ δ)
    (hprefix : ∀ V : ℕ, (((Ioc 0 V).filter E).card : ℝ) ≤ (V : ℝ) * δ)
    (hQ : 0 < Q) (hN : 4*(Q : ℝ) ≤ N) (hd : 0 < d) (j : ℕ)
    (hshift : (d : ℝ) * (j+1 : ℝ) ≤ N) :
    samplesMean N Q (fun n => if E (coverIndex d n+j) then (1 : ℝ) else 0) ≤ 6*δ := by
  have hQR : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hN0 : 0 < N := by linarith
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hcard := shiftedCeilingExceptionCardLe E hprefix (sample N) hd j ⌊3*N/(d : ℝ)⌋₊
    (fun n hn => shiftedCeilingSourceBounds hd hn hshift)
  have hfloor : (⌊3*N/(d : ℝ)⌋₊ : ℝ) ≤ 3*N/(d : ℝ) := Nat.floor_le (by positivity)
  rw [← sum_point_mass_mul hQ]
  calc
    _ = ∑ n ∈ (sample N).filter (fun n => E (coverIndex d n+j)), pointMass N Q n := by
      simp only [sum_filter,mul_ite,mul_one,mul_zero]
    _ ≤ ((sample N).filter (fun n => E (coverIndex d n+j))).card * (2/N) := by
      calc
        _ ≤ ∑ _n ∈ (sample N).filter (fun n => E (coverIndex d n+j)), (2/N) :=
          sum_le_sum (fun n hn => point_mass_le_two_div hQ hN)
        _ = _ := by simp
    _ ≤ ((d : ℝ) * ⌊3*N/(d : ℝ)⌋₊ * δ) * (2/N) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ ≤ ((d : ℝ) * (3*N/(d : ℝ)) * δ) * (2/N) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfloor hdR.le) hδ
    _ = 6*δ := by field_simp; ring

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the genuine active reading geometry satisfies the free ceiling-source condition uniformly in each actual incidence. -/
theorem activeIncidenceShiftBound {w : ℕ → ℕ}
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w))
    {C' : ℝ} (hC' : 0 ≤ C') {g : ℕ} (hg : 0 < g) :
    ∀ᶠ Y : ℝ in atTop, ∀ d j : ℕ, d ≤ dilation w Y →
      j ≤ wordLength w C' g Y + margin w C' Y →
      (d : ℝ) * (j+1 : ℝ) ≤ sampleScale w Y := by
  filter_upwards [offsetsLeSample hdiv hC' hg] with Y hT d j hd hj
  have ht : d*(j+1) ∈ offsets w C' g Y := by
    apply mem_range.mpr
    exact Nat.lt_succ_of_le (Nat.mul_le_mul hd (by omega))
  simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one] using hT (d*(j+1)) ht

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), a positive-prefix fraction bound is the corresponding exact counting bound, including the empty prefix. -/
theorem prefixCountLeOfFractionLe (E : ℕ → Prop) {δ : ℝ}
    (hfraction : ∀ V : ℕ, (((Ioc 0 V).filter E).card : ℝ)/(V : ℝ) ≤ δ) :
    ∀ V : ℕ, (((Ioc 0 V).filter E).card : ℝ) ≤ (V : ℝ)*δ := by
  intro V
  by_cases hV : V = 0
  · simp [hV]
  · have hV0 : (0 : ℝ) < V := by exact_mod_cast Nat.pos_of_ne_zero hV
    simpa only [mul_comm] using (div_le_iff₀ hV0).mp (hfraction V)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the fixed wild prime-power cutoff costs at most six times its actual prefix error at each genuine ceiling incidence. -/
theorem sampleWildIncidenceLe (P k : ℕ) {N : ℝ} {Q d : ℕ}
    (hQ : 0 < Q) (hN : 4*(Q : ℝ) ≤ N) (hd : 0 < d) (j : ℕ)
    (hshift : (d : ℝ)*(j+1 : ℝ) ≤ N) :
    samplesMean N Q (fun n => if LambertDigits.Binary.badType P k (coverIndex d n+j) then (1 : ℝ) else 0)
      ≤ 6*LambertDigits.Binary.badTypeError P k :=
  sampleShiftedCeilingExceptionLe _ (LambertDigits.Binary.badTypeError_nonneg P k)
    (LambertDigits.Binary.badType_prefix_count_le P k) hQ hN hd j hshift

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the thin prime phase error costs at most six times its actual reciprocal tail at each genuine ceiling incidence. -/
theorem sampleThinIncidenceLe (w : ℕ → ℕ) (g P : ℕ)
    (hs : Summable (primeResidueErrorWeight w g)) {N : ℝ} {Q d : ℕ}
    (hQ : 0 < Q) (hN : 4*(Q : ℝ) ≤ N) (hd : 0 < d) (j : ℕ)
    (hshift : (d : ℝ)*(j+1 : ℝ) ≤ N) :
    samplesMean N Q (fun n => if exceptionalPrimeSource w g P (coverIndex d n+j) then (1 : ℝ) else 0)
      ≤ 6*primeResidueErrorTail w g P :=
  sampleShiftedCeilingExceptionLe _ ((primeResidueErrorNonneg w g).2 P)
    (prefixCountLeOfFractionLe _ (fun V => exceptionalPrimeSourceFractionBound w g P V hs))
    hQ hN hd j hshift

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the literal union of the fixed wild and thin prime phase exceptions. -/
def phaseSourceException (w : ℕ → ℕ) (g P k n : ℕ) : Prop :=
  LambertDigits.Binary.badType P k n ∨ exceptionalPrimeSource w g P n

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the union retains the exact uniform positive-prefix error. -/
theorem phaseSourceExceptionPrefixCount (w : ℕ → ℕ) (g P k : ℕ)
    (hs : Summable (primeResidueErrorWeight w g)) (V : ℕ) :
    (((Ioc 0 V).filter (phaseSourceException w g P k)).card : ℝ) ≤
      (V : ℝ)*(LambertDigits.Binary.badTypeError P k + primeResidueErrorTail w g P) := by
  apply prefixCountLeOfFractionLe
  intro Z
  convert residueExceptionFractionBound w g P k Z hs using 2
  congr 2
  ext n
  simp only [mem_filter,phaseSourceException]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the union of the two literal phase exceptions has no offset-union factor. -/
theorem samplePhaseExceptionIncidenceLe (w : ℕ → ℕ) (g P k : ℕ)
    (hs : Summable (primeResidueErrorWeight w g)) {N : ℝ} {Q d : ℕ}
    (hQ : 0 < Q) (hN : 4*(Q : ℝ) ≤ N) (hd : 0 < d) (j : ℕ)
    (hshift : (d : ℝ)*(j+1 : ℝ) ≤ N) :
    samplesMean N Q (fun n => if phaseSourceException w g P k (coverIndex d n+j)
        then (1 : ℝ) else 0)
      ≤ 6*(LambertDigits.Binary.badTypeError P k + primeResidueErrorTail w g P) :=
  sampleShiftedCeilingExceptionLe _
    (add_nonneg (LambertDigits.Binary.badTypeError_nonneg P k) ((primeResidueErrorNonneg w g).2 P))
    (phaseSourceExceptionPrefixCount w g P k hs) hQ hN hd j hshift

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the literal full incidence count affected by a source event. -/
def fullIncidenceExceptionCount (E : ℕ → Prop) (ds : Finset ℕ) (L n : ℕ) : ℕ :=
  ((ds.product (Icc 1 L)).filter (fun dj => E (coverIndex dj.1 n+dj.2))).card

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), summing actual incidences costs only their number times the prefix error, never the number of offsets. -/
theorem sampleIncidenceExceptionCountLe (E : ℕ → Prop) {δ N : ℝ} {Q : ℕ}
    (hδ : 0 ≤ δ)
    (hprefix : ∀ V : ℕ, (((Ioc 0 V).filter E).card : ℝ) ≤ (V : ℝ)*δ)
    (hQ : 0 < Q) (hN : 4*(Q : ℝ) ≤ N) (ds : Finset ℕ) (L : ℕ)
    (hpos : ∀ d ∈ ds, 0 < d)
    (hshift : ∀ d ∈ ds, (d : ℝ)*(L+1 : ℝ) ≤ N) :
    samplesMean N Q (fun n => (fullIncidenceExceptionCount E ds L n : ℝ))
      ≤ (ds.card : ℝ)*L*(6*δ) := by
  have hcount (n : ℕ) : (fullIncidenceExceptionCount E ds L n : ℝ) =
      ∑ dj ∈ ds.product (Icc 1 L), if E (coverIndex dj.1 n+dj.2) then (1 : ℝ) else 0 := by
    simp only [fullIncidenceExceptionCount,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  rw [← sum_point_mass_mul hQ]
  simp_rw [hcount,Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _dj ∈ ds.product (Icc 1 L), (6*δ) := by
      apply sum_le_sum
      intro dj hdj
      have hd : dj.1 ∈ ds := (mem_product.mp hdj).1
      have hj : dj.2 ≤ L := (mem_Icc.mp (mem_product.mp hdj).2).2
      rw [sum_point_mass_mul hQ]
      apply sampleShiftedCeilingExceptionLe E hδ hprefix hQ hN (hpos dj.1 hd) dj.2
      exact (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.add_le_add_right hj 1)
        (Nat.cast_nonneg dj.1)).trans (hshift dj.1 hd)
    _ = _ := by simp

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the prefix-exception bound holds uniformly on the actual active dilation and reading ranges through all real scales. -/
theorem activeIncidenceExceptionCountLe (E : ℕ → Prop) {δ : ℝ} (hδ : 0 ≤ δ)
    (hprefix : ∀ V : ℕ, (((Ioc 0 V).filter E).card : ℝ) ≤ (V : ℝ)*δ)
    {w : ℕ → ℕ} (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w))
    {C' : ℝ} (hC' : 0 ≤ C') {g : ℕ} (hg : 0 < g) :
    ∀ᶠ Y : ℝ in atTop, ∀ ds : Finset ℕ, ∀ L : ℕ,
      (∀ d ∈ ds, 0 < d ∧ d ≤ dilation w Y) →
      L ≤ wordLength w C' g Y + margin w C' Y →
      samplesMean (sampleScale w Y) (modulus w Y)
        (fun n => (fullIncidenceExceptionCount E ds L n : ℝ)) ≤ (ds.card : ℝ)*L*(6*δ) := by
  filter_upwards [sourceModulusSmall hdiv,activeIncidenceShiftBound hdiv hC' hg]
    with Y hN hshift ds L hd hL
  exact sampleIncidenceExceptionCountLe E hδ hprefix (modulusPos w Y) hN ds L
    (fun d hdmem => (hd d hdmem).1) (fun d hdmem => hshift d L (hd d hdmem).2 hL)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), all actual retained dilation incidences obey the same phase-exception bound without an offset factor. -/
theorem activeDilationPhaseExceptionCountLe {w : ℕ → ℕ}
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w))
    {C' : ℝ} (hC' : 0 ≤ C') {g : ℕ} (hg : 0 < g)
    (hs : Summable (primeResidueErrorWeight w g)) (η : ℝ) (P k : ℕ) :
    ∀ᶠ Y : ℝ in atTop, ∀ L : ℕ, L ≤ wordLength w C' g Y + margin w C' Y →
      samplesMean (sampleScale w Y) (modulus w Y)
        (fun n => (fullIncidenceExceptionCount
          (phaseSourceException w g P k)
          (dilations (dilation w Y) η) L n : ℝ)) ≤
        ((dilations (dilation w Y) η).card : ℝ)*L*
          (6*(LambertDigits.Binary.badTypeError P k + primeResidueErrorTail w g P)) := by
  filter_upwards [activeIncidenceExceptionCountLe
    (phaseSourceException w g P k)
    (add_nonneg (LambertDigits.Binary.badTypeError_nonneg P k) ((primeResidueErrorNonneg w g).2 P))
    (phaseSourceExceptionPrefixCount w g P k hs)
    hdiv hC' hg] with Y hY L hL
  exact hY (dilations (dilation w Y) η) L
    (fun d hd => ⟨dilations_pos hd,dilations_le hd⟩) hL

end LambertDigits.Additive.Active
#print axioms LambertDigits.Additive.Active.sampleShiftedCeilingExceptionLe
#print axioms LambertDigits.Additive.Active.sampleIncidenceExceptionCountLe
