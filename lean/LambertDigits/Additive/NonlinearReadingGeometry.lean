import LambertDigits.Additive.NonlinearReadingLists
import LambertDigits.Additive.ColoredPhaseGeometry

/-! # The finite nonlinear co-degree bound

For two offsets, a common target determines the pair of their bounded
small prime parts.  This pair determines the dilation, without any
linearity or injectivity assumption on the nonlinear transformation.
-/
noncomputable section
open Finset LambertDigits.Arithmetic.Model
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)).
The pair of small parts injectively codes the intersection of two actual
hypothetical nonlinear lists, giving the square co-degree bound. -/
theorem nonlinearRawTargetsCoDegree {transform : ℕ → ℕ} {ds : Finset ℕ}
    (hpos : ∀ d ∈ ds, 0 < d) {x₀ ell L a t t' y y' B : ℕ}
    {κ : ℕ → ℕ → ℕ} {read : ℕ → Prop} (htt' : t ≠ t')
    (large : ℕ → ℕ) (small : ℕ → ℕ → ℕ)
    (hsplit : ∀ d ∈ ds, ∀ v, read v → d ∣ a+v → κ d v=large v+small d v)
    (hsmall : ∀ d ∈ ds, ∀ v, read v → d ∣ a+v → small d v ≤ B) :
    ((nonlinearRawTargets transform ds x₀ ell L a κ read t y) ∩
      (nonlinearRawTargets transform ds x₀ ell L a κ read t' y')).card ≤ (B+1)^2 := by
  let A := (nonlinearRawTargets transform ds x₀ ell L a κ read t y) ∩
    (nonlinearRawTargets transform ds x₀ ell L a κ read t' y')
  let q : ℕ×ℕ → ℤ := fun z =>
    (positionsIndex z.1 a t : ℤ)-(positionsIndex z.1 a t' : ℤ)
  let code : ℕ×ℕ → ℕ×ℕ := fun z => (small z.1 t,small z.1 t')
  have hprod (z : ℕ×ℕ) (hz : z ∈ A) : (z.1 : ℤ)*q z=(t : ℤ)-t' := by
    obtain ⟨_,hd,_,_,j,_,_,hj,_⟩ := memNonlinearRawTargets.mp (mem_inter.mp hz).1
    obtain ⟨_,_,_,_,j',_,_,hj',_⟩ := memNonlinearRawTargets.mp (mem_inter.mp hz).2
    dsimp only [q]
    rw [positions_index_eq (hpos z.1 hd) hj,positions_index_eq (hpos z.1 hd) hj']
    dsimp only [sourceShift] at hj hj'
    have h1 : (remainderShift z.1 a : ℤ)+(z.1 : ℤ)*j=t := by exact_mod_cast hj
    have h2 : (remainderShift z.1 a : ℤ)+(z.1 : ℤ)*j'=t' := by exact_mod_cast hj'
    nlinarith
  have hformula (z : ℕ×ℕ) (hz : z ∈ A) : q z=
      (transform (y'+(large t'+small z.1 t')) : ℤ)-
        transform (y+(large t+small z.1 t)) := by
    obtain ⟨hr,hd,_,_,j,_,_,hj,hland⟩ := memNonlinearRawTargets.mp (mem_inter.mp hz).1
    obtain ⟨hr',_,_,_,j',_,_,hj',hland'⟩ := memNonlinearRawTargets.mp (mem_inter.mp hz).2
    have hdv : z.1 ∣ a+t := hj ▸ dvd_add_source_shift (hpos z.1 hd)
    have hdv' : z.1 ∣ a+t' := hj' ▸ dvd_add_source_shift (hpos z.1 hd)
    rw [hsplit z.1 hd t hr hdv] at hland
    rw [hsplit z.1 hd t' hr' hdv'] at hland'
    dsimp only [q]
    rw [positions_index_eq (hpos z.1 hd) hj,positions_index_eq (hpos z.1 hd) hj']
    omega
  calc
    A.card ≤ ((range (B+1)) ×ˢ (range (B+1))).card := by
      apply card_le_card_of_injOn code
      · intro z hz
        obtain ⟨hr,hd,_,_,j,_,_,hj,_⟩ := memNonlinearRawTargets.mp (mem_inter.mp hz).1
        obtain ⟨hr',_,_,_,j',_,_,hj',_⟩ := memNonlinearRawTargets.mp (mem_inter.mp hz).2
        have h1 := hsmall z.1 hd t hr (hj ▸ dvd_add_source_shift (hpos z.1 hd))
        have h2 := hsmall z.1 hd t' hr' (hj' ▸ dvd_add_source_shift (hpos z.1 hd))
        exact mem_product.mpr ⟨mem_range.mpr (by dsimp [code]; omega),
          mem_range.mpr (by dsimp [code]; omega)⟩
      · intro z hz z' hz' he
        have h1 : small z.1 t=small z'.1 t := congrArg Prod.fst he
        have h2 : small z.1 t'=small z'.1 t' := congrArg Prod.snd he
        have hq : q z=q z' := by rw [hformula z hz,hformula z' hz',h1,h2]
        have hq0 : q z ≠ 0 := by
          intro hzero
          have hh := hprod z hz
          rw [hzero,mul_zero] at hh
          have ht : (t : ℤ)=(t' : ℤ) := by omega
          exact htt' (by exact_mod_cast ht)
        have hmul : (z.1 : ℤ)*q z=(z'.1 : ℤ)*q z := by
          calc
            _ = (t : ℤ)-t' := hprod z hz
            _ = (z'.1 : ℤ)*q z' := (hprod z' hz').symm
            _ = _ := by rw [hq]
        have hdZ := mul_right_cancel₀ hq0 hmul
        have hd : z.1=z'.1 := by exact_mod_cast hdZ
        apply Prod.ext hd
        apply nonlinearOneTargetPerDilation hpos (mem_inter.mp hz).1
        simpa only [hd] using (mem_inter.mp hz').1
    _ = (B+1)^2 := by simp [pow_two]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)).
For the true gcd small parts, the original deletion rule supplies
the required bounded pair and hence co-degree (+1)^2.
-/
theorem nonlinearOmegaTargetsCoDegree (transform : ℕ → ℕ) (good : Prop)
    {ds full : Finset ℕ} {D x₀ ell L Q a mStar B₁ t t' y y' : ℕ}
    (hQ : 0 < Q) (hpos : ∀ d ∈ ds, 0 < d)
    (hbound : ∀ d ∈ ds, d ≤ D) (hdQ : ∀ d ∈ ds, d ∣ Q) (htt' : t ≠ t') :
    ((nonlinearRawTargets transform ds x₀ ell L a
        (fun d v => omega (coloredSmallPart Q a v/d))
        (coloredPhaseRead good ds full D L a mStar B₁ Q) t y) ∩
      (nonlinearRawTargets transform ds x₀ ell L a
        (fun d v => omega (coloredSmallPart Q a v/d))
        (coloredPhaseRead good ds full D L a mStar B₁ Q) t' y')).card ≤ (B₁+1)^2 := by
  apply nonlinearRawTargetsCoDegree hpos htt'
    (fun v => (largePrimeFactors D (coloredSmallPart Q a v)).card)
    (fun d v => (smallPrimeFactors D (coloredSmallPart Q a v/d)).card)
  · intro d hd v _ hdv
    exact omega_div_split (Nat.gcd_pos_of_pos_left (a+v) hQ).ne'
      (hpos d hd) (Nat.dvd_gcd (hdQ d hd) hdv) (hbound d hd)
  · intro d hd v hv hdv
    exact (small_prime_factors_card_div_le
      (Nat.gcd_pos_of_pos_left (a+v) hQ).ne' (Nat.dvd_gcd (hdQ d hd) hdv)).trans hv.1.2.2

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)).
The original target encoding preserves the nonlinear square co-degree. -/
theorem nonlinearOmegaListCoDegree (transform : ℕ → ℕ) (good : Prop)
    {ds full : Finset ℕ} {D x₀ ell L Q a mStar B₁ t t' y y' : ℕ}
    (hQ : 0 < Q) (hpos : ∀ d ∈ ds, 0 < d)
    (hbound : ∀ d ∈ ds, d ≤ D) (hdQ : ∀ d ∈ ds, d ∣ Q) (htt' : t ≠ t') :
    ((nonlinearList transform ds x₀ ell L a
        (fun d v => omega (coloredSmallPart Q a v/d))
        (coloredPhaseRead good ds full D L a mStar B₁ Q) t y) ∩
      (nonlinearList transform ds x₀ ell L a
        (fun d v => omega (coloredSmallPart Q a v/d))
        (coloredPhaseRead good ds full D L a mStar B₁ Q) t' y')).card ≤ (B₁+1)^2 := by
  unfold nonlinearList
  rw [←encode_list_inter,card_encode_list (inter_subset_left.trans
    (nonlinearRawTargetsSubset _ _ _ _ _ _ _ _ _ _))]
  exact nonlinearOmegaTargetsCoDegree transform good hQ hpos hbound hdQ htt'

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)).
All geometric conditions hold for the actual nonlinear alphabets and
the original multiplicity and small-factor retention mask. -/
theorem nonlinearOmegaGeometry (transform : ℕ → ℕ) (ds full T : Finset ℕ)
    (D x₀ ell L Q mStar B₁ : ℕ) (hQ : 0 < Q)
    (hpos : ∀ d ∈ ds, 0 < d) (hbound : ∀ d ∈ ds, d ≤ D)
    (hsub : ds ⊆ full) (hdQ : ∀ d ∈ ds, d ∣ Q) (good : Fin Q → Prop)
    (F : ReadField (Fin Q) (ds.card*(ell-x₀)) T.card)
    (hzul : ∀ a i, F.admissible a i = nonlinearAlphabet transform ds x₀ ell L a.val
      (fun d v => omega (coloredSmallPart Q a.val v/d))
      (coloredPhaseRead (good a) ds full D L a.val mStar B₁ Q)
      (coloredOffsetEquiv T i).val) :
    Geometry F (ds.card*L) ((B₁+1)^2) mStar
      (coloredPhaseMultiplicity ds full T D L Q mStar B₁ good) := by
  constructor
  · intro a i z hz
    rw [hzul a i] at hz
    obtain ⟨y,rfl⟩ := memNonlinearAlphabet.mp hz
    rw [nonlinearListCard]
    exact nonlinearRawTargetsCard _ _ _ _ _ _ _ _ _ _
  · intro a
    exact coloredPhaseMultiplicitySum ds T L a.val _
  · intro a i
    exact coloredPhaseMultiplicityBound (good a) ds full D L a.val mStar B₁ Q
      hpos hsub (coloredOffsetEquiv T i).val
  · intro a i j hij z hz z' hz'
    rw [hzul a i] at hz
    rw [hzul a j] at hz'
    obtain ⟨y,rfl⟩ := memNonlinearAlphabet.mp hz
    obtain ⟨y',rfl⟩ := memNonlinearAlphabet.mp hz'
    exact nonlinearOmegaListCoDegree transform (good a) hQ hpos hbound hdQ
      (fun he => hij ((coloredOffsetEquiv T).injective (Subtype.ext he)))
  · exact Nat.succ_le_iff.mpr (by positivity)

end LambertDigits.Additive
