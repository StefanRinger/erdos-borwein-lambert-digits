import LambertDigits.Additive.GroupedTameField

/-! # The genuine hypothetical co-degree of disjoint pattern groups -/
noncomputable section
open Finset LambertDigits.Arithmetic.Model LambertDigits.Additive.Model
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), a
hypothetical original read can hit at most one group in any one word. -/
theorem groupedRawOnePerWord {F ds : Finset ℕ} (hpos : ∀d∈ds,0<d)
    {x₀ ell L a t y : ℕ} {κ : ℕ → ℕ → ℕ} {read : ℕ → Prop}
    {r : Fin (patternSpan F)} {du dv : ℕ×ℕ}
    (hu : du∈groupedRawTargets F ds x₀ ell L a κ read r t y)
    (hv : dv∈groupedRawTargets F ds x₀ ell L a κ read r t y)
    (hd : du.1=dv.1) : du=dv := by
  obtain ⟨_,f,hf,hu⟩ := mem_filter.mp hu
  obtain ⟨_,g,hg,hv⟩ := mem_filter.mp hv
  have hv' : (du.1,groupedStart F x₀ r dv.2+g)∈rawTargetList ds x₀ ell L a κ read t y := by
    simpa only [hd] using hv
  have he := one_cell_per_word hpos hu hv'
  exact Prod.ext hd (groupedMemberUnique r hf hg he).1

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), grouping
adds exactly the fixed pattern diameter to the existing integer quotient
range, giving the full hypothetical co-degree stated in the final manuscript. -/
theorem groupedHypotheticalCoDegree {F ds : Finset ℕ} (hpos : ∀d∈ds,0<d)
    {x₀ ell L a t t' y y' B : ℕ} {κ : ℕ → ℕ → ℕ} {read : ℕ → Prop}
    (r : Fin (patternSpan F)) (htt' : t≠t')
    (large : ℕ → ℕ) (small : ℕ → ℕ → ℕ)
    (hsplit : ∀d∈ds,∀v,read v → d∣a+v → κ d v=large v+small d v)
    (hsmall : ∀d∈ds,∀v,read v → d∣a+v → small d v≤B) :
    ((groupedRawTargets F ds x₀ ell L a κ read r t y)∩
      (groupedRawTargets F ds x₀ ell L a κ read r t' y')).card≤
        2*(B+F.sup id)+1 := by
  let A := (groupedRawTargets F ds x₀ ell L a κ read r t y)∩
    (groupedRawTargets F ds x₀ ell L a κ read r t' y')
  let q : ℕ×ℕ → ℤ := fun du =>
    (positionsIndex du.1 a t : ℤ)-(positionsIndex du.1 a t' : ℤ)
  let C : ℤ := (y' : ℤ)+large t'-y-large t
  apply card_le_interval_from_quotients A q ((t : ℤ)-t') C (B+F.sup id)
  · exact sub_ne_zero.mpr (by exact_mod_cast htt')
  · intro du hdu
    obtain ⟨ht,ht'⟩ := mem_inter.mp hdu
    obtain ⟨_,f,hf,ht⟩ := mem_filter.mp ht
    obtain ⟨_,g,hg,ht'⟩ := mem_filter.mp ht'
    obtain ⟨_,hd,_,_,j,_,_,hj,_⟩ := mem_raw_target_list_iff.mp ht
    obtain ⟨_,_,_,_,j',_,_,hj',_⟩ := mem_raw_target_list_iff.mp ht'
    dsimp [q]
    rw [positions_index_eq (hpos du.1 hd) hj,positions_index_eq (hpos du.1 hd) hj']
    dsimp [sourceShift] at hj hj'
    have hjZ : (remainderShift du.1 a : ℤ)+(du.1 : ℤ)*j=t := by exact_mod_cast hj
    have hjZ' : (remainderShift du.1 a : ℤ)+(du.1 : ℤ)*j'=t' := by exact_mod_cast hj'
    nlinarith
  · intro du hdu
    obtain ⟨ht,ht'⟩ := mem_inter.mp hdu
    obtain ⟨_,f,hf,ht⟩ := mem_filter.mp ht
    obtain ⟨_,g,hg,ht'⟩ := mem_filter.mp ht'
    obtain ⟨hrt,hd,_,_,j,_,_,hj,hland⟩ := mem_raw_target_list_iff.mp ht
    obtain ⟨hrt',_,_,_,j',_,_,hj',hland'⟩ := mem_raw_target_list_iff.mp ht'
    dsimp [q,C]
    rw [positions_index_eq (hpos du.1 hd) hj,positions_index_eq (hpos du.1 hd) hj']
    have hdt : du.1∣a+t := hj ▸ dvd_add_source_shift (hpos du.1 hd)
    have hdt' : du.1∣a+t' := hj' ▸ dvd_add_source_shift (hpos du.1 hd)
    have htB := hsmall du.1 hd t hrt hdt
    have htB' := hsmall du.1 hd t' hrt' hdt'
    rw [hsplit du.1 hd t hrt hdt] at hland
    rw [hsplit du.1 hd t' hrt' hdt'] at hland'
    have hfB : f≤F.sup id := le_sup (f := id) hf
    have hgB : g≤F.sup id := le_sup (f := id) hg
    push_cast
    omega
  · intro du hdu dv hdv hd
    exact groupedRawOnePerWord hpos (mem_inter.mp hdu).1 (mem_inter.mp hdv).1 hd

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), the
original prime-power bound gives the literal grouped additive co-degree. -/
theorem groupedTameCoDegree {f : ℕ → ℕ} (hf : additive f) {C : ℕ}
    (hC : ∀p v : ℕ,p.Prime → 1≤v → f (p^v)≤C*v)
    {F ds full : Finset ℕ} {D : ℕ} (hpos : ∀d∈ds,0<d) (hbound : ∀d∈ds,d≤D)
    {x₀ ell L a t t' y y' mStar B₁ : ℕ} {good : Prop}
    (A : ℕ → ℕ) (hA : ∀v,A v≠0)
    (hdA : ∀d∈ds,∀v,d∣a+v → d∣A v)
    (r : Fin (patternSpan F)) (htt' : t≠t') :
    ((groupedRawTargets F ds x₀ ell L a (modelKappa f A)
      (arithRetained good full D a mStar B₁ A) r t y)∩
     (groupedRawTargets F ds x₀ ell L a (modelKappa f A)
      (arithRetained good full D a mStar B₁ A) r t' y')).card≤
        2*(C*B₁+F.sup id)+1 := by
  apply groupedHypotheticalCoDegree hpos r htt'
    (fun v => largePrimeContribution f D (A v))
    (fun d v => smallPrimeContribution f D (A v/d))
  · intro d hd v _ hdv
    exact additive.div_split hf (hA v) (hpos d hd) (hdA d hd v hdv) (hbound d hd)
  · intro d hd v hv hdv
    exact (small_prime_contribution_div_le hC (hA v) (hdA d hd v hdv)).trans
      (Nat.mul_le_mul_left C hv.2.2)

end LambertDigits.Additive

#print axioms LambertDigits.Additive.groupedTameCoDegree
