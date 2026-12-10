import LambertDigits.Additive.PowerMatchingFibers
import LambertDigits.Arithmetic.Model.PoissonMoment
import LambertDigits.Arithmetic.Model.ModelImageTransfer

/-! # Actual Poisson atom bounds after a bounded nonlinear shift -/
noncomputable section
open Filter Finset Real LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.DiscreteDistribution
open scoped Classical Topology BigOperators
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the literal
mass of a floor-power value under a Poisson variable and a fixed additive
shift of the exponent. -/
def powerPoissonAtom (alpha mu : ℝ) (r b : ℕ) : ℝ :=
  ∑' k : ℕ, if powerValue alpha (k+r)=b then poissonMass mu k else 0

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), shifting a
bounded exponent fibre preserves its cardinality bound. -/
theorem shiftedPowerFiberCardLe (alpha : ℝ) (K r b : ℕ) (hr : r ≤ K) :
    (((range (K-r+1)).filter (fun k => powerValue alpha (k+r)=b)).card) ≤
      (powerValueFiber alpha K b).card := by
  let S := (range (K-r+1)).filter (fun k => powerValue alpha (k+r)=b)
  have hinj : Function.Injective (fun k : ℕ => k+r) :=
    fun _ _ h => Nat.add_right_cancel h
  have hsub : S.image (fun k : ℕ => k+r) ⊆ powerValueFiber alpha K b := by
    intro j hj
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
    have hkbound := mem_range.mp (mem_filter.mp hk).1
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),(mem_filter.mp hk).2⟩
  exact (card_image_of_injective S hinj).symm.le.trans (card_le_card hsub)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), every actual
nonlinear Poisson atom is bounded by the finite floor-power fibre and the
genuine Poisson tail beyond the bounded exponent range. -/
theorem powerPoissonAtomLeFiberAndTail {alpha R mu : ℝ} (ha : 0 < alpha) (hR : 1 ≤ R)
    (hmu : 2 ≤ mu) (K r b : ℕ) (hr : r ≤ K) (hKR : (K : ℝ) ≤ R) :
    powerPoissonAtom alpha mu r b ≤
      powerFiberEnvelope alpha R*(2/sqrt mu)+
        ∑' k : ℕ, if K-r < k then poissonMass mu k else 0 := by
  have hmu0 : 0 ≤ mu := by linarith
  let p := poissonDistribution mu hmu0
  let S := (range (K-r+1)).filter (fun k => powerValue alpha (k+r)=b)
  have hcover : ∀ k : ℕ, powerValue alpha (k+r)=b → k ∈ S ∨ K-r < k := by
    intro k hk
    by_cases hcut : k ≤ K-r
    · exact Or.inl (mem_filter.mpr ⟨mem_range.mpr (by omega),hk⟩)
    · exact Or.inr (by omega)
  have hsplit := (p.event_mass_mono (fun k => powerValue alpha (k+r)=b)
      (fun k => k ∈ S ∨ K-r < k) hcover).trans
    (p.event_mass_or_le (fun k => k ∈ S) (fun k => K-r < k))
  have hevent (E : ℕ → Prop) : p.eventMass E =
      ∑' k : ℕ, if E k then poissonMass mu k else 0 := by
    unfold eventMass
    apply tsum_congr
    intro k
    by_cases hk : E k <;> simp only [hk,ite_true,ite_false,p,poissonDistribution]
  have hfinite : p.eventMass (fun k => k ∈ S) = ∑ k ∈ S, poissonMass mu k := by
    rw [hevent]
    rw [tsum_eq_sum (s := S)
      (f := fun k : ℕ => @ite ℝ (k ∈ S) (Classical.propDecidable _) (poissonMass mu k) 0)
      (fun k hk => by simp only [hk,ite_false])]
    exact sum_congr rfl (fun k hk => by simp only [hk,ite_true])
  have hcard : (S.card : ℝ) ≤ powerFiberEnvelope alpha R :=
    (Nat.cast_le.mpr (shiftedPowerFiberCardLe alpha K r b hr)).trans
      (powerValueFiberCardEnvelope ha hR K b hKR)
  have hfiniteBound : p.eventMass (fun k => k ∈ S) ≤
      powerFiberEnvelope alpha R*(2/sqrt mu) := by
    rw [hfinite]
    calc
      _ ≤ ∑ _k ∈ S, 2/sqrt mu := sum_le_sum (fun k _ => poisson_mass_le_two_div_sqrt hmu k)
      _ = (S.card : ℝ)*(2/sqrt mu) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard (by positivity)
  have h := hsplit.trans (add_le_add hfiniteBound le_rfl)
  rw [hevent,hevent] at h
  convert h using 1
  · unfold powerPoissonAtom
    apply tsum_congr
    intro k
    by_cases hk : powerValue alpha (k+r)=b <;> simp only [hk,ite_true,ite_false]
  · congr 1
    apply tsum_congr
    intro k
    by_cases hk : K-r < k <;> simp only [hk,ite_true,ite_false]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the existing
exponential Poisson tail can be inserted in the actual shifted atom bound. -/
theorem powerPoissonAtomBound {alpha R mu : ℝ} (ha : 0 < alpha) (hR : 1 ≤ R)
    (hmu : 2 ≤ mu) (K r b : ℕ) (hr : r ≤ K) (hKR : (K : ℝ) ≤ R) :
    powerPoissonAtom alpha mu r b ≤
      powerFiberEnvelope alpha R*(2/sqrt mu)+Real.exp mu/(2 : ℝ)^(K-r) :=
  (powerPoissonAtomLeFiberAndTail ha hR hmu K r b hr hKR).trans
    (add_le_add le_rfl (poisson_tail_le (by linarith) (K-r)))

end LambertDigits.Additive

#print axioms LambertDigits.Additive.shiftedPowerFiberCardLe
#print axioms LambertDigits.Additive.powerPoissonAtomLeFiberAndTail
#print axioms LambertDigits.Additive.powerPoissonAtomBound
