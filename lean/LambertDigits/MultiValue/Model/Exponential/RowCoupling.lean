import LambertDigits.MultiValue.Model.Exponential.EntropyConnection
import LambertDigits.MultiValue.Model.Exponential.RoughSites
import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.PoissonProduct

/-! # Exact full-vector row marginals

the true arithmetic coupling retains the whole
class vector at each site. Injective projection gives the literal row
product law, with distinct and possibly zero class means.
-/

noncomputable section
open Finset LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Resonance.Geometry.Converse
open scoped Classical
namespace LambertDigits.MultiValue.Model.Exponential

theorem poisson_injective_projection_colored {ι κ:Type*} [Fintype ι] [Fintype κ]
    {μ : ι → ℝ} (hμ : ∀ i, 0 ≤ μ i) (e:κ→ι) (he:Function.Injective e) (y:κ→ℕ) :
    weightedPushforward (poissonProductWeight μ)
      (fun x u=>x (e u)) y = poissonProductWeight (fun u : κ => μ (e u)) y := by
  let E (i:ι) : Set ℕ := {n | ∀u:κ,e u=i → n=y u}
  have hE (u:κ) : E (e u)={y u} := by
    ext n
    constructor
    · intro hn
      exact hn u rfl
    · intro hn v hv
      have hvu : v=u := he hv
      subst v
      exact hn
  have hset : {x:ι→ℕ | (fun u=>x (e u))=y}=
      {x | ∀i∈(univ:Finset κ).image e,x i∈E i} := by
    ext x
    constructor
    · intro hx i hi u hui
      rw [← hui]
      exact congrFun hx u
    · intro hx
      funext u
      exact hx (e u) (mem_image.mpr ⟨u,mem_univ _,rfl⟩) u rfl
  unfold weightedPushforward
  rw [hset]
  change weightedEventMass (finiteProductWeight (fun i : ι => poissonWeight (μ i))) _ = _
  rw [weightedEventMass_partial_rectangle (fun i => poissonWeight_nonneg (hμ i))
    (fun i => hasSum_poissonWeight (hμ i)) (univ.image e) E]
  rw [prod_image (fun u hu v hv huv=>he huv)]
  simp_rw [hE]
  simp only [weightedEventMass,Set.indicator_singleton,tsum_pi_single]
  rfl

end LambertDigits.MultiValue.Model.Exponential

noncomputable section
open Finset LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Resonance.Geometry.Converse
open scoped Classical
namespace LambertDigits.MultiValue.Model.Exponential.ModelData

variable {rank : ℕ} {a : Fin rank → ℕ} {d : MultiValueData a} (C : ModelData d)

/-- actual full-vector read rows under the true coupling.
-/
theorem site_row_injective (Y s:ℕ) (r:C.Dilation Y) : Function.Injective (C.site Y s r) := by
  intro j k hjk
  have he := congrArg Fin.val hjk
  rw [C.site_eq,C.site_eq] at he
  apply Subtype.ext
  exact Nat.eq_of_mul_eq_mul_left (C.dilation_pos r) (Nat.add_right_cancel he)

def rowSource (Y s:ℕ) (r:C.Dilation Y) (x:C.Source Y) : ↥(Ioc 0 (C.J Y)) × Fin rank → ℕ :=
  fun jb => x (C.site Y s r jb.1, jb.2)

/-- actual full-vector read rows under the true coupling.
-/
theorem coupling_nonneg (Y s:ℕ) (hQ:0<C.Q Y) (hN:2*C.Q Y≤C.scale Y)
    (z:ℕ×C.Source Y) : 0≤C.coupling Y s z := by
  rw [C.coupling_eq_referenceCoupling Y s hQ hN]
  exact Sample.referenceCoupling_nonneg _ (C.reference_nonneg Y) (C.counts Y) z

/-- actual full-vector read rows under the true coupling.
-/
theorem coupling_hasSum (Y s:ℕ) (hQ:0<C.Q Y) (hN:2*C.Q Y≤C.scale Y) :
    HasSum (C.coupling Y s) 1 := by
  rw [C.coupling_eq_referenceCoupling Y s hQ hN]
  exact Sample.referenceCoupling_hasSum _ (C.reference_nonneg Y) (C.reference_hasSum Y) (C.counts Y)

/-- actual full-vector read rows under the true coupling.
-/
theorem coupling_first_marginal (Y s:ℕ) (hQ:0<C.Q Y) (hN:2*C.Q Y≤C.scale Y) (n:ℕ) :
    weightedPushforward (C.coupling Y s) Prod.fst n=C.sourceWeight Y s n := by
  rw [C.coupling_eq_referenceCoupling Y s hQ hN,C.sourceWeight_eq_countableWeight Y s hQ hN]
  exact Sample.referenceCoupling_original_marginal _ (C.reference_nonneg Y) (C.reference_hasSum Y) (C.counts Y) n

/-- actual full-vector read rows under the true coupling.
-/
theorem coupling_second_marginal (Y s:ℕ) (hQ:0<C.Q Y) (hN:2*C.Q Y≤C.scale Y) (x:C.Source Y) :
    weightedPushforward (C.coupling Y s) Prod.snd x=C.reference Y x := by
  rw [C.coupling_eq_referenceCoupling Y s hQ hN]
  exact Sample.referenceCoupling_reference_marginal _ (C.reference_nonneg Y) (C.reference_hasSum Y) (C.counts Y) x

/-- actual full-vector read rows under the true coupling.
-/
theorem coupling_zero_outside (Y s n:ℕ) (hQ:0<C.Q Y) (hN:2*C.Q Y≤C.scale Y)
    (hn:n∉LambertDigits.Digits.Foundation.Resonant.apClass (C.scale Y) (C.Q Y) s) (x:C.Source Y) :
    C.coupling Y s (n,x)=0 := by
  rw [C.coupling_eq_referenceCoupling Y s hQ hN]
  exact Sample.referenceCoupling_zero_outside _ (C.counts Y) (C.reference Y) n hn x

/-- actual full-vector read rows under the true coupling.
-/
theorem coupling_row_marginal (Y s:ℕ) (hQ:0<C.Q Y) (hN:2*C.Q Y≤C.scale Y)
    (r:C.Dilation Y) (y:↥(Ioc 0 (C.J Y)) × Fin rank → ℕ) :
    weightedPushforward (C.coupling Y s) (fun z=>C.rowSource Y s r z.2) y =
      poissonProductWeight (fun jb : ↥(Ioc 0 (C.J Y)) × Fin rank => C.mean Y jb.2) y := by
  have hpush : weightedPushforward (C.coupling Y s) Prod.snd=C.reference Y :=
    funext (C.coupling_second_marginal Y s hQ hN)
  have he := weightedEventMass_pushforward (C.coupling_hasSum Y s hQ hN).summable
    Prod.snd {x:C.Source Y | C.rowSource Y s r x=y}
  rw [hpush] at he
  change weightedPushforward (C.reference Y) (C.rowSource Y s r) y =
    weightedPushforward (C.coupling Y s) (fun z=>C.rowSource Y s r z.2) y at he
  apply he.symm.trans
  have hinj : Function.Injective
      (fun jb : ↥(Ioc 0 (C.J Y)) × Fin rank => (C.site Y s r jb.1, jb.2)) := by
    intro u v huv
    exact Prod.ext (C.site_row_injective Y s r (congrArg Prod.fst huv))
      (congrArg (fun tb : C.ReadOffset Y × Fin rank => tb.2) huv)
  exact LambertDigits.MultiValue.Model.Exponential.poisson_injective_projection_colored
    (fun tb : C.ReadOffset Y × Fin rank => C.mean_nonneg Y tb.2)
    (fun jb : ↥(Ioc 0 (C.J Y)) × Fin rank => (C.site Y s r jb.1, jb.2)) hinj y

/-- actual full-vector read rows under the true coupling.
-/
theorem coupling_arithmetic_event (Y s:ℕ) (hQ:0<C.Q Y) (hN:2*C.Q Y≤C.scale Y)
    (E:ℕ→Prop) :
    weightedEventMass (C.coupling Y s) {z | E z.1}=
      (apSample (C.scale Y) (C.Q Y) s hQ hN).expectation (fun n=>if E n then (1:ℝ) else 0) := by
  have hpush : weightedPushforward (C.coupling Y s) Prod.fst=C.sourceWeight Y s :=
    funext (C.coupling_first_marginal Y s hQ hN)
  have he := weightedEventMass_pushforward (C.coupling_hasSum Y s hQ hN).summable Prod.fst {n | E n}
  rw [hpush] at he
  change weightedEventMass (C.sourceWeight Y s) {n | E n} =
    weightedEventMass (C.coupling Y s) {z | E z.1} at he
  rw [← he,C.sourceWeight_eq_countableWeight Y s hQ hN]
  unfold weightedEventMass
  rw [tsum_eq_sum (s := (apSample (C.scale Y) (C.Q Y) s hQ hN).s)
    (fun n hn=>by simp [Set.indicator,Sample.countableWeight,hn])]
  unfold Sample.expectation
  apply sum_congr rfl
  intro n hn
  simp [Set.indicator,Sample.countableWeight,hn]

#print axioms coupling_row_marginal
#print axioms coupling_arithmetic_event

end LambertDigits.MultiValue.Model.Exponential.ModelData
