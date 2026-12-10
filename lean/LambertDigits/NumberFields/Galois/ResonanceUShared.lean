import LambertDigits.NumberFields.Galois.ResonanceFilter
import LambertDigits.NumberFields.Galois.ResonanceReadFirstMoment
import LambertDigits.NumberFields.Galois.PairTransferMarks

/-! # A joint marked field and its exact class sums

All classes are projections of the same original read distribution.
The identities require no independence between the classes.
-/
noncomputable section
open Finset LambertDigits.Arithmetic.Model LambertDigits.Poisson.Hits
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.NumberFields.Galois.ListData
variable {S : Type} [Fintype S] {J k G : ℕ} (D : ListData S J k)

def filtered (keep : S → Fin k → Fin J → Prop) : ListData S J k where
  π := D.π
  P := D.P
  q := D.q
  A := ListFilter.list D.A keep
  admissible := ListFilter.alphabet D.admissible keep
  mem := ListFilter.mem_alphabet D.A D.admissible D.mem keep
  ll := D.ll

theorem filtered_geometry (keep : S → Fin k → Fin J → Prop)
    {I degree maxDegree : ℕ} {m : S → Fin k → ℕ}
    (h : Geometry D.field I degree maxDegree m) :
    Geometry (D.filtered keep).field I degree maxDegree m :=
  ListFilter.geometry D.field _ h keep (fun _ _ => rfl)

def classSlice (keep : S → Fin k → Fin J → Prop)
    (label : S → Fin k → Fin J → Fin G) (γ : Fin G) : ListData S J k :=
  D.filtered (fun s i a => keep s i a ∧ label s i a = γ)

def jointTarget (lam : S → Fin G → Fin J → ℝ) (s : S) (a : Fin (J * G)) : ℝ :=
  lam s (finProdFinEquiv.symm a).2 (finProdFinEquiv.symm a).1

theorem marked_filtered_statistic
    (keep : S → Fin k → Fin J → Prop) (label : S → Fin k → Fin J → Fin G)
    (s : S) (b : Fin J) (γ : Fin G) (f : ℕ → ℝ) :
    ((D.filtered keep).marked label).field.expectation s
      (fun x => f (ReadField.hits x (finProdFinEquiv (b, γ)))) =
      (D.classSlice keep label γ).field.expectation s
        (fun x => f (ReadField.hits x b)) := by
  rw [ListData.field_expectation, ListData.field_expectation]
  congr 1
  funext y
  congr 1
  simp only [marked, filtered, classSlice, ListFilter.list,
    PairTransfer.marked_hits_eq, filter_filter]

theorem joint_f_target_sum
    (keep : S → Fin k → Fin J → Prop) (label : S → Fin k → Fin J → Fin G)
    (lam : S → Fin G → Fin J → ℝ) :
    ((D.filtered keep).marked label).field.fTarget (jointTarget lam) =
      ∑ γ : Fin G, (D.classSlice keep label γ).field.fTarget (fun s a => lam s γ a) := by
  unfold ReadField.fTarget
  rw [sum_comm]
  apply sum_congr rfl
  intro s hs
  change D.π.mass s * (∑ a : Fin (J * G), jointTarget lam s a *
    ((D.filtered keep).marked label).field.expectation s (fun x => ReadField.hits x a)) =
    ∑ γ : Fin G, D.π.mass s * ∑ a : Fin J, lam s γ a *
      (D.classSlice keep label γ).field.expectation s (fun x => ReadField.hits x a)
  rw [← mul_sum]
  congr 1
  calc
    _ = ∑ bg : Fin J × Fin G, lam s bg.2 bg.1 *
        ((D.filtered keep).marked label).field.expectation s
          (fun x => ReadField.hits x (finProdFinEquiv bg)) := by
      exact (Fintype.sum_equiv finProdFinEquiv _ _ (fun _ => by
        simp only [jointTarget, Equiv.symm_apply_apply])).symm
    _ = _ := by
      rw [Fintype.sum_prod_type, sum_comm]
      apply sum_congr rfl
      intro γ hγ
      apply sum_congr rfl
      intro b hb
      rw [D.marked_filtered_statistic keep label s b γ (fun n => (n : ℝ))]

theorem joint_q_target_sum
    (keep : S → Fin k → Fin J → Prop) (label : S → Fin k → Fin J → Fin G)
    (lam : S → Fin G → Fin J → ℝ) :
    ((D.filtered keep).marked label).field.qTarget (jointTarget lam) =
      ∑ γ : Fin G, (D.classSlice keep label γ).field.qTarget (fun s a => lam s γ a) := by
  unfold ReadField.qTarget
  rw [sum_comm]
  apply sum_congr rfl
  intro s hs
  change D.π.mass s * (∑ a : Fin (J * G), (jointTarget lam s a) ^ 2) =
    ∑ γ : Fin G, D.π.mass s * ∑ a : Fin J, (lam s γ a) ^ 2
  rw [← mul_sum]
  congr 1
  calc
    _ = ∑ bg : Fin J × Fin G, (lam s bg.2 bg.1) ^ 2 := by
      exact (Fintype.sum_equiv finProdFinEquiv _ _ (fun _ => by
        simp only [jointTarget, Equiv.symm_apply_apply])).symm
    _ = _ := by rw [Fintype.sum_prod_type, sum_comm]

theorem joint_Ptwo_sum
    (keep : S → Fin k → Fin J → Prop) (label : S → Fin k → Fin J → Fin G) :
    ((D.filtered keep).marked label).field.Ptwo =
      ∑ γ : Fin G, (D.classSlice keep label γ).field.Ptwo := by
  unfold ReadField.Ptwo
  rw [sum_comm]
  apply sum_congr rfl
  intro s hs
  change D.π.mass s * (∑ a : Fin (J * G),
    ((D.filtered keep).marked label).field.expectation s
      (fun x => (ReadField.hits x a : ℝ) * ((ReadField.hits x a : ℝ) - 1))) =
    ∑ γ : Fin G, D.π.mass s * ∑ b : Fin J,
      (D.classSlice keep label γ).field.expectation s
        (fun x => (ReadField.hits x b : ℝ) * ((ReadField.hits x b : ℝ) - 1))
  rw [← mul_sum]
  congr 1
  calc
    _ = ∑ bg : Fin J × Fin G,
      ((D.filtered keep).marked label).field.expectation s
        (fun x => (ReadField.hits x (finProdFinEquiv bg) : ℝ) *
          ((ReadField.hits x (finProdFinEquiv bg) : ℝ) - 1)) :=
      (Fintype.sum_equiv finProdFinEquiv _ _ (fun _ => rfl)).symm
    _ = _ := by
      rw [Fintype.sum_prod_type, sum_comm]
      apply sum_congr rfl
      intro γ hγ
      apply sum_congr rfl
      intro b hb
      exact D.marked_filtered_statistic keep label s b γ (fun n => (n : ℝ) * (n - 1))

#print axioms marked_filtered_statistic
#print axioms joint_f_target_sum
#print axioms joint_q_target_sum
#print axioms joint_Ptwo_sum
end LambertDigits.NumberFields.Galois.ListData
