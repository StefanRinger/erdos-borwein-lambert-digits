import LambertDigits.Arithmetic.Model.KernelData
import LambertDigits.Probability.Count

/-! # Fieldwise transport of unchanged finite data

LambertDigits.Arithmetic.Model and LambertDigits.Probability declare different structure types. This adapter copies
each data field and proof field explicitly. In particular, the initial
weights, path law, product reference and admissible lists remain unchanged.
J and k are the same on both sides, independently of the initial value s.
-/

noncomputable section
open scoped BigOperators Classical

namespace LambertDigits.Probability.Coupling

variable {S : Type} [Fintype S] {J k : ℕ}

/-- Transporting the fields does not replace any mathematical datum. -/
def toCore (F : LambertDigits.Arithmetic.Model.ReadField S J k) : LambertDigits.Probability.ReadField S J k where
  π := F.π
  admissible := F.admissible
  P := F.P
  q := F.q
  π_nonneg := F.π_nonneg
  π_sum := F.π_sum
  P_nonneg := F.P_nonneg
  P_sum := F.P_sum
  pAdmissible := F.pAdmissible
  q_nonneg := F.q_nonneg
  q_sum := F.q_sum
  qAdmissible := F.qAdmissible
  P_ll_q := F.P_ll_q

/-- The hypothetical codegree retains its full quantifier over any two
admissible lists at different steps. -/
theorem geometry_to_core {F : LambertDigits.Arithmetic.Model.ReadField S J k}
    {I c mStar : ℕ} {m : S → Fin k → ℕ}
    (G : LambertDigits.Arithmetic.Model.Geometry F I c mStar m) :
    LambertDigits.Probability.Geometry (toCore F) I c mStar m :=
  { list := G.list
    sum := G.sum
    single := G.single
    codegree := G.codegree
    c_pos := G.c_pos }

@[simp] theorem to_core_pi (F : LambertDigits.Arithmetic.Model.ReadField S J k) :
    (toCore F).π = F.π := rfl

@[simp] theorem to_core_admissible (F : LambertDigits.Arithmetic.Model.ReadField S J k) :
    (toCore F).admissible = F.admissible := rfl

@[simp] theorem to_core_P (F : LambertDigits.Arithmetic.Model.ReadField S J k) :
    (toCore F).P = F.P := rfl

@[simp] theorem to_core_q (F : LambertDigits.Arithmetic.Model.ReadField S J k) :
    (toCore F).q = F.q := rfl

/-- Both natural hit counts are the same cardinality. -/
@[simp] theorem hit_count_eq (x : LambertDigits.Probability.path J k) (a : Fin J) :
    LambertDigits.Probability.hitCount x a = LambertDigits.Arithmetic.Model.ReadField.hits x a := rfl

/-- The real indicator sum is exactly the natural hit count cast to ℝ. -/
@[simp] theorem N_eq_hits (x : LambertDigits.Probability.path J k) (a : Fin J) :
    LambertDigits.Probability.N x a = (LambertDigits.Arithmetic.Model.ReadField.hits x a : ℝ) :=
  LambertDigits.Probability.N_eq_nat x a

@[simp] theorem to_core_expectation (F : LambertDigits.Arithmetic.Model.ReadField S J k) (s : S)
    (f : LambertDigits.Probability.path J k → ℝ) :
    LambertDigits.Probability.expectation ((toCore F).P s) f = F.expectation s f := rfl

@[simp] theorem to_core_reference (F : LambertDigits.Arithmetic.Model.ReadField S J k) (s : S)
    (x : LambertDigits.Probability.path J k) :
    (toCore F).reference s x = F.productReference s x := rfl

/-- The finite KL definitions agree exactly, including the zero summand. -/
@[simp] theorem to_core_K (F : LambertDigits.Arithmetic.Model.ReadField S J k) (s : S) :
    (toCore F).K s = F.KL s := by
  unfold LambertDigits.Probability.ReadField.K LambertDigits.Probability.kl LambertDigits.Arithmetic.Model.ReadField.KL
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : F.P s x = 0
  · simp [toCore, LambertDigits.Probability.ReadField.reference, hx]
  · simp [toCore, LambertDigits.Probability.ReadField.reference, LambertDigits.Arithmetic.Model.ReadField.productReference, hx]

@[simp] theorem to_core_Kbar (F : LambertDigits.Arithmetic.Model.ReadField S J k) :
    (toCore F).Kbar = F.Kbar := by
  simp only [LambertDigits.Probability.ReadField.Kbar, to_core_pi, to_core_K, LambertDigits.Arithmetic.Model.ReadField.Kbar]

@[simp] theorem to_core_reference_hit (F : LambertDigits.Arithmetic.Model.ReadField S J k)
    (s : S) (i : Fin k) (a : Fin J) :
    (toCore F).referenceHits s i a = F.referenceHitMass s i a := rfl

@[simp] theorem to_core_b (F : LambertDigits.Arithmetic.Model.ReadField S J k) :
    (toCore F).b = F.b := by
  simp only [LambertDigits.Probability.ReadField.b, LambertDigits.Arithmetic.Model.ReadField.b, N_eq_hits,
    to_core_expectation, to_core_pi]

@[simp] theorem to_core_empty (F : LambertDigits.Arithmetic.Model.ReadField S J k) :
    (toCore F).empty = F.empty := by
  simp only [LambertDigits.Probability.ReadField.empty, LambertDigits.Arithmetic.Model.ReadField.empty, N_eq_hits,
    Nat.cast_eq_zero, to_core_expectation, to_core_pi]

@[simp] theorem to_core_P2 (F : LambertDigits.Arithmetic.Model.ReadField S J k) :
    (toCore F).P2 = F.Ptwo := by
  simp only [LambertDigits.Probability.ReadField.P2, LambertDigits.Arithmetic.Model.ReadField.Ptwo, N_eq_hits,
    to_core_expectation, to_core_pi]

@[simp] theorem to_core_Flambda (F : LambertDigits.Arithmetic.Model.ReadField S J k)
    (lam : S → Fin J → ℝ) :
    (toCore F).Flambda lam = F.fTarget lam := by
  simp only [LambertDigits.Probability.ReadField.Flambda, LambertDigits.Arithmetic.Model.ReadField.fTarget, N_eq_hits,
    to_core_expectation, to_core_pi]

@[simp] theorem to_core_Qlambda (F : LambertDigits.Arithmetic.Model.ReadField S J k)
    (lam : S → Fin J → ℝ) :
    (toCore F).Qlambda lam = F.qTarget lam := rfl

@[simp] theorem to_core_S2_star (F : LambertDigits.Arithmetic.Model.ReadField S J k)
    (I mStar : ℕ) (eta : ℝ) :
    (toCore F).s2Star I mStar eta = F.s2Star I mStar eta := by
  simp only [LambertDigits.Probability.ReadField.s2Star, LambertDigits.Arithmetic.Model.ReadField.s2Star, to_core_Kbar]

@[simp] theorem to_core_deltaV (F : LambertDigits.Arithmetic.Model.ReadField S J k)
    (I c : ℕ) (B : ℝ) :
    (toCore F).deltaV I c B = F.deltaVoid I c B := by
  simp only [LambertDigits.Probability.ReadField.deltaV, LambertDigits.Arithmetic.Model.ReadField.deltaVoid, to_core_Kbar]

@[simp] theorem to_core_kappaV (F : LambertDigits.Arithmetic.Model.ReadField S J k)
    (I c mStar : ℕ) (eta B : ℝ) :
    (toCore F).kappaV I c B ((toCore F).s2Star I mStar eta) =
      F.kappaVoid I c mStar eta B := by
  simp only [LambertDigits.Probability.ReadField.kappaV, LambertDigits.Arithmetic.Model.ReadField.kappaVoid,
    to_core_b, to_core_deltaV, to_core_S2_star]

@[simp] theorem to_core_alphaV (F : LambertDigits.Arithmetic.Model.ReadField S J k)
    (I c mStar : ℕ) (eta B : ℝ) :
    (toCore F).alphaV I c B ((toCore F).s2Star I mStar eta) =
      F.alphaVoid I c mStar eta B := by
  unfold LambertDigits.Probability.ReadField.alphaV LambertDigits.Arithmetic.Model.ReadField.alphaVoid
  rw [to_core_kappaV, to_core_S2_star]

@[simp] theorem binary_entropy_eq (a : ℝ) :
    LambertDigits.Probability.binaryEntropy a = LambertDigits.Arithmetic.Model.binaryEntropy a := rfl

@[simp] theorem to_core_small_reference (F : LambertDigits.Arithmetic.Model.ReadField S J k) (eta : ℝ) :
    (toCore F).smallReference eta ↔
      ∀ s i a, F.referenceHitMass s i a ≤ eta := Iff.rfl

end LambertDigits.Probability.Coupling
