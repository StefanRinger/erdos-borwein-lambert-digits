import LambertDigits.Thin.Counting
import Mathlib.Data.ZMod.Units
import Mathlib.Data.Nat.Totient
import Mathlib.GroupTheory.Index

/-!
# Finite CRT distributions

Every expression is a cardinality of a `Finset` filter. In particular,
conditional distributions are computed separately for each fixed value
of the conditioning variable.
-/

noncomputable section
open Finset
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Thin

/-- Equal fibres give the exact cardinality of every inverse image. -/
theorem card_filter_preimage_of_constant_fibers {α β : Type*}
    [Fintype α] [Fintype β] [DecidableEq β] (f : α → β) (k : ℕ)
    (hf : ∀ y, (univ.filter fun x => f x = y).card = k)
    (A : β → Prop) [DecidablePred A] :
    (univ.filter fun x => A (f x)).card = k * (univ.filter A).card := by
  have he := sum_card_fiberwise_eq_card_filter (univ : Finset α)
    (univ.filter A) f
  simp only [mem_filter, mem_univ, true_and] at he
  rw [← he]
  simp [hf, mul_comm]

/-- A finite surjective group homomorphism has equally large nonempty fibres. -/
theorem monoidHom_constant_fibers {G H : Type*} [Group G] [Group H]
    [Fintype G] [Fintype H] [DecidableEq H] (f : G →* H) (hf : Function.Surjective f) :
    ∃ k : ℕ, 0 < k ∧ ∀ y, (univ.filter fun x => f x = y).card = k := by
  refine ⟨(univ.filter fun x => f x = 1).card, ?_, ?_⟩
  · apply card_pos.mpr
    exact ⟨1, mem_filter.mpr ⟨mem_univ _, map_one f⟩⟩
  · intro y
    exact MonoidHom.card_fiber_eq_of_mem_range f (hf y) (hf 1)

/-- Additive version, used for reduction maps between finite residue rings. -/
theorem addMonoidHom_constant_fibers {G H : Type*} [AddGroup G] [AddGroup H]
    [Fintype G] [Fintype H] [DecidableEq H] (f : G →+ H) (hf : Function.Surjective f) :
    ∃ k : ℕ, 0 < k ∧ ∀ y, (univ.filter fun x => f x = y).card = k := by
  refine ⟨(univ.filter fun x => f x = 0).card, ?_, ?_⟩
  · apply card_pos.mpr
    exact ⟨0, mem_filter.mpr ⟨mem_univ _, map_zero f⟩⟩
  · intro y
    exact AddMonoidHom.card_fiber_eq_of_mem_range f (hf y) (hf 0)

/-- Reducing a uniform finite group preserves every conditional proportion.
The formula is valid also when the conditioning event is empty. -/
theorem conditional_proportion_of_constant_fibers {α β : Type*}
    [Fintype α] [Fintype β] [DecidableEq β] (f : α → β) {k : ℕ} (hk : 0 < k)
    (hf : ∀ y, (univ.filter fun x => f x = y).card = k)
    (A E : β → Prop) [DecidablePred A] [DecidablePred E] :
    ((univ.filter fun x => A (f x) ∧ E (f x)).card : ℝ) /
        (univ.filter fun x => A (f x)).card =
      ((univ.filter fun y => A y ∧ E y).card : ℝ) / (univ.filter A).card := by
  have hnum : (univ.filter fun x => A (f x) ∧ E (f x)).card =
      k * (univ.filter fun y => A y ∧ E y).card := by
    convert card_filter_preimage_of_constant_fibers f k hf (fun y => A y ∧ E y)
      using 1
  have hden : (univ.filter fun x => A (f x)).card = k * (univ.filter A).card :=
    card_filter_preimage_of_constant_fibers f k hf A
  rw [hnum, hden]
  push_cast
  exact mul_div_mul_left _ _ (by positivity : (k : ℝ) ≠ 0)

/-- The finite interval of integer representatives has exactly the residue-ring
count for every predicate. -/
theorem int_Ico_cast_filter_card {Q : ℕ} [NeZero Q]
    (A : ZMod Q → Prop) [DecidablePred A] :
    ((Ico (0 : ℤ) (Q : ℤ)).filter fun (r : ℤ) => A (r : ZMod Q)).card =
      (univ.filter A).card := by
  apply card_bij (fun (r : ℤ) _ => (r : ZMod Q))
  · intro r hr
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hr).2⟩
  · intro r hr s hs he
    have hrI := mem_Ico.mp (mem_filter.mp hr).1
    have hsI := mem_Ico.mp (mem_filter.mp hs).1
    have he' := (ZMod.intCast_eq_intCast_iff' r s Q).mp he
    rwa [Int.emod_eq_of_lt hrI.1 hrI.2, Int.emod_eq_of_lt hsI.1 hsI.2] at he'
  · intro r hr
    refine ⟨(r.val : ℤ), ?_, ?_⟩
    · apply mem_filter.mpr
      constructor
      · exact mem_Ico.mpr ⟨Int.natCast_nonneg _, by exact_mod_cast r.val_lt⟩
      · simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using (mem_filter.mp hr).2
    · simp only [Int.cast_natCast, ZMod.natCast_zmod_val]

/-- In the exact representative interval, gcd=1 is precisely invertibility. -/
theorem int_gcd_eq_one_iff_isUnit (r : ℤ) (P : ℕ) :
    Int.gcd r P = 1 ↔ IsUnit (r : ZMod P) := by
  rw [ZMod.coe_int_isUnit_iff_isCoprime, Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]

/-- A reduction map to a divisor has nonempty constant finite fibres. -/
theorem zmod_castHom_constant_fibers {Q L : ℕ} [NeZero Q] [NeZero L] (hL : L ∣ Q) :
    ∃ k : ℕ, 0 < k ∧ ∀ y : ZMod L,
      (univ.filter fun x : ZMod Q => ZMod.castHom hL (ZMod L) x = y).card = k := by
  simpa using addMonoidHom_constant_fibers (ZMod.castHom hL (ZMod L)).toAddMonoidHom
    (ZMod.castHom_surjective hL)

/-- Counting invertible elements and counting units are the same operation. -/
theorem card_filter_isUnit {R : Type*} [Monoid R] [Fintype R] [Fintype Rˣ]
    [DecidablePred (IsUnit : R → Prop)] :
    (univ.filter fun x : R => IsUnit x).card = Fintype.card Rˣ := by
  rw [← card_univ (α := Rˣ)]
  apply card_bij (fun x hx => (mem_filter.mp hx).2.unit)
  · intro x hx
    exact mem_univ _
  · intro x hx y hy he
    have h := congrArg (fun u : Rˣ => (u : R)) he
    simpa only [IsUnit.unit_spec] using h
  · intro u hu
    refine ⟨(u : R), mem_filter.mpr ⟨mem_univ _, u.isUnit⟩, ?_⟩
    apply Units.ext
    exact IsUnit.unit_spec _

/-- The common fibre size of a surjective finite group homomorphism is exact. -/
theorem monoidHom_fiber_card_mul_eq {G H : Type*} [Group G] [Group H]
    [Fintype G] [Fintype H] [DecidableEq H]
    (f : G →* H) (hf : Function.Surjective f) (y : H) :
    (univ.filter fun x => f x = y).card * Fintype.card H = Fintype.card G := by
  obtain ⟨k, hk, hfib⟩ := monoidHom_constant_fibers f hf
  have htotal := card_filter_preimage_of_constant_fibers f k hfib (fun _ => True)
  simp only [filter_true, card_univ] at htotal
  rw [hfib]
  exact htotal.symm

/-- Reduction of units gives at most one equally weighted target unit fibre.
Noninvertible target residues have an empty fibre. -/
theorem units_cast_fiber_card_mul_le {P d : ℕ} [NeZero P] [NeZero d]
    (hd : d ∣ P) (r : ZMod d) :
    (univ.filter fun u : (ZMod P)ˣ =>
      ZMod.castHom hd (ZMod d) (u : ZMod P) = r).card *
        Fintype.card (ZMod d)ˣ ≤ Fintype.card (ZMod P)ˣ := by
  by_cases hr : IsUnit r
  · have he : (univ.filter fun u : (ZMod P)ˣ =>
        ZMod.castHom hd (ZMod d) (u : ZMod P) = r) =
        (univ.filter fun u => ZMod.unitsMap hd u = hr.unit) := by
      ext u
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · intro h
        apply Units.ext
        change ZMod.castHom hd (ZMod d) (u : ZMod P) = (hr.unit : ZMod d)
        rwa [hr.unit_spec]
      · intro h
        have h' := congrArg (fun v : (ZMod d)ˣ => (v : ZMod d)) h
        change ZMod.castHom hd (ZMod d) (u : ZMod P) = (hr.unit : ZMod d) at h'
        rwa [hr.unit_spec] at h'
    rw [he]
    have hh : (univ.filter fun u => ZMod.unitsMap hd u = hr.unit).card *
        Fintype.card (ZMod d)ˣ = Fintype.card (ZMod P)ˣ := by
      convert monoidHom_fiber_card_mul_eq (ZMod.unitsMap hd)
        (ZMod.unitsMap_surjective hd) hr.unit using 1
    exact hh.le
  · have he : (univ.filter fun u : (ZMod P)ˣ =>
        ZMod.castHom hd (ZMod d) (u : ZMod P) = r) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro u hu
      have h := (mem_filter.mp hu).2
      exact hr (h ▸ (ZMod.unitsMap hd u).isUnit)
    simp only [he, card_empty, zero_mul, Nat.zero_le]

/-- Exact count of residues whose reduction to P is invertible. -/
theorem zmod_unit_preimage_card_mul {Q P : ℕ} [NeZero Q] [NeZero P]
    (hP : P ∣ Q) :
    (univ.filter fun x : ZMod Q => IsUnit (ZMod.castHom hP (ZMod P) x)).card * P =
      Q * Fintype.card (ZMod P)ˣ := by
  obtain ⟨k, hk, hfib⟩ := zmod_castHom_constant_fibers hP
  have htotal := card_filter_preimage_of_constant_fibers
    (ZMod.castHom hP (ZMod P)) k hfib (fun _ => True)
  simp only [filter_true, card_univ, ZMod.card] at htotal
  have hunit : (univ.filter fun x : ZMod Q =>
      IsUnit (ZMod.castHom hP (ZMod P) x)).card = k * Fintype.card (ZMod P)ˣ := by
    have h := card_filter_preimage_of_constant_fibers
      (ZMod.castHom hP (ZMod P)) k hfib (fun y => IsUnit y)
    rwa [card_filter_isUnit] at h
  rw [hunit, htotal]
  ring

/-- Composition of finite residue reductions, in an application-friendly form. -/
theorem zmod_castHom_trans {A B C : ℕ} (hAB : A ∣ B) (hBC : B ∣ C) (x : ZMod C) :
    ZMod.castHom hAB (ZMod A) (ZMod.castHom hBC (ZMod B) x) =
      ZMod.castHom (hAB.trans hBC) (ZMod A) x := by
  exact congrArg (fun f : ZMod C →+* ZMod A => f x) (ZMod.castHom_comp hAB hBC)

section GeneralizedCRT

variable {P g : ℕ} [NeZero P] [NeZero g]

local instance lcmNeZero : NeZero (Nat.lcm P g) :=
  ⟨Nat.lcm_ne_zero (NeZero.ne P) (NeZero.ne g)⟩

local instance gcdNeZero : NeZero (Nat.gcd P g) :=
  ⟨Nat.gcd_ne_zero_left (NeZero.ne P)⟩

/-- The two projections from the lcm modulus jointly determine the residue. -/
theorem zmod_lcm_ext {x y : ZMod (Nat.lcm P g)}
    (hP : ZMod.castHom (Nat.dvd_lcm_left P g) (ZMod P) x =
      ZMod.castHom (Nat.dvd_lcm_left P g) (ZMod P) y)
    (hg : ZMod.castHom (Nat.dvd_lcm_right P g) (ZMod g) x =
      ZMod.castHom (Nat.dvd_lcm_right P g) (ZMod g) y) : x = y := by
  have hPm : x.val ≡ y.val [MOD P] := by
    apply (ZMod.natCast_eq_natCast_iff x.val y.val P).mp
    simpa only [ZMod.castHom_apply, ← ZMod.natCast_val] using hP
  have hgm : x.val ≡ y.val [MOD g] := by
    apply (ZMod.natCast_eq_natCast_iff x.val y.val g).mp
    simpa only [ZMod.castHom_apply, ← ZMod.natCast_val] using hg
  have hLm := Int.modEq_and_modEq_iff_modEq_lcm.mp
    ⟨Int.natCast_modEq_iff.mpr hPm, Int.natCast_modEq_iff.mpr hgm⟩
  rw [Int.lcm_natCast_natCast] at hLm
  have he := (ZMod.intCast_eq_intCast_iff (x.val : ℤ) (y.val : ℤ) (Nat.lcm P g)).mpr hLm
  simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using he

/-- Every compatible pair of residues has a lift modulo the lcm. -/
theorem zmod_lcm_exists (u : ZMod P) (r : ZMod g)
    (hcompat : ZMod.castHom (Nat.gcd_dvd_left P g) (ZMod (Nat.gcd P g)) u =
      ZMod.castHom (Nat.gcd_dvd_right P g) (ZMod (Nat.gcd P g)) r) :
    ∃ x : ZMod (Nat.lcm P g),
      ZMod.castHom (Nat.dvd_lcm_left P g) (ZMod P) x = u ∧
      ZMod.castHom (Nat.dvd_lcm_right P g) (ZMod g) x = r := by
  have hm : u.val ≡ r.val [MOD Nat.gcd P g] := by
    apply (ZMod.natCast_eq_natCast_iff u.val r.val (Nat.gcd P g)).mp
    simpa only [ZMod.castHom_apply, ← ZMod.natCast_val] using hcompat
  let w := Nat.chineseRemainder' hm
  refine ⟨(w.val : ZMod (Nat.lcm P g)), ?_, ?_⟩
  · rw [map_natCast]
    exact ((ZMod.natCast_eq_natCast_iff w.val u.val P).mpr w.property.1).trans
      (ZMod.natCast_zmod_val u)
  · rw [map_natCast]
    exact ((ZMod.natCast_eq_natCast_iff w.val r.val g).mpr w.property.2).trans
      (ZMod.natCast_zmod_val r)

/-- Generalized CRT identifies a fixed g-residue whose P-component is a unit
with the compatible unit fibre modulo gcd(P,g). -/
theorem zmod_lcm_unit_fiber_card (r : ZMod g) :
    (univ.filter fun x : ZMod (Nat.lcm P g) =>
      IsUnit (ZMod.castHom (Nat.dvd_lcm_left P g) (ZMod P) x) ∧
      ZMod.castHom (Nat.dvd_lcm_right P g) (ZMod g) x = r).card =
    (univ.filter fun u : (ZMod P)ˣ =>
      ZMod.castHom (Nat.gcd_dvd_left P g) (ZMod (Nat.gcd P g)) (u : ZMod P) =
      ZMod.castHom (Nat.gcd_dvd_right P g) (ZMod (Nat.gcd P g)) r).card := by
  apply card_bij (fun x hx => (mem_filter.mp hx).2.1.unit)
  · intro x hx
    have hx' := (mem_filter.mp hx).2
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    rw [IsUnit.unit_spec]
    calc
      _ = ZMod.castHom (Nat.gcd_dvd_right P g) (ZMod (Nat.gcd P g))
          (ZMod.castHom (Nat.dvd_lcm_right P g) (ZMod g) x) := by
        rw [zmod_castHom_trans, zmod_castHom_trans]
      _ = _ := by rw [hx'.2]
  · intro x hx y hy he
    apply zmod_lcm_ext
    · have h := congrArg (fun u : (ZMod P)ˣ => (u : ZMod P)) he
      simpa only [IsUnit.unit_spec] using h
    · exact (mem_filter.mp hx).2.2.trans (mem_filter.mp hy).2.2.symm
  · intro u hu
    obtain ⟨x, hxP, hxg⟩ := zmod_lcm_exists (u : ZMod P) r (mem_filter.mp hu).2
    have hxU : IsUnit (ZMod.castHom (Nat.dvd_lcm_left P g) (ZMod P) x) := by
      rw [hxP]
      exact u.isUnit
    refine ⟨x, mem_filter.mpr ⟨mem_univ _, hxU, hxg⟩, ?_⟩
    apply Units.ext
    rw [IsUnit.unit_spec, hxP]

/-- Exact denominator count in the lcm model, expressed without division. -/
theorem zmod_lcm_unit_card_mul_gcd :
    (univ.filter fun x : ZMod (Nat.lcm P g) =>
      IsUnit (ZMod.castHom (Nat.dvd_lcm_left P g) (ZMod P) x)).card * Nat.gcd P g =
      g * Fintype.card (ZMod P)ˣ := by
  have h := zmod_unit_preimage_card_mul (Nat.dvd_lcm_left P g)
  have hPg := Nat.gcd_mul_lcm P g
  have hP : 0 < P := NeZero.pos P
  nlinarith

/-- K4 in the lcm model: the only bias is the unit restriction modulo gcd(P,g). -/
theorem zmod_lcm_unit_fiber_proportion_le (r : ZMod g) :
    ((univ.filter fun x : ZMod (Nat.lcm P g) =>
      IsUnit (ZMod.castHom (Nat.dvd_lcm_left P g) (ZMod P) x) ∧
      ZMod.castHom (Nat.dvd_lcm_right P g) (ZMod g) x = r).card : ℝ) /
      (univ.filter fun x : ZMod (Nat.lcm P g) =>
        IsUnit (ZMod.castHom (Nat.dvd_lcm_left P g) (ZMod P) x)).card ≤
      (Nat.gcd P g : ℝ) / ((g : ℝ) * Nat.totient (Nat.gcd P g)) := by
  let N := (univ.filter fun x : ZMod (Nat.lcm P g) =>
    IsUnit (ZMod.castHom (Nat.dvd_lcm_left P g) (ZMod P) x) ∧
    ZMod.castHom (Nat.dvd_lcm_right P g) (ZMod g) x = r).card
  let D := (univ.filter fun x : ZMod (Nat.lcm P g) =>
    IsUnit (ZMod.castHom (Nat.dvd_lcm_left P g) (ZMod P) x)).card
  have hN : N * Nat.totient (Nat.gcd P g) ≤ Nat.totient P := by
    dsimp only [N]
    rw [zmod_lcm_unit_fiber_card]
    simpa only [ZMod.card_units_eq_totient] using
      units_cast_fiber_card_mul_le (Nat.gcd_dvd_left P g)
        (ZMod.castHom (Nat.gcd_dvd_right P g) (ZMod (Nat.gcd P g)) r)
  have hD : D * Nat.gcd P g = g * Nat.totient P := by
    simpa only [D, ZMod.card_units_eq_totient] using (zmod_lcm_unit_card_mul_gcd (P := P) (g := g))
  have hDpos : 0 < D := by
    apply card_pos.mpr
    refine ⟨1, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    simpa only [map_one] using (isUnit_one : IsUnit (1 : ZMod P))
  have hφpos : 0 < Nat.totient (Nat.gcd P g) := Nat.totient_pos.mpr (NeZero.pos _)
  have hgpos : 0 < g := NeZero.pos g
  have hNR : (N : ℝ) * Nat.totient (Nat.gcd P g) ≤ Nat.totient P := by exact_mod_cast hN
  have hDR : (D : ℝ) * Nat.gcd P g = (g : ℝ) * Nat.totient P := by exact_mod_cast hD
  change (N : ℝ) / D ≤ _
  apply (div_le_div_iff₀ (by positivity : (0 : ℝ) < D)
    (by positivity : (0 : ℝ) < (g : ℝ) * Nat.totient (Nat.gcd P g))).mpr
  nlinarith [mul_le_mul_of_nonneg_right hNR (Nat.cast_nonneg g)]

end GeneralizedCRT

/-- The exact K4 bound in any common multiple Q of P and g. -/
theorem zmod_unit_fiber_proportion_le {Q P g : ℕ}
    [NeZero Q] [NeZero P] [NeZero g]
    (hP : P ∣ Q) (hg : g ∣ Q) (r : ZMod g) :
    ((univ.filter fun x : ZMod Q =>
      IsUnit (ZMod.castHom hP (ZMod P) x) ∧
      ZMod.castHom hg (ZMod g) x = r).card : ℝ) /
      (univ.filter fun x : ZMod Q => IsUnit (ZMod.castHom hP (ZMod P) x)).card ≤
      (Nat.gcd P g : ℝ) / ((g : ℝ) * Nat.totient (Nat.gcd P g)) := by
  let : NeZero (Nat.lcm P g) := ⟨Nat.lcm_ne_zero (NeZero.ne P) (NeZero.ne g)⟩
  have hL : Nat.lcm P g ∣ Q := Nat.lcm_dvd hP hg
  obtain ⟨k, hk, hfib⟩ := zmod_castHom_constant_fibers hL
  let A : ZMod (Nat.lcm P g) → Prop := fun x =>
    IsUnit (ZMod.castHom (Nat.dvd_lcm_left P g) (ZMod P) x)
  let E : ZMod (Nat.lcm P g) → Prop := fun x =>
    ZMod.castHom (Nat.dvd_lcm_right P g) (ZMod g) x = r
  have hreduce := conditional_proportion_of_constant_fibers
    (ZMod.castHom hL (ZMod (Nat.lcm P g))) hk hfib A E
  have he : ((univ.filter fun x : ZMod Q =>
      IsUnit (ZMod.castHom hP (ZMod P) x) ∧
      ZMod.castHom hg (ZMod g) x = r).card : ℝ) /
      (univ.filter fun x : ZMod Q => IsUnit (ZMod.castHom hP (ZMod P) x)).card =
    ((univ.filter fun x : ZMod (Nat.lcm P g) =>
      IsUnit (ZMod.castHom (Nat.dvd_lcm_left P g) (ZMod P) x) ∧
      ZMod.castHom (Nat.dvd_lcm_right P g) (ZMod g) x = r).card : ℝ) /
      (univ.filter fun x : ZMod (Nat.lcm P g) =>
        IsUnit (ZMod.castHom (Nat.dvd_lcm_left P g) (ZMod P) x)).card := by
    simpa only [A, E, zmod_castHom_trans] using hreduce
  rw [he]
  exact zmod_lcm_unit_fiber_proportion_le r

/-- Integer-representative version of K4, with completely literal Finset counts. -/
theorem int_unit_residue_class_proportion_le {Q P g : ℕ}
    [NeZero Q] [NeZero P] [NeZero g]
    (hP : P ∣ Q) (hg : g ∣ Q) (r : ℤ) :
    (((Ico (0 : ℤ) (Q : ℤ)).filter fun m =>
      Int.gcd m P = 1 ∧ m ≡ r [ZMOD (g : ℤ)]).card : ℝ) /
      ((Ico (0 : ℤ) (Q : ℤ)).filter fun m => Int.gcd m P = 1).card ≤
      (Nat.gcd P g : ℝ) / ((g : ℝ) * Nat.totient (Nat.gcd P g)) := by
  have hnum : ((Ico (0 : ℤ) (Q : ℤ)).filter fun m =>
      Int.gcd m P = 1 ∧ m ≡ r [ZMOD (g : ℤ)]).card =
      (univ.filter fun x : ZMod Q =>
        IsUnit (ZMod.castHom hP (ZMod P) x) ∧
        ZMod.castHom hg (ZMod g) x = (r : ZMod g)).card := by
    simpa only [map_intCast, ← int_gcd_eq_one_iff_isUnit,
      ZMod.intCast_eq_intCast_iff] using
      int_Ico_cast_filter_card (Q := Q) (fun x =>
        IsUnit (ZMod.castHom hP (ZMod P) x) ∧
        ZMod.castHom hg (ZMod g) x = (r : ZMod g))
  have hden : ((Ico (0 : ℤ) (Q : ℤ)).filter fun m => Int.gcd m P = 1).card =
      (univ.filter fun x : ZMod Q => IsUnit (ZMod.castHom hP (ZMod P) x)).card := by
    simpa only [map_intCast, ← int_gcd_eq_one_iff_isUnit] using
      int_Ico_cast_filter_card (Q := Q) (fun x => IsUnit (ZMod.castHom hP (ZMod P) x))
  rw [hnum, hden]
  exact zmod_unit_fiber_proportion_le hP hg (r : ZMod g)

/-- Exact size of an integer unit-residue sample, before cancelling the positive P. -/
theorem int_unit_residue_card_mul {Q P : ℕ} [NeZero Q] [NeZero P] (hP : P ∣ Q) :
    ((Ico (0 : ℤ) (Q : ℤ)).filter fun m => Int.gcd m P = 1).card * P =
      Q * Nat.totient P := by
  have hden : ((Ico (0 : ℤ) (Q : ℤ)).filter fun m => Int.gcd m P = 1).card =
      (univ.filter fun x : ZMod Q => IsUnit (ZMod.castHom hP (ZMod P) x)).card := by
    simpa only [map_intCast, ← int_gcd_eq_one_iff_isUnit] using
      int_Ico_cast_filter_card (Q := Q) (fun x => IsUnit (ZMod.castHom hP (ZMod P) x))
  rw [hden]
  simpa only [ZMod.card_units_eq_totient] using zmod_unit_preimage_card_mul hP

end LambertDigits.Thin

#print axioms LambertDigits.Thin.conditional_proportion_of_constant_fibers
#print axioms LambertDigits.Thin.int_Ico_cast_filter_card
#print axioms LambertDigits.Thin.int_unit_residue_class_proportion_le
#print axioms LambertDigits.Thin.int_unit_residue_card_mul
