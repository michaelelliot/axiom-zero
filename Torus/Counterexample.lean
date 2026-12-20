import Torus.Iteration
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel

/-!
# A finite loop separating the one-exponent law from monassociativity

For each m ≥ 2 take ℤ/(2m) × ℤ/m with a correction in the second coordinate
only when the first coordinate of the left argument is −1. The law at m holds,
but two bracketings of 2m copies of the same element give different values.
The special case m = 2 is a left-alternative loop of order eight.
-/
open Function
namespace TorusProof.FiniteExample

/-- A loop has a two-sided identity, and each division problem has a unique solution. -/
def IsLoop {X : Type*} (F : X → X → X) (e : X) : Prop :=
  (∀ x, F e x = x) ∧ (∀ x, F x e = x) ∧
  (∀ x, Bijective (F x)) ∧ (∀ y, Bijective (fun x => F x y))

/-- Each element belongs to an associative subsemigroup (Hofmann's convention). -/
def Monassociative {X : Type*} (F : X → X → X) : Prop :=
  ∀ a, ∃ S : Set X, a ∈ S ∧
    (∀ x ∈ S, ∀ y ∈ S, F x y ∈ S) ∧
    (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, F (F x y) z = F x (F y z))

lemma powers_commute {X : Type*} {F : X → X → X} (h : Monassociative F)
    (a : X) (k : ℕ) : F ((F a)^[k] a) a = F a ((F a)^[k] a) := by
  obtain ⟨S,ha,hc,hs⟩ := h a
  have mem (n : ℕ) : (F a)^[n] a ∈ S := by
    induction n with
    | zero => exact ha
    | succ n ih => rw [iterate_succ_apply']; exact hc a ha _ ih
  induction k with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply', hs a ha _ (mem n) a ha, ih]

abbrev Carrier (m : ℕ) := ZMod (2*m) × ZMod m

def twist (m : ℕ) (a : ZMod (2*m)) : ZMod (2*m) →+ ZMod m :=
  if a = -1 then (ZMod.castHom (Nat.dvd_mul_left m 2) (ZMod m)).toAddMonoidHom
  else 0

def op (m : ℕ) (x y : Carrier m) : Carrier m :=
  (x.1 + y.1, x.2 + y.2 + twist m x.1 y.1)

variable (m : ℕ)

lemma right_unit (x : Carrier m) : op m x 0 = x := by simp [op]

lemma iter_fst (x : Carrier m) (n : ℕ) : ((op m x)^[n] 0).1 = n • x.1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [iterate_succ_apply']; simp only [op, ih, succ_nsmul, add_comm]

lemma iter_op (x y : Carrier m) (n : ℕ) :
    (op m x)^[n] y = (op m x)^[n] 0 + (y.1, y.2 + n • twist m x.1 y.1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', ih, iterate_succ_apply' _ n 0]
    apply Prod.ext <;> simp only [op, Prod.fst_add, Prod.snd_add, map_add, succ_nsmul] <;> abel

variable [Fact (1 < m)]

theorem order : Fintype.card (Carrier m) = 2*m*m := by
  rw [Fintype.card_prod, ZMod.card, ZMod.card]

lemma twist_multiple (a : ZMod (2*m)) : twist m (m • a) = 0 := by
  unfold twist
  apply ite_eq_right
  intro h
  have h' := congrArg (ZMod.castHom (Nat.dvd_mul_left m 2) (ZMod m)) h
  rw [map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, map_neg, map_one] at h'
  exact (neg_ne_zero.mpr one_ne_zero) h'.symm

theorem loop : IsLoop (op m) 0 := by
  have l (x : Carrier m) : Injective (op m x) := by
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    simp only [op, Prod.mk.injEq, add_right_inj] at h
    obtain ⟨rfl, h⟩ := h
    simp_all
  have r (y : Carrier m) : Injective (fun x => op m x y) := by
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    simp only [op, Prod.mk.injEq, add_left_inj] at h
    obtain ⟨rfl, h⟩ := h
    simp_all
  refine ⟨?_, right_unit m, fun x => ⟨l x, Finite.surjective_of_injective (l x)⟩,
    fun y => ⟨r y, Finite.surjective_of_injective (r y)⟩⟩
  intro x
  have hz : twist m 0 = 0 := by simpa using twist_multiple m 0
  simp [op, hz]

lemma input_eq (x : Carrier m) :
    diagonal (op m) m x = (op m x)^[m] 0 := by
  have hm : 1 < m := Fact.out
  calc
    _ = (op m x)^[m - 1 + 1] 0 := by rw [iterate_succ_apply, right_unit]; rfl
    _ = _ := by rw [Nat.sub_add_cancel (show 1 ≤ m by omega)]

/-- The very same power-law predicate used for the torus. -/
theorem powerLaw (x : Carrier m) : op m (diagonal (op m) m x) = (op m x)^[m] := by
  funext y
  rw [input_eq, iter_op m x y]
  apply Prod.ext <;> simp only [op, Prod.fst_add, Prod.snd_add, iter_fst, twist_multiple]
  simp

lemma generator_powers (n : ℕ) :
    (op m (1,0))^[n] (1,0) = ((n : ZMod (2*m)) + 1, 0) := by
  have hm : 1 < m := Fact.out
  have : Fact (2 < 2*m) := ⟨by omega⟩
  have h : twist m 1 = 0 := ite_eq_right (Ne.symm ZMod.neg_one_ne_one)
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', ih]
    simp [op, h, add_comm]

theorem different_bracketings :
    let x : Carrier m := (1,0)
    let p := (op m x)^[2*m-2] x
    op m p x = (0,1) ∧ op m x p = (0,0) := by
  have hm : 1 < m := Fact.out
  have : Fact (2 < 2*m) := ⟨by omega⟩
  have hp : (op m (1,0))^[2*m-2] (1,0) = (-1,0) := by
    rw [generator_powers, show 2*m-2 = 2*m-1-1 by omega,
      Nat.cast_sub (show 1 ≤ 2*m-1 by omega), Nat.cast_one, sub_add_cancel,
      Nat.cast_sub (show 1 ≤ 2*m by omega), ZMod.natCast_self, Nat.cast_one, zero_sub]
  dsimp only
  rw [hp]
  simp [op, twist, Ne.symm (ZMod.neg_one_ne_one (n := 2*m))]

theorem not_monassociative : ¬ Monassociative (op m) := by
  intro h
  have bad := powers_commute h (1,0) (2*m-2)
  obtain ⟨a,b⟩ := different_bracketings m
  rw [a,b] at bad
  exact one_ne_zero (congrArg Prod.snd bad)

/-- This multiplication fails associativity. -/
theorem not_associative :
    ¬ ∀ x y z, op m (op m x y) z = op m x (op m y z) := by
  intro h
  apply not_monassociative m
  exact fun a => ⟨Set.univ, Set.mem_univ a, fun _ _ _ _ => trivial,
    fun x _ y _ z _ => h x y z⟩

/-- All the examples are continuous on a compact discrete space. -/
theorem compact_witness :
    letI : TopologicalSpace (Carrier m) := ⊥
    CompactSpace (Carrier m) ∧ Continuous (uncurry (op m)) ∧ IsLoop (op m) 0 ∧
      (∀ x, op m (diagonal (op m) m x) = (op m x)^[m]) ∧ ¬ Monassociative (op m) := by
  let : TopologicalSpace (Carrier m) := ⊥
  have : DiscreteTopology (Carrier m) := ⟨rfl⟩
  exact ⟨inferInstance, continuous_of_discreteTopology, loop m, powerLaw m, not_monassociative m⟩

omit [Fact (1 < m)] in
/-- Higher exponent axioms alone do not even imply the left alternative law. -/
theorem higher_not_left_alternative (hm : 2 < m) :
    ¬ ∀ x y, op m (op m x x) y = op m x (op m x y) := by
  intro h
  have h' := congrArg Prod.snd (h (-1,0) (1,0))
  have : Fact (1 < 2*m) := ⟨by omega⟩
  have h₂ : (-1 : ZMod (2*m)) + -1 ≠ -1 := by
    simp
  simp [op, twist, h₂] at h'
  have : Fact (2 < m) := ⟨hm⟩
  exact (ZMod.neg_one_ne_one (n := m)) h'

/-- The complete set of positive exponents for this loop, including all iterated powers of m. -/
theorem exponent_criterion {n : ℕ} (hn : 0 < n) :
    (∀ x, op m (diagonal (op m) n x) = (op m x)^[n]) ↔ m ∣ n ∨ n ≡ 1 [MOD 2*m] := by
  have test (x y : Carrier m) :
      op m (diagonal (op m) n x) y = (op m x)^[n] y ↔
      twist m (n • x.1) y.1 = n • twist m x.1 y.1 := by
    have hd : diagonal (op m) n x = (op m x)^[n] 0 := by
      calc
        _ = (op m x)^[n - 1 + 1] 0 := by rw [iterate_succ_apply, right_unit]; rfl
        _ = _ := by rw [Nat.sub_add_cancel hn]
    rw [hd, iter_op m x y]
    simp only [op, Prod.ext_iff, Prod.fst_add, Prod.snd_add, iter_fst,
      add_assoc, true_and, add_right_inj]
  constructor
  · intro h
    have e := (test (-1,0) (1,0)).mp (congrFun (h _) _)
    by_cases ht : (n : ZMod (2*m)) = 1
    · exact Or.inr ((ZMod.natCast_eq_natCast_iff n 1 (2*m)).mp (by simpa using ht))
    · left
      apply (ZMod.natCast_eq_zero_iff n m).mp
      simpa [twist, ht] using e.symm
  · intro h x
    funext y
    apply (test x y).mpr
    rcases h with ⟨q,rfl⟩ | h
    · rw [mul_smul, twist_multiple, mul_smul]
      simp
    · have hc := (ZMod.natCast_eq_natCast_iff n 1 (2*m)).mpr h
      have hc' := congrArg (ZMod.castHom (Nat.dvd_mul_left m 2) (ZMod m)) hc
      rw [map_natCast, map_natCast] at hc'
      simp [hc, hc']

theorem left_alternative (x y : Carrier 2) :
    op 2 (op 2 x x) y = op 2 x (op 2 x y) :=
  congrFun (powerLaw 2 x) y

/-- The m = 2 witness is a loop of order eight with two distinct fourth powers. -/
theorem eight_element_example :
    Fintype.card (Carrier 2) = 8 ∧ IsLoop (op 2) 0 ∧
      (∀ x y, op 2 (op 2 x x) y = op 2 x (op 2 x y)) ∧ ¬ Monassociative (op 2) ∧
      (let x : Carrier 2 := (1,0)
       let p := op 2 x (op 2 x x)
       op 2 p x = (0,1) ∧ op 2 x p = (0,0)) :=
  ⟨order 2, loop 2, left_alternative, not_monassociative 2, different_bracketings 2⟩

end TorusProof.FiniteExample
