import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Algebra.Ring.GeomSum

/-!
# Algebra of diagonal degrees

This file verifies the matrix assertion in Lemma 1. The input is the system
of identities (1) on integral matrices. It does not assert a homology
calculation for a continuous map.
-/
namespace TorusProof
open Matrix Finset
open scoped Matrix

section Algebra
variable {R : Type*} [Ring R] {A B E X : R} {k : ℕ}

private theorem fix_all_powers (h : B * X = X) (i : ℕ) : B ^ i * X = X := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ, mul_assoc, h, ih]

private theorem stabilized (h : B ^ (k + 1) = B) (hk : 0 < k) :
    B ^ k * B ^ k = B ^ k := by
  have h' : B ^ k * B = B := by rw [← pow_succ, h]
  cases k with
  | zero => exact False.elim (Nat.lt_irrefl 0 hk)
  | succ t => rw [pow_succ' B t, ← mul_assoc, ← pow_succ' B t, h', ← pow_succ' B t]

private theorem shift_fixed (hb : B ^ (k + 1) = B)
    (ha : A * E = (∑ i ∈ range (k + 1), B ^ i) * A) :
    B * (A * (E - 1)) = A * (E - 1) := by
  let H := ∑ i ∈ range (k + 1), B ^ i
  have h : (B - 1) * (H - 1) = 0 := by
    dsimp [H]
    rw [mul_sub, mul_geom_sum, hb, mul_one, sub_self]
  have h' : A * (E - 1) = (H - 1) * A := by
    rw [mul_sub, ha, sub_mul, one_mul, mul_one]
  apply sub_eq_zero.mp
  rw [h', ← sub_one_mul, ← mul_assoc, h, zero_mul]

private theorem shift_ev (hb : B ^ (k + 1) = B)
    (ha : A * E = (∑ i ∈ range (k + 1), B ^ i) * A) :
    A * (E - 1) * E = (↑(k+1) : R) * (A * (E - 1)) := by
  have ht : (E - 1) * E = E * (E - 1) := by rw [sub_mul, mul_sub, one_mul, mul_one]
  rw [mul_assoc, ht, ← mul_assoc, ha, mul_assoc, Finset.sum_mul]
  simp only [fix_all_powers (shift_fixed hb ha), Finset.sum_const, Finset.card_range,
    nsmul_eq_mul]

/-- If neither zero nor one is in the spectrum of the diagonal matrix,
the two input matrices must be the identity. This part uses only ring algebra. -/
theorem matrix_rigidity_of_units (hk : 0 < k) (hb : B ^ (k + 1) = B)
    (ha : A * E = (∑ i ∈ range (k + 1), B ^ i) * A)
    (he : E = (∑ i ∈ range k, B ^ i) * A + B ^ k)
    (hu : IsUnit E) (hv : IsUnit (E - 1)) : A = 1 ∧ B = 1 := by
  have hba : B * A = A := hv.mul_right_cancel (by
    rw [mul_assoc]; exact shift_fixed hb ha)
  have he' : E = k • A + B ^ k := by
    rw [he, Finset.sum_mul]
    simp only [fix_all_powers hba, Finset.sum_const, Finset.card_range]
  have hq : B ^ k = 1 := hu.mul_right_cancel (by
    rw [he', one_mul, mul_add, mul_smul_comm, fix_all_powers hba, stabilized hb hk])
  have ha' : A = 1 := hv.mul_right_cancel (by
    rw [one_mul, mul_sub, mul_one, ha, Finset.sum_range_succ, add_mul, fix_all_powers hba]
    calc
      _ = (∑ i ∈ range k, B ^ i) * A := add_sub_cancel_right _ _
      _ = E - 1 := by rw [he, hq, add_sub_cancel_right])
  exact ⟨ha', by simpa [ha'] using hba⟩

end Algebra

section Matrix
variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
variable {A B E : Matrix ι ι K} {k : ℕ}

private theorem possible_root (hk : 0 < k) (hb : B ^ (k + 1) = B)
    (ha : A * E = (∑ i ∈ range (k + 1), B ^ i) * A)
    (he : E = (∑ i ∈ range k, B ^ i) * A + B ^ k)
    {μ : K} (hμ : μ ∈ spectrum K E) : μ = 0 ∨ μ = 1 ∨ μ = ↑(k + 1) := by
  have hv : Module.End.HasEigenvalue E.toLin' μ := by
    rw [Module.End.hasEigenvalue_iff_mem_spectrum, spectrum_toLin']; exact hμ
  obtain ⟨v, ve⟩ := hv.exists_hasEigenvector
  have vn : v ≠ 0 := ve.2
  have ev : E *ᵥ v = μ • v := ve.apply_eq_smul
  by_cases ha0 : A *ᵥ v = 0
  · have eq : B ^ k *ᵥ v = μ • v := by
      rw [he, add_mulVec, ← mulVec_mulVec, ha0, mulVec_zero, zero_add] at ev
      exact ev
    have aux : μ * μ = μ := by
      apply smul_left_injective K vn
      change (μ * μ) • v = μ • v
      rw [mul_smul]
      calc
        μ • μ • v = B ^ k *ᵥ μ • v := by rw [mulVec_smul, eq]
        _ = B ^ k *ᵥ B ^ k *ᵥ v := by rw [eq]
        _ = μ • v := by rw [mulVec_mulVec, stabilized hb hk, eq]
    have hzero : μ * (μ - 1) = 0 := by rw [mul_sub, aux, mul_one, sub_self]
    exact (mul_eq_zero.mp hzero).imp_right (fun h => Or.inl (sub_eq_zero.mp h))
  by_cases h1 : μ = 1
  · exact Or.inr (Or.inl h1)
  have hn : (A * (E - 1)) *ᵥ v ≠ 0 := by
    rw [← mulVec_mulVec, sub_mulVec, ev, one_mulVec, mulVec_sub, mulVec_smul]
    intro hz
    exact h1 (smul_left_injective K ha0 ((sub_eq_zero.mp hz).trans (one_smul K _).symm))
  right; right
  apply smul_left_injective K hn
  have eq := congrArg (fun M : Matrix ι ι K => M *ᵥ v) (shift_ev hb ha)
  rw [← mulVec_mulVec, ev, mulVec_smul, ← mulVec_mulVec v (↑(k + 1) : Matrix ι ι K), natCast_mulVec] at eq
  exact eq


private theorem root_product (m : K) (s : Multiset K)
    (hs : ∀ x ∈ s, x = 0 ∨ x = 1 ∨ x = m) :
    s.prod = 0 ∨ ∃ r ≤ s.card, s.prod = m ^ r ∧ (r = s.card → ∀ x ∈ s, x = m) := by
  induction s using Multiset.induction_on with
  | empty => exact Or.inr ⟨0, by simp⟩
  | cons a s ih =>
    have hs' : ∀ x ∈ s, x = 0 ∨ x = 1 ∨ x = m := fun x hx =>
      hs x (Multiset.mem_cons_of_mem hx)
    rcases ih hs' with hz | ⟨r, hr, heq, hall⟩
    · left; rw [Multiset.prod_cons, hz, mul_zero]
    rcases hs a (Multiset.mem_cons_self _ _) with ha | ha | ha
    · left; rw [Multiset.prod_cons, ha, zero_mul]
    · right
      refine ⟨r, ?_, ?_, ?_⟩
      · rw [Multiset.card_cons]; omega
      · rw [Multiset.prod_cons, ha, one_mul, heq]
      · rw [Multiset.card_cons]; intro h; omega
    · right
      refine ⟨r + 1, ?_, ?_, ?_⟩
      · rw [Multiset.card_cons]; omega
      · rw [Multiset.prod_cons, ha, heq, pow_succ']
      · rw [Multiset.card_cons]
        intro h x hx
        rcases Multiset.mem_cons.mp hx with hxa | hxs
        · exact hxa.trans ha
        · exact hall (Nat.succ.inj h) x hxs

private theorem degree_over_closed [IsAlgClosed K] [CharZero K]
    (hk : 0 < k) (hb : B ^ (k + 1) = B)
    (ha : A * E = (∑ i ∈ range (k + 1), B ^ i) * A)
    (he : E = (∑ i ∈ range k, B ^ i) * A + B ^ k) :
    E.det = 0 ∨ ∃ r ≤ Fintype.card ι, E.det = (↑(k+1) : K) ^ r ∧
      (r = Fintype.card ι → A = 1 ∧ B = 1) := by
  have card : E.charpoly.roots.card = Fintype.card ι := by
    have hc := (IsAlgClosed.splits E.charpoly).natDegree_eq_card_roots
    simpa only [Matrix.charpoly_natDegree_eq_dim] using hc.symm
  have mem (x : K) : x ∈ E.charpoly.roots ↔ x ∈ spectrum K E := by
    rw [Polynomial.mem_roots E.charpoly_monic.ne_zero, Matrix.mem_spectrum_iff_isRoot_charpoly]
  rw [Matrix.det_eq_prod_roots_charpoly, ← card]
  rcases root_product (↑(k+1) : K) E.charpoly.roots
      (fun x hx => possible_root hk hb ha he ((mem x).mp hx)) with h | ⟨r, hr, hprod, hall⟩
  · exact Or.inl h
  refine Or.inr ⟨r, hr, hprod, fun heq => ?_⟩
  apply matrix_rigidity_of_units hk hb ha he
  · apply (spectrum.zero_notMem_iff K).mp
    intro hz
    have hh := hall heq 0 ((mem 0).mpr hz)
    have : (k+1 : ℕ) = 0 := Nat.cast_injective (R := K) (hh.symm.trans (Nat.cast_zero (R := K)).symm)
    omega
  · have h1 : (1 : K) ∉ spectrum K E := by
      intro hone
      have hh := hall heq 1 ((mem 1).mpr hone)
      have : (k+1 : ℕ) = 1 := Nat.cast_injective (R := K) (hh.symm.trans (Nat.cast_one (R := K)).symm)
      omega
    have hu := spectrum.notMem_iff.mp h1
    rw [map_one] at hu
    simpa only [neg_sub] using hu.neg

end Matrix

section IntegerMatrices
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A B E : Matrix ι ι ℤ} {m : ℕ}

/-- Lemma 1, for arbitrary finite index type and any fixed exponent at least two.
    The integer matrices are the two input actions and the diagonal action. -/
theorem degree_spectrum (hm : 2 ≤ m)
    (hb : B ^ m = B)
    (ha : A * E = (∑ i ∈ range m, B ^ i) * A)
    (he : E = (∑ i ∈ range (m-1), B ^ i) * A + B ^ (m-1)) :
    E.det = 0 ∨ ∃ r ≤ Fintype.card ι, E.det = (m : ℤ) ^ r ∧
      (r = Fintype.card ι → A = 1 ∧ B = 1) := by
  cases m with
  | zero => omega
  | succ k =>
    let K := AlgebraicClosure ℚ
    let c := Int.castRingHom K
    let φ : Matrix ι ι ℤ →+* Matrix ι ι K := c.mapMatrix
    have injc : Function.Injective c := Int.cast_injective
    have injφ : Function.Injective φ := Matrix.map_injective injc
    have hb' : φ B ^ (k+1) = φ B := by rw [← map_pow, hb]
    have ha' : φ A * φ E = (∑ i ∈ range (k+1), φ B ^ i) * φ A := by
      simpa only [map_mul, map_sum, map_pow] using congrArg φ ha
    have he' : φ E = (∑ i ∈ range k, φ B ^ i) * φ A + φ B ^ k := by
      simpa only [Nat.succ_sub_one, map_add, map_mul, map_sum, map_pow] using congrArg φ he
    have hd : c E.det = (φ E).det := c.map_det _
    rcases degree_over_closed (by omega) hb' ha' he' with h | ⟨r, hr, hp, hall⟩
    · left; apply injc; rw [hd, h, map_zero]
    refine Or.inr ⟨r, hr, ?_, fun h => ?_⟩
    · apply injc
      rw [hd, hp, map_pow, map_natCast]
    · obtain ⟨ea, eb⟩ := hall h
      exact ⟨injφ (ea.trans (map_one φ).symm), injφ (eb.trans (map_one φ).symm)⟩

/-- The sharp degree threshold implies the input matrices are both identities. -/
theorem maximal_degree_matrices (hm : 2 ≤ m)
    (hb : B ^ m = B)
    (ha : A * E = (∑ i ∈ range m, B ^ i) * A)
    (he : E = (∑ i ∈ range (m-1), B ^ i) * A + B ^ (m-1))
    (hd : (m : ℤ) ^ (Fintype.card ι - 1) < E.det) :
    A = 1 ∧ B = 1 := by
  have hm' : (1 : ℤ) ≤ (m : ℤ) := by omega
  rcases degree_spectrum hm hb ha he with h | ⟨r, hr, ep, eh⟩
  · rw [h] at hd
    exact False.elim ((not_lt.mpr (pow_nonneg (le_trans zero_le_one hm') _)) hd)
  apply eh
  by_contra h
  have hr' : r ≤ Fintype.card ι - 1 := by omega
  rw [ep] at hd
  exact (not_lt.mpr (pow_le_pow_right₀ hm' hr')) hd

end IntegerMatrices

end TorusProof
