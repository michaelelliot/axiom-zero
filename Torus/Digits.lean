import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.NumberTheory.Multiplicity
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.FieldTheory.Finite.Basic

/-! A uniform bound on the number of summands, independent of the prime-power modulus.
    We prove injectivity of a rectangular set of representatives using LTE.
    Equality of its cardinality with the modulus then yields the desired surjectivity. -/

namespace TorusProof

/-- The first \(p^{ℓ-s}\) powers of \(b\) are distinct modulo \(p^ℓ\),
where \(s\) is the valuation of \(b-1\). -/
private theorem powDistinct {p b ℓ : ℕ} (hp : Nat.Prime p) (ho : Odd p)
    (hb : 1 < b) (hdiv : p ∣ b - 1) (hc : Nat.Coprime p b)
    {i j : ℕ} (hi : i < j) (hj : j < p ^ (ℓ - padicValNat p (b - 1))) :
    ¬ b^i ≡ b^j [MOD p^ℓ] := by
  have : Fact p.Prime := ⟨hp⟩
  intro heq
  have he : 1 ≡ b^(j-i) [MOD p^ℓ] := by
    apply Nat.ModEq.cancel_left_of_coprime (c := b^i) ((hc.pow_left ℓ).pow_right i)
    rwa [mul_one, ← pow_add, Nat.add_sub_of_le hi.le]
  have hlt : 1 < b^(j-i) := one_lt_pow₀ hb (Nat.sub_ne_zero_of_lt hi)
  have hd := (Nat.modEq_iff_dvd' hlt.le).mp he
  have hv := (padicValNat_dvd_iff_le (Nat.sub_ne_zero_of_lt hlt)).mp hd
  have hlte := padicValNat.pow_sub_pow ho hb hdiv (hp.coprime_iff_not_dvd.mp hc)
    (Nat.sub_ne_zero_of_lt hi)
  rw [one_pow] at hlte
  rw [hlte] at hv
  have hd' : p^(ℓ - padicValNat p (b - 1)) ∣ j - i :=
    (padicValNat_dvd_iff_le (Nat.sub_ne_zero_of_lt hi)).mpr (by omega)
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt hi) hd'
  omega

/-- Every residue modulo p^ℓ has a representative made of t copies of m⁰ and
one additional power. The bound on t does not depend on ℓ or the residue. -/
private theorem digitsBlock {p m ℓ : ℕ} (hm : 2 ≤ m) (hp : Nat.Prime p) (ho : Odd p)
    (hc : ¬p ∣ m) (hl : padicValNat p (m^(p-1)-1) ≤ ℓ) (r : ℕ) :
    ∃ t j : ℕ, t < p^padicValNat p (m^(p-1)-1) ∧ r ≡ t + (m^(p-1))^j [MOD p^ℓ] := by
  let b := m^(p-1)
  let s := padicValNat p (b-1)
  have hsl : s ≤ ℓ := hl
  have hcp := hp.coprime_iff_not_dvd.mpr hc
  have hb : 1 < b := one_lt_pow₀ (by omega) (Nat.sub_ne_zero_of_lt hp.one_lt)
  have hdiv : p ∣ b - 1 := (Nat.modEq_iff_dvd' hb.le).mp
    (Nat.ModEq.pow_card_sub_one_eq_one hp hcp.symm).symm
  have hbase : 1 ≡ b [MOD p^s] :=
    (Nat.modEq_iff_dvd' hb.le).mpr pow_padicValNat_dvd
  have hpow (i : ℕ) : 1 ≡ b^i [MOD p^s] := by simpa using hbase.pow i
  let f : Fin (p^s) × Fin (p^(ℓ-s)) → Fin (p^ℓ) :=
    fun x => ⟨(x.1.val + b^x.2.val) % p^ℓ, Nat.mod_lt _ (pow_pos hp.pos _)⟩
  have hinj : Function.Injective f := by
    rintro ⟨t,i⟩ ⟨u,j⟩ he
    have heq : t.val + b^i.val ≡ u.val + b^j.val [MOD p^ℓ] := congrArg Fin.val he
    have heq' := Nat.ModEq.of_dvd (pow_dvd_pow p hsl) heq
    have htu : t.val ≡ u.val [MOD p^s] :=
      Nat.ModEq.add_right_cancel ((hpow i.val).symm.trans (hpow j.val)) heq'
    have htu' : t = u := Fin.ext (htu.eq_of_lt_of_lt t.isLt u.isLt)
    subst u
    have hbij := Nat.ModEq.add_left_cancel' t.val heq
    have hcop : Nat.Coprime p b := hcp.pow_right _
    rcases lt_trichotomy i.val j.val with hij | hij | hij
    · exact (powDistinct hp ho hb hdiv hcop hij j.isLt hbij).elim
    · rw [Fin.ext hij]
    · exact (powDistinct hp ho hb hdiv hcop hij i.isLt hbij.symm).elim
  have hsur : Function.Surjective f := by
    apply ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, ?_⟩).2
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
        ← pow_add, Nat.add_sub_of_le hsl]
  obtain ⟨⟨t,i⟩,he⟩ := hsur ⟨r % p^ℓ, Nat.mod_lt _ (pow_pos hp.pos _)⟩
  exact ⟨t.val, i.val, t.isLt, congrArg Fin.val he.symm⟩

/-- Every residue modulo p^ℓ has a representative made of t copies of m⁰ and
one additional power. The bound on t does not depend on ℓ or the residue. -/
theorem digits {p m ℓ : ℕ} (hm : 2 ≤ m) (hp : Nat.Prime p) (ho : Odd p)
    (hc : ¬p ∣ m) (hl : padicValNat p (m^(p-1)-1) ≤ ℓ) (r : ℕ) :
    ∃ t j : ℕ, t < p^padicValNat p (m^(p-1)-1) ∧ r ≡ t + m^j [MOD p^ℓ] := by
  obtain ⟨t,i,ht,he⟩ := digitsBlock hm hp ho hc hl r
  exact ⟨t,(p-1)*i,ht,by rwa [pow_mul]⟩

/-- A prime can be fixed once for all the approximants of a given base. -/
theorem digits_prime {m : ℕ} (hm : 2 ≤ m) :
    ∃ p : ℕ, Nat.Prime p ∧ Odd p ∧ ¬p ∣ m := by
  obtain ⟨p,hp,h⟩ := Nat.exists_infinite_primes (m+1)
  refine ⟨p,h,h.odd_of_ne_two (by omega),fun he => ?_⟩
  have := Nat.le_of_dvd (show 0 < m by omega) he
  omega

open Function

theorem iterate_modEq {X : Type*} {f : X → X} {q a b : ℕ} (hf : f^[q] = id)
    (h : a ≡ b [MOD q]) : f^[a] = f^[b] := by
  funext x
  have hx : IsPeriodicPt f q x := congrFun hf x
  rw [← hx.iterate_mod_apply a, show a % q = b % q from h, hx.iterate_mod_apply]

/-- Every iterate of a periodic row is a bounded product of the row and a sparse power. -/
theorem digits_iterate {X : Type*} {p m ℓ : ℕ} (hm : 2 ≤ m) (hp : Nat.Prime p)
    (ho : Odd p) (hc : ¬p ∣ m) (hl : padicValNat p (m^(p-1)-1) ≤ ℓ)
    {f : X → X} (hf : f^[p^ℓ] = id) (r : ℕ) :
    ∃ t j : ℕ, t < p^padicValNat p (m^(p-1)-1) ∧ f^[r] = f^[t] ∘ f^[m^j] := by
  obtain ⟨t,j,ht,h⟩ := digits hm hp ho hc hl r
  exact ⟨t,j,ht,(iterate_modEq hf h).trans (iterate_add _ _ _)⟩

/-- For base two every residue is a sum of exactly two powers, allowing repetitions. -/
theorem digitsTwo (ℓ r : ℕ) : ∃ i j : ℕ, r ≡ 2^i + 2^j [MOD 3^ℓ] := by
  by_cases hℓ : ℓ = 0
  · exact ⟨0,0,by rw [hℓ, pow_zero]; exact Nat.modEq_one⟩
  have h3 : 3 ∣ 3^ℓ := dvd_pow_self _ hℓ
  have hval : padicValNat 3 (2^(3-1)-1) = 1 := padicValNat.self (show 1 < 3 by decide)
  have cover (z : ℕ) : ∃ t i : ℕ, t < 3 ∧ z ≡ t + 4^i [MOD 3^ℓ] := by
    have hl : padicValNat 3 (2^(3-1)-1) ≤ ℓ := by rw [hval]; omega
    obtain ⟨t,i,ht,he⟩ := digitsBlock (m := 2) (by decide) Nat.prime_three
      (by decide) (by decide) hl z
    rw [hval, pow_one] at ht
    exact ⟨t,i,ht,he⟩
  have hcop : Nat.Coprime 2 (3^ℓ) := (show Nat.Coprime 2 3 by decide).pow_right _
  have htot := Nat.ModEq.pow_totient hcop
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero
    (Nat.totient_pos.mpr (show 0 < 3^ℓ from pow_pos (by decide) _)).ne'
  rw [hk, pow_succ'] at htot
  have h4 (k : ℕ) : 4^k ≡ 1 [MOD 3] := by
    simpa using (show 4 ≡ 1 [MOD 3] by decide).pow k
  have hunit (z : ℕ) (hz : z ≡ 2 [MOD 3]) :
      ∃ j : ℕ, z ≡ 2^j [MOD 3^ℓ] := by
    obtain ⟨t,i,ht,he⟩ := cover (2^k*z)
    have hh : z ≡ 2 * (t + 4^i) [MOD 3^ℓ] := by
      have hx := htot.mul_right z
      rw [mul_assoc, one_mul] at hx
      exact hx.symm.trans (he.mul_left 2)
    have hm : 2 ≡ 2 * (t + 1) [MOD 3] :=
      (hz.symm.trans (hh.of_dvd h3)).trans (((h4 i).add_left t).mul_left 2)
    have ht0 : t = 0 := by
      unfold Nat.ModEq at hm
      omega
    subst t
    exact ⟨1+2*i,by rw [pow_add, pow_one, pow_mul]; rw [zero_add] at hh; exact hh⟩
  obtain ⟨t,i,ht,he⟩ := cover r
  rcases show t = 0 ∨ t = 1 ∨ t = 2 by omega with ht | ht | ht
  · subst t
    rw [zero_add] at he
    refine ⟨k+2*i,k+2*i,he.trans ?_⟩
    have hh := htot.symm.mul_right (4^i)
    rw [one_mul, mul_assoc, two_mul] at hh
    rw [pow_add, pow_mul]
    exact hh
  · subst t
    exact ⟨0,2*i,by rw [pow_zero, pow_mul]; exact he⟩
  · subst t
    obtain ⟨j,hj⟩ := hunit (1+4^i) ((h4 i).add_left 1)
    refine ⟨0,j,he.trans ?_⟩
    rw [pow_zero, show 2 + 4^i = 1 + (1 + 4^i) by omega]
    exact hj.add_left 1

theorem digitsTwo_iterate {X : Type*} {ℓ : ℕ} {f : X → X}
    (hf : f^[3^ℓ] = id) (r : ℕ) :
    ∃ i j : ℕ, f^[r] = f^[2^i] ∘ f^[2^j] := by
  obtain ⟨i,j,h⟩ := digitsTwo ℓ r
  exact ⟨i,j,(iterate_modEq hf h).trans (iterate_add _ _ _)⟩

end TorusProof
