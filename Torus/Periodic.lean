import Torus.Homology
import Torus.Iteration
import Mathlib.FieldTheory.Finite.Basic

/-!
# Periodic rows with prescribed displacement

The topological inputs are explicit hypotheses, Brouwer on a closed ball
and Newman’s theorem on finite cyclic actions.
-/
noncomputable section
open Function

namespace TorusProof.Winding

/-- A joint lift with identity winding matrices. -/
structure Family (ι : Type) where
  row : V ι → V ι → V ι
  cont : Continuous (uncurry row)
  shift : ∀ u v a b, row (u + inc a) (v + inc b) = row u v + inc (a+b)

variable {ι : Type} {F : Tor ι → Tor ι → Tor ι}

def Family.Projects (L : Family ι) (F : Tor ι → Tor ι → Tor ι) : Prop :=
  ∀ u v, proj (L.row u v) = F (proj u) (proj v)

theorem Profile.family [Fintype ι] [DecidableEq ι] (h : Profile F 1 1) :
    ∃ L : Family ι, L.Projects F := by
  obtain ⟨l, hl, hp, hs⟩ := h
  simp only [Matrix.one_mulVec] at hs
  exact ⟨⟨curry l, hl, hs⟩, hp⟩

theorem Family.displacement_bound [Fintype ι] (L : Family ι) :
    ∃ C : ℝ, ∀ u v, ‖L.row u v - (u + v)‖ ≤ C := by
  let U : V ι × V ι → V ι := fun t => L.row t.1 t.2 - (t.1 + t.2)
  have hU : Continuous U := L.cont.sub (continuous_fst.add continuous_snd)
  have hh (x y : V ι) (a b : Z ι) : U (x + inc a, y + inc b) = U (x,y) := by
    simp only [U, L.shift, inc_add]
    rw [add_add_add_comm x, add_sub_add_right_eq_sub]
  obtain ⟨u, hu, he⟩ := descend_periodic hU hh
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hu.continuousOn
  refine ⟨C, fun x y => ?_⟩
  have h := hC (proj x, proj y) (Set.mem_univ _)
  rw [he] at h
  exact h

theorem Family.Projects.iter {L : Family ι} (h : L.Projects F) (u v : V ι) (k : ℕ) :
    proj ((L.row u)^[k] v) = (F (proj u))^[k] (proj v) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply', h, ih, iterate_succ_apply']

theorem inc_nsmul (k : ℕ) (a : Z ι) : inc (k • a) = k • inc a :=
  (AddMonoidHom.mk' inc inc_add).map_nsmul k a

theorem Family.iter_shift (L : Family ι) (u v : V ι) (a b : Z ι) (k : ℕ) :
    (L.row (u + inc a))^[k] (v + inc b) = (L.row u)^[k] v + inc (k • a + b) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply', ih, iterate_succ_apply', L.shift, succ_nsmul', add_assoc]

theorem Family.iter_deck (L : Family ι) (u v : V ι) (b : Z ι) (k : ℕ) :
    (L.row u)^[k] (v + inc b) = (L.row u)^[k] v + inc b := by
  simpa using L.iter_shift u v 0 b k

variable [Fintype ι]

/-- The fixed point theorem on a closed ball, restricted to global maps. -/
def BallFixedPoint (ι : Type) [Fintype ι] : Prop :=
  ∀ R : ℝ, 0 < R → ∀ f : V ι → V ι, Continuous f →
    (∀ x, ‖x‖ ≤ R → ‖f x‖ ≤ R) → ∃ x, f x = x

/-- The only input about periodic transformations. A continuous map of
finite positive order is automatically a homeomorphism. -/
def BoundedPeriodicity (ι : Type) [Fintype ι] : Prop :=
  ∀ U : V ι → V ι, Continuous U → (∃ C : ℝ, ∀ x, ‖U x - x‖ ≤ C) →
    ∀ d : ℕ, 0 < d → U^[d] = id → U = id

theorem bound_periodic {g : V ι → V ι} (hg : Continuous g)
    (hs : ∀ x a, g (x + inc a) = g x) : ∃ C : ℝ, ∀ x, ‖g x‖ ≤ C := by
  let G : V ι × V ι → V ι := fun t => g t.1
  have hc : Continuous G := hg.comp continuous_fst
  have hh (x y : V ι) (a b : Z ι) : G (x + inc a, y + inc b) = G (x,y) := hs x a
  obtain ⟨u, hu, he⟩ := descend_periodic hc hh
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hu.continuousOn
  refine ⟨C, fun x => ?_⟩
  have h := hC (proj x, proj 0) (Set.mem_univ _)
  rw [he] at h
  exact h

theorem surjective_of_shift (hB : BallFixedPoint ι) {g : V ι → V ι}
    {n : ℕ} (hn : 0 < n) (hg : Continuous g)
    (hs : ∀ x a, g (x + inc a) = g x + inc (n • a)) : Surjective g := by
  intro w
  let b : V ι → V ι := fun x => g x - (n : ℝ) • x
  have hc : Continuous b := hg.sub (continuous_id.const_smul (n : ℝ))
  have hper (x : V ι) (a : Z ι) : b (x + inc a) = b x := by
    simp only [b, hs, smul_add, inc_nsmul, Nat.cast_smul_eq_nsmul, add_sub_add_right_eq_sub]
  obtain ⟨C, hC⟩ := bound_periodic hc hper
  let f : V ι → V ι := fun x => (n : ℝ)⁻¹ • (w - b x)
  let R : ℝ := max 1 (‖(n : ℝ)⁻¹‖ * (‖w‖ + C))
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hf : Continuous f := ((continuous_const (y := w)).sub hc).const_smul (n : ℝ)⁻¹
  have hball (x : V ι) (_ : ‖x‖ ≤ R) : ‖f x‖ ≤ R := by
    unfold f
    rw [norm_smul]
    exact le_trans (mul_le_mul_of_nonneg_left
      (le_trans (norm_sub_le _ _) (add_le_add_right (hC x) _)) (norm_nonneg _)) (le_max_right _ _)
  obtain ⟨x, hx⟩ := hB R hR f hf hball
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hy := congrArg (fun y : V ι => (n : ℝ) • y) hx
  dsimp only [f, b] at hy
  rw [smul_inv_smul₀ hn', sub_eq_iff_eq_add', sub_add_cancel] at hy
  exact ⟨x, hy.symm⟩

namespace Family
variable (L : Family ι) {m : ℕ}

omit [Fintype ι] in
theorem iter_cont (k : ℕ) : Continuous (fun x : V ι × V ι => (L.row x.1)^[k] x.2) := by
  induction k with
  | zero => exact continuous_snd
  | succ k ih =>
    simp only [iterate_succ_apply']
    exact L.cont.comp (continuous_fst.prodMk ih)

omit [Fintype ι] in
theorem diag_cont (m : ℕ) : Continuous (TorusProof.diagonal L.row m) :=
  (L.iter_cont (m - 1)).comp (continuous_id.prodMk continuous_id)

omit [Fintype ι] in
theorem diag_shift (hm : 2 ≤ m) (x : V ι) (a : Z ι) (k : ℕ) :
    (TorusProof.diagonal L.row m)^[k] (x + inc a) =
      (TorusProof.diagonal L.row m)^[k] x + inc ((m^k) • a) := by
  have hd (v : V ι) (b : Z ι) :
      TorusProof.diagonal L.row m (v + inc b) = TorusProof.diagonal L.row m v + inc (m • b) := by
    unfold TorusProof.diagonal
    rw [L.iter_shift, ← succ_nsmul, Nat.sub_add_cancel (by omega)]
  induction k with
  | zero => simp
  | succ k ih => rw [iterate_succ_apply', ih, hd, iterate_succ_apply', pow_succ', mul_smul]

theorem diag_difference_onto (hB : BallFixedPoint ι) (hm : 2 ≤ m) {k : ℕ} (hk : 0 < k) :
    Surjective (fun x => (TorusProof.diagonal L.row m)^[k] x - x) := by
  have hh : 1 < m^k := one_lt_pow₀ (by omega) hk.ne'
  apply surjective_of_shift hB (n := m^k-1) (by omega)
    (((L.diag_cont m).iterate k).sub continuous_id)
  intro x a
  rw [Pi.sub_apply, Pi.sub_apply, id_eq, id_eq, L.diag_shift hm, add_sub_add_comm]
  have h' : inc ((m^k) • a) = inc ((m^k-1) • a) + inc a := by
    rw [← inc_add, ← succ_nsmul, Nat.sub_add_cancel (by omega)]
  rw [h', add_sub_cancel_right]

theorem row_onto (hB : BallFixedPoint ι) (u : V ι) : Surjective (L.row u) := by
  apply surjective_of_shift hB (n := 1) (by decide)
    (L.cont.comp (continuous_const.prodMk continuous_id))
  intro x a
  simpa using L.iter_deck u x a 1

theorem exact_power (hB : BallFixedPoint ι) (hm : 2 ≤ m) (hL : L.Projects F)
    (hp : ∀ x, F ((F x)^[m-1] x) = (F x)^[m]) :
    ∀ u, L.row (TorusProof.diagonal L.row m u) = (L.row u)^[m] := by
  let A : V ι × V ι → V ι := fun t => L.row (TorusProof.diagonal L.row m t.1) t.2
  let B : V ι × V ι → V ι := fun t => (L.row t.1)^[m] t.2
  have ha : Continuous A := L.cont.comp ((L.diag_cont m).prodMap continuous_id)
  have hb : Continuous B := L.iter_cont m
  have he (t : V ι × V ι) : proj (A t) = proj (B t) := by
    unfold A B TorusProof.diagonal
    rw [hL, hL.iter, hL.iter, hp]
  obtain ⟨w, hw⟩ := L.diag_difference_onto hB hm (k := 1) (by decide) 0
  have hfix : TorusProof.diagonal L.row m w = w := sub_eq_zero.mp hw
  have hh : A (w,w) = B (w,w) := by
    change L.row (TorusProof.diagonal L.row m w) w = (L.row w)^[m] w
    have hpow : (L.row w)^[m] w = L.row w (TorusProof.diagonal L.row m w) := by
      unfold TorusProof.diagonal
      rw [← iterate_succ_apply' (L.row w), Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
    rw [hpow, hfix]
  intro u
  funext v
  have h := diff_const ha hb he (u,v) (w,w)
  rw [hh, sub_self, sub_eq_zero] at h
  exact h

theorem prescribed_power (hB : BallFixedPoint ι) (hm : 2 ≤ m) (hL : L.Projects F)
    (hp : ∀ x, F ((F x)^[m-1] x) = (F x)^[m]) {k : ℕ} (hk : 0 < k) (z : Z ι) :
    ∃ u : V ι, ∀ v, (L.row u)^[m^k-1] v = v + inc z := by
  obtain ⟨u, hu⟩ := L.diag_difference_onto hB hm hk (inc z)
  have hd : (TorusProof.diagonal L.row m)^[k] u = u + inc z := sub_eq_iff_eq_add'.mp hu
  have hs := sparseRows (L.exact_power hB hm hL hp) u k
  rw [hd] at hs
  have hh : 1 < m^k := one_lt_pow₀ (by omega) hk.ne'
  refine ⟨u, fun v => ?_⟩
  obtain ⟨x, rfl⟩ := L.row_onto hB u v
  rw [← iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega), ← hs]
  simpa using L.shift u x z 0

/-- Undo the translation before taking the finite-order iterate. -/
theorem extract_period (hN : BoundedPeriodicity ι)
    {u : V ι} {q d : ℕ} (hd : 0 < d) (z : Z ι)
    (he : ∀ v, (L.row u)^[q*d] v = v + inc (d • z)) :
    ∀ v, (L.row u)^[q] v = v + inc z := by
  let U : V ι → V ι := fun v => (L.row u)^[q] v - inc z
  have hU : Continuous U :=
    ((L.iter_cont q).comp (continuous_const.prodMk continuous_id)).sub continuous_const
  have hshift (v : V ι) (a : Z ι) : U (v + inc a) = U v + inc a := by
    unfold U
    rw [L.iter_deck, add_sub_right_comm]
  have hb := bound_periodic (g := fun v => U v - v) (hU.sub continuous_id)
    (fun x a => by simp only [hshift, add_sub_add_right_eq_sub])
  have haux (v : V ι) (k : ℕ) : (L.row u)^[q*k] v = U^[k] v + inc (k • z) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, Nat.add_comm, iterate_add_apply, ih, L.iter_deck, iterate_succ_apply',
        succ_nsmul', inc_add, ← add_assoc]
      unfold U
      rw [sub_add_cancel]
  have hfix : U^[d] = id := by
    funext v
    exact add_right_cancel ((haux v d).symm.trans (he v))
  have h := hN U hU hb d hd hfix
  exact fun v => sub_eq_iff_eq_add.mp (congrFun h v)

/-- Prescribed periodic drift for every denominator coprime to m.
The displacement z is q times the rational drift vector. -/
theorem periodic_drift (hB : BallFixedPoint ι) (hN : BoundedPeriodicity ι)
    (hm : 2 ≤ m) (hL : L.Projects F) (hp : ∀ x, F ((F x)^[m-1] x) = (F x)^[m])
    (q : ℕ) (hq : 0 < q) (hc : Nat.Coprime m q) (z : Z ι) :
    ∃ u : V ι, ∀ v, (L.row u)^[q] v = v + inc z := by
  have hk := Nat.totient_pos.mpr hq
  have hh : 1 < m^q.totient := one_lt_pow₀ (by omega) hk.ne'
  have hdvd : q ∣ m^q.totient-1 :=
    (Nat.modEq_iff_dvd' hh.le).mp (Nat.ModEq.pow_totient hc).symm
  obtain ⟨d, hd⟩ := hdvd
  have hdpos : 0 < d := Nat.pos_of_ne_zero (by intro h; rw [h, Nat.mul_zero] at hd; omega)
  obtain ⟨u, hu⟩ := L.prescribed_power hB hm hL hp hk (d • z)
  rw [hd] at hu
  exact ⟨u, L.extract_period hN hdpos z hu⟩

end Family

/-- Newman's no-small-orbits theorem, specialized to finite cyclic actions
and the open unit ball. The period need not be minimal. -/
def NoSmallFiniteActions (ι : Type) [Fintype ι] : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ f : V ι → V ι, Continuous f → ∀ d : ℕ, 0 < d → f^[d] = id →
    (∀ x, ‖x‖ < 1 → ∀ j < d, ‖f^[j] x - x‖ < ε) → f = id

theorem boundedPeriodicity_of_noSmallFiniteActions (hN : NoSmallFiniteActions ι) :
    BoundedPeriodicity ι := by
  obtain ⟨ε, hε, hn⟩ := hN
  rintro U hc ⟨C, hC⟩ d hd hu
  have hC0 : 0 ≤ C := le_trans (norm_nonneg _) (hC 0)
  have hb (x : V ι) (k : ℕ) : ‖U^[k] x - x‖ ≤ (k : ℝ) * C := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [iterate_succ_apply', Nat.cast_succ, add_mul, one_mul, add_comm]
      exact (norm_sub_le_norm_sub_add_norm_sub _ (U^[k] x) _).trans (add_le_add (hC _) ih)
  let t := ε / ((d : ℝ) * C + 1)
  have hd' : 0 < (d : ℝ) * C + 1 := add_pos_of_nonneg_of_pos
    (mul_nonneg (Nat.cast_nonneg _) hC0) zero_lt_one
  have ht : 0 < t := div_pos hε hd'
  let f : V ι → V ι := fun x => t • U (t⁻¹ • x)
  have hf : Continuous f :=
    (hc.comp (continuous_id.const_smul t⁻¹)).const_smul t
  have hiter (x : V ι) (j : ℕ) : f^[j] x = t • U^[j] (t⁻¹ • x) := by
    induction j with
    | zero => exact (smul_inv_smul₀ ht.ne' x).symm
    | succ j ih =>
      rw [iterate_succ_apply', ih, iterate_succ_apply']
      unfold f
      rw [inv_smul_smul₀ ht.ne']
  have hfd : f^[d] = id := by
    funext x
    rw [hiter, hu, id_eq, id_eq, smul_inv_smul₀ ht.ne']
  have hsmall (x : V ι) (_ : ‖x‖ < 1) (j : ℕ) (hj : j < d) : ‖f^[j] x - x‖ < ε := by
    have hl : (j : ℝ) * C ≤ (d : ℝ) * C :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj.le) hC0
    have hgt : ‖U^[j] (t⁻¹ • x) - t⁻¹ • x‖ < (d : ℝ) * C + 1 :=
      lt_of_le_of_lt ((hb _ _).trans hl) (lt_add_one _)
    calc
      _ = ‖t • (U^[j] (t⁻¹ • x) - t⁻¹ • x)‖ := by
        rw [smul_sub, smul_inv_smul₀ ht.ne', hiter]
      _ = t * ‖U^[j] (t⁻¹ • x) - t⁻¹ • x‖ := by rw [norm_smul, Real.norm_of_nonneg ht.le]
      _ < t * ((d : ℝ) * C + 1) := mul_lt_mul_of_pos_left hgt ht
      _ = ε := div_mul_cancel₀ _ hd'.ne'
  have hfix := hn f hf d hd hfd hsmall
  funext x
  have he : t • U (t⁻¹ • t • x) = t • x := congrFun hfix (t • x)
  rw [inv_smul_smul₀ ht.ne'] at he
  have h := congrArg (fun u : V ι => t⁻¹ • u) he
  simpa only [id_eq, inv_smul_smul₀ ht.ne'] using h

variable {m : ℕ}

/-- Surjectivity upstairs gives surjectivity downstairs. Compact recurrence
then makes each row a homeomorphism. -/
theorem Family.Projects.rows_homeomorph {L : Family ι} (hL : L.Projects F)
    (hB : BallFixedPoint ι) (hF : Continuous (uncurry F)) (hm : 2 ≤ m)
    (hp : ∀ x, F ((F x)^[m-1] x) = (F x)^[m]) (x : Tor ι) :
    ∃ e : Tor ι ≃ₜ Tor ι, ⇑e = F x := by
  have hs : Surjective (F x) := by
    obtain ⟨u, rfl⟩ := proj_surjective x
    intro y
    obtain ⟨w, rfl⟩ := proj_surjective y
    obtain ⟨v, rfl⟩ := L.row_onto hB u w
    exact ⟨proj v, (hL u v).symm⟩
  let e := Equiv.ofBijective (F x) ⟨rowInjective hF hm hp x hs, hs⟩
  have hc : Continuous e := hF.comp (continuous_const.prodMk continuous_id)
  exact ⟨hc.homeoOfEquivCompactToT2, rfl⟩

theorem periodic_rows_of_maximal_degree [DecidableEq ι]
    (hB : BallFixedPoint ι) (hN : NoSmallFiniteActions ι) (hF : Continuous (uncurry F))
    (hm : 2 ≤ m) (hp : ∀ x, F ((F x)^[m-1] x) = (F x)^[m])
    (hd : (m : ℤ) ^ (Fintype.card ι - 1) < degree (diagonal m F) (diagonal_continuous hF m)) :
    ∃ L : Family ι, L.Projects F ∧
      (∀ x, ∃ e : Tor ι ≃ₜ Tor ι, ⇑e = F x) ∧
      (∀ q : ℕ, 0 < q → Nat.Coprime m q → ∀ z : Z ι, ∃ u, ∀ v, (L.row u)^[q] v = v + inc z) := by
  obtain ⟨L, hL⟩ := (maximal_degree_profile hF hm hp hd).family
  exact ⟨L, hL, hL.rows_homeomorph hB hF hm hp,
    L.periodic_drift hB (boundedPeriodicity_of_noSmallFiniteActions hN) hm hL hp⟩

end TorusProof.Winding
