import Torus.Rational
import Torus.RatRank
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# Rational inverse implies degree one

Evaluation of a rational function respects ring operations off a finite
exceptional set. Equality there is therefore a rational identity.
-/
noncomputable section
namespace TorusProof.Homogeneous
open Filter Polynomial Function

private abbrev RF := RatFunc ℝ
private def ev (x : ℝ) (a : RF) := RatFunc.eval (RingHom.id ℝ) x a

private theorem ev_form (x : ℝ) (a : RF) :
    ev x a = a.num.eval x / a.denom.eval x := by
  simp only [ev, RatFunc.eval, eval₂_id]

private theorem avoid {p : Polynomial ℝ} (hp : p ≠ 0) :
    ∀ᶠ x : ℝ in cofinite, p.eval x ≠ 0 := by
  rw [eventually_cofinite]
  simp only [ne_eq, not_not]
  exact Polynomial.finite_setOfPred_isRoot hp

private theorem ev_nonzero {a : RF} (ha : a ≠ 0) :
    ∀ᶠ x : ℝ in cofinite, ev x a ≠ 0 := by
  filter_upwards [avoid (RatFunc.num_ne_zero ha), avoid a.denom_ne_zero] with x hn hd
  rw [ev_form]
  exact div_ne_zero hn hd

private theorem ev_add (a b : RF) :
    ∀ᶠ x : ℝ in cofinite, ev x (a+b) = ev x a + ev x b := by
  filter_upwards [avoid a.denom_ne_zero, avoid b.denom_ne_zero] with x ha hb
  exact RatFunc.eval_add (RingHom.id ℝ) x (by rwa [eval₂_id]) (by rwa [eval₂_id])

private theorem ev_mul (a b : RF) :
    ∀ᶠ x : ℝ in cofinite, ev x (a*b) = ev x a * ev x b := by
  filter_upwards [avoid a.denom_ne_zero, avoid b.denom_ne_zero] with x ha hb
  exact RatFunc.eval_mul (RingHom.id ℝ) x (by rwa [eval₂_id]) (by rwa [eval₂_id])

private theorem ev_div (a b : RF) (hb : ∀ᶠ x : ℝ in cofinite, ev x b ≠ 0) :
    ∀ᶠ x : ℝ in cofinite, ev x (a/b) = ev x a / ev x b := by
  have hb' : b ≠ 0 := by
    intro h
    obtain ⟨x,hx⟩ := hb.exists
    exact hx (by rw [h, ev, RatFunc.eval_zero])
  filter_upwards [hb, ev_mul (a/b) b] with x h he
  rw [div_mul_cancel₀ _ hb'] at he
  exact (eq_div_iff h).mpr he.symm

private theorem rat_ext {a b : RF} (h : ∀ᶠ x : ℝ in cofinite, ev x a = ev x b) :
    a = b := by
  by_contra hne
  have hh := (ev_nonzero (sub_ne_zero.mpr hne)).and (h.and (ev_add (a-b) b))
  obtain ⟨x,hx,he,hadd⟩ := hh.exists
  rw [sub_add_cancel, he] at hadd
  exact hx (add_eq_right.mp hadd.symm)

private theorem ev_aeval (a : RF) (p : Polynomial ℝ) :
    ∀ᶠ x : ℝ in cofinite, ev x (aeval a p) = p.eval (ev x a) := by
  induction p using Polynomial.induction_on with
  | C r =>
    filter_upwards with x
    rw [aeval_C, RatFunc.algebraMap_eq_C, eval_C, ev, RatFunc.eval_C]
    rfl
  | add p q hp hq =>
    filter_upwards [hp,hq,ev_add (aeval a p) (aeval a q)] with x ep eq h
    rw [map_add,h,ep,eq,eval_add]
  | monomial n r ih =>
    filter_upwards [ih,ev_mul (aeval a (C r * X ^ n)) a] with x hx h
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X, h, hx]
    simp only [eval_mul, eval_X]

private theorem ev_X (x : ℝ) : ev x RatFunc.X = x := RatFunc.eval_X _ _


private theorem rational_eval {f : Point → Point} (hf : RationalMap f) :
    ∃ a : RF, ∀ᶠ x : ℝ in cofinite, f (finite x) = finite (ev x a) := by
  obtain ⟨P,Q,hQ,he⟩ := hf
  let X' : RF := RatFunc.X
  have hd : ∀ᶠ x : ℝ in cofinite, ev x (aeval X' Q) ≠ 0 := by
    filter_upwards [ev_aeval X' Q, avoid hQ] with x hx hx'
    rwa [hx, show ev x X' = x from ev_X x]
  refine ⟨aeval X' P / aeval X' Q, ?_⟩
  filter_upwards [ev_div (aeval X' P) (aeval X' Q) hd, ev_aeval X' P,
    ev_aeval X' Q, avoid hQ] with x h hP hQ' hx
  rw [h,hP,hQ',show ev x X' = x from ev_X x,he x hx]

private theorem left_inverse_identity {f g : Point → Point} {a : RF}
    (hf : ∀ᶠ x : ℝ in cofinite, f (finite x) = finite (ev x a))
    (hi : LeftInverse g f) (hg : RationalMap g) :
    ∃ P Q : Polynomial ℝ, aeval a P / aeval a Q = RatFunc.X := by
  obtain ⟨P,Q,hQ,he⟩ := hg
  have hset := (Polynomial.finite_setOfPred_isRoot hQ).image finite
  have hp := hset.preimage (hi.injective.comp finite_injective).injOn
  have hav : ∀ᶠ x : ℝ in cofinite, Q.eval (ev x a) ≠ 0 := by
    filter_upwards [hp.compl_mem_cofinite, hf] with x hx h
    intro hz
    exact hx ⟨ev x a, hz, h.symm⟩
  have hd : ∀ᶠ x : ℝ in cofinite, ev x (aeval a Q) ≠ 0 := by
    filter_upwards [ev_aeval a Q, hav] with x hx hx'
    rwa [hx]
  refine ⟨P,Q,rat_ext ?_⟩
  filter_upwards [ev_div (aeval a P) (aeval a Q) hd, ev_aeval a P,
    ev_aeval a Q, hf, hav] with x h hP hQ' hx hz
  rw [h,hP,hQ',ev_X]
  apply finite_injective
  rw [← he _ hz, ← hx, hi (finite x)]

private theorem linear_form {p : Polynomial ℝ} (h : p.natDegree ≤ 1) (x : ℝ) :
    p.eval x = p.coeff 1 * x + p.coeff 0 := by
  have hh := congrArg (Polynomial.eval x) (eq_X_add_C_of_natDegree_le_one h)
  simpa only [eval_add, eval_mul, eval_C, eval_X] using hh

/-- A rational left inverse on the projective line forces degree one. -/
theorem fractional_of_rational_left_inverse {f g : Point → Point}
    (hc : Continuous f) (hi : LeftInverse g f) (hf : RationalMap f) (hg : RationalMap g) :
    FractionalRow f := by
  obtain ⟨a, ha⟩ := rational_eval hf
  obtain ⟨P,Q,he⟩ := left_inverse_identity ha hi hg
  obtain ⟨hn,hd⟩ := rat_rank a P Q he
  apply fractionalRow_of_cofinite hc hi.injective
  refine ⟨a.num.coeff 1, a.num.coeff 0, a.denom.coeff 1, a.denom.coeff 0, ?_⟩
  filter_upwards [avoid a.denom_ne_zero, ha] with x hx h
  rw [← linear_form hn, ← linear_form hd, h, ev_form]
  exact ⟨hx, rfl⟩

theorem rational_inverse_criterion : RationalInverseCriterion :=
  fun _ _ hc _ hi _ hf hg => fractional_of_rational_left_inverse hc hi hf hg

variable {F : Point → Point → Point}

/-- Rationality at each nonzero finite row, with only the finite chart tests. -/
theorem rational_rows_unique (hc : Continuous (uncurry F))
    (hl : ∀ x y, F (F x x) y = F x (F x y))
    (hr : ∀ x : ℝ, x ≠ 0 → RationalMap (F (finite x)))
    (h₀ : ∀ x, F (finite x) (finite 0) = finite x)
    (h₁ : ∀ x, F (finite x) (finite (-x)) = finite 0)
    (h₂ : ∀ x, x ≠ 0 → F (finite x) (finite (1/x)) = infinity) :
    F = law :=
  rational_rows_force_law rational_inverse_criterion hc hl hr h₀ h₁ h₂

/-- The full homogeneous-coordinate conclusion, including projective infinity. -/
theorem rational_rows_formula (hc : Continuous (uncurry F))
    (hl : ∀ x y, F (F x x) y = F x (F x y))
    (hr : ∀ x, RationalMap (F x))
    (h₀ : ∀ x : Point, F x (finite 0) = x)
    (h₁ : ∀ x : Rep, F (point x) (point (opposite x)) = finite 0)
    (h₂ : ∀ x : Rep, F (point x) (point (swap x)) = infinity)
    (x y : Rep) : F (point x) (point y) = point (product x y) :=
  rational_projective_formula rational_inverse_criterion hc hl hr h₀ h₁ h₂ x y

end TorusProof.Homogeneous
