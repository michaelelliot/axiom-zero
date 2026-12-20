import Torus.Periodic
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Interface to the prime-order version of Newman's theorem

The predicate below matches the statement of HSFormal.NewmanPrimeOrder,
proved in HSFormal/Newman/Newman.lean. This module checks the reduction
from that statement to the bounded-displacement consequence.
-/

noncomputable section
open Function
namespace TorusProof.Winding

/-- The statement proved there by HSFormal.Newman.newmanPrimeOrder. -/
def NewmanPrimeOrder : Prop :=
  ∀ (n : ℕ) (M : Type) [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [ConnectedSpace M] (U : Set M),
    IsOpen U → U.Nonempty →
    ∃ ε > 0, ∀ q : ℕ, q.Prime → ∀ f : M ≃ₜ M, (∀ x, f^[q] x = x) →
      (∀ k : ℕ, ∀ x ∈ U, dist (f^[k] x) x < ε) → ∀ x, f x = x

variable {ι : Type} [Fintype ι]

/-- A single chart identifies the sup-norm coordinate space with Euclidean space. -/
@[instance_reducible] def coordinateChart (ι : Type) [Fintype ι] :
    ChartedSpace (EuclideanSpace ℝ (Fin (Fintype.card ι))) (V ι) := by
  let e : V ι ≃L[ℝ] EuclideanSpace ℝ (Fin (Fintype.card ι)) :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [Module.finrank_pi, finrank_euclideanSpace_fin])
  let c := e.toHomeomorph.toOpenPartialHomeomorph
  exact ⟨{c}, fun _ => c, fun x => Set.mem_univ x, fun _ => rfl⟩

/-- A continuous map of positive finite period has a continuous inverse. -/
private def asHomeo {X : Type} [TopologicalSpace X] {g : X → X}
    (hc : Continuous g) {q : ℕ} (hq : 0 < q) (h : g^[q] = id) : X ≃ₜ X where
  toFun := g
  invFun := g^[q-1]
  left_inv := by
    intro x
    rw [← iterate_succ_apply g (q-1) x, Nat.succ_eq_add_one, Nat.sub_add_cancel (show 1 ≤ q from hq), h, id_eq]
  right_inv := by
    intro x
    rw [← iterate_succ_apply' g (q-1) x, Nat.succ_eq_add_one, Nat.sub_add_cancel (show 1 ≤ q from hq), h, id_eq]
  continuous_toFun := hc
  continuous_invFun := hc.iterate _

/-- Reduce arbitrary positive periods to prime periods with the same orbit bound. -/
theorem noSmallFiniteActions_of_newman (h : NewmanPrimeOrder) :
    NoSmallFiniteActions ι := by
  let _ := coordinateChart ι
  obtain ⟨ε,hε,prime⟩ := h (Fintype.card ι) (V ι) (Metric.ball 0 1)
    Metric.isOpen_ball ⟨0, Metric.mem_ball_self zero_lt_one⟩
  refine ⟨ε,hε,?_⟩
  intro f hc d hd hper hsmall
  have hb (k : ℕ) (x : V ι) (hx : x ∈ Metric.ball (0 : V ι) 1) :
      dist (f^[k] x) x < ε := by
    have hp : IsPeriodicPt f d x := congrFun hper x
    rw [← hp.iterate_mod_apply k, dist_eq_norm]
    exact hsmall x (by simpa [Metric.mem_ball] using hx) _ (Nat.mod_lt k hd)
  clear hsmall
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases h1 : d = 1
    · simpa [h1] using hper
    obtain ⟨p,hp,r,rfl⟩ := Nat.exists_prime_and_dvd h1
    have hr : 0 < r := Nat.pos_of_mul_pos_left hd
    have hpr : (f^[r])^[p] = id := by rw [← iterate_mul, Nat.mul_comm, hper]
    have hg := prime p hp (asHomeo (hc.iterate r) hp.pos hpr)
      (fun x => congrFun hpr x) (fun k x hx => by
        change dist (((f^[r])^[k]) x) x < ε
        rw [← iterate_mul]
        exact hb _ x hx)
    exact ih r (lt_mul_of_one_lt_left hr hp.one_lt) hr (funext hg)

/-- Bridge to the hypothesis used by periodic-row extraction. -/
theorem boundedPeriodicity_of_newman (h : NewmanPrimeOrder) : BoundedPeriodicity ι :=
  boundedPeriodicity_of_noSmallFiniteActions (noSmallFiniteActions_of_newman h)

end TorusProof.Winding
