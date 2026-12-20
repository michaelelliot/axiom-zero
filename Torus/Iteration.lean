import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Tactic.Linarith

/-! Sparse powers in a compact family. No associativity, unit, or winding is used here. -/
open Function Filter Topology
namespace TorusProof
variable {X : Type*} {m : ℕ} {F : X → X → X}

def diagonal (F : X → X → X) (m : ℕ) (x : X) := (F x)^[m - 1] x

theorem sparseRows (hp : ∀ x, F (diagonal F m x) = (F x)^[m])
    (x : X) (j : ℕ) :
    F ((diagonal F m)^[j] x) = (F x)^[m^j] := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iterate_succ_apply', hp, ih, pow_succ, iterate_mul]

theorem sparseInputs (hm : 2 ≤ m)
    (hp : ∀ x, F (diagonal F m x) = (F x)^[m]) (x : X) (j : ℕ) :
    (diagonal F m)^[j] x = (F x)^[m^j - 1] x := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iterate_succ_apply']
    change (F ((diagonal F m)^[j] x))^[m - 1] ((diagonal F m)^[j] x) = _
    rw [sparseRows hp, ih, ← iterate_mul, ← iterate_add_apply, pow_succ]
    have h : 0 < m^j := pow_pos (by omega) _
    rw [Nat.mul_sub, Nat.mul_one]
    have : m^j ≤ m^j*m := Nat.le_mul_of_pos_right _ (by omega)
    congr 2
    omega

variable [MetricSpace X] [CompactSpace X]

/-- The return times work simultaneously for every point in the given row. -/
theorem returns (hF : Continuous (uncurry F)) (hm : 2 ≤ m)
    (hp : ∀ x, F (diagonal F m x) = (F x)^[m]) (x : X)
    (hs : Surjective (F x)) (ε : ℝ) (he : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ ∀ y, dist ((F x)^[n] y) y < ε := by
  obtain ⟨δ,hδ,hmod⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hF) ε he
  let d := fun j : ℕ => (diagonal F m)^[j] x
  obtain ⟨a,φ,hφ,ht⟩ := CompactSpace.tendsto_subseq d
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp ht (δ/2) (half_pos hδ)
  have hnear : dist (d (φ (N+1))) (d (φ N)) < δ := by
    have h1 : dist (d (φ N)) a < δ/2 := hN N le_rfl
    have h2 : dist (d (φ (N+1))) a < δ/2 := hN (N+1) (by omega)
    linarith [dist_triangle_right (d (φ (N+1))) (d (φ N)) a]
  have hj : m^(φ N) < m^(φ (N+1)) :=
    Nat.pow_lt_pow_right (by omega) (hφ (by omega))
  refine ⟨m^(φ (N+1)) - m^(φ N), Nat.sub_pos_of_lt hj, fun y => ?_⟩
  obtain ⟨z,rfl⟩ := hs.iterate (m^(φ N)) y
  rw [← iterate_add_apply, Nat.sub_add_cancel hj.le, ← sparseRows hp, ← sparseRows hp]
  apply hmod (a := (d (φ (N+1)),z)) (b := (d (φ N),z))
  rw [Prod.dist_eq]
  exact max_lt hnear (by simpa using hδ)

theorem rowInjective (hF : Continuous (uncurry F)) (hm : 2 ≤ m)
    (hp : ∀ x, F (diagonal F m x) = (F x)^[m]) (x : X)
    (hs : Surjective (F x)) : Injective (F x) := by
  intro y z heq
  by_contra hne
  obtain ⟨n,hn,h⟩ := returns hF hm hp x hs (dist y z / 2)
    (half_pos (dist_pos.mpr hne))
  cases n with
  | zero => omega
  | succ n =>
    have hy := h y
    have hz := h z
    rw [iterate_succ_apply, heq] at hy
    rw [iterate_succ_apply] at hz
    linarith [dist_triangle_left y z ((F x)^[n] (F x z))]
end TorusProof
