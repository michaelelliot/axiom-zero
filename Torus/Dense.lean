import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Dynamics.Circle.RotationNumber.TranslationNumber
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel
open Set Topology Filter Function TopologicalSpace

namespace TorusProof
open CircleDeg1Lift

theorem continuous_translation (L : ℝ → CircleDeg1Lift)
    (hc : Continuous (fun p : ℝ × ℝ => L p.1 p.2)) :
    Continuous (fun u => (L u).translationNumber) := by
  have it : ∀ n : ℕ, Continuous (fun u => ((L u)^n) 0) := by
    intro n
    simp only [CircleDeg1Lift.coe_pow]
    induction n with
    | zero => exact continuous_const
    | succ n ih =>
      simp only [iterate_succ_apply']
      exact hc.comp (continuous_id.prodMk ih)
  refine Metric.continuous_iff.mpr fun b ε he => ?_
  obtain ⟨n,hn⟩ := exists_nat_gt (2 / ε)
  have hp : 0 < (n:ℝ) := lt_trans (by positivity) hn
  have h1 : 2 < n*ε := (div_lt_iff₀ he).mp hn
  obtain ⟨δ,hd,hδ⟩ := Metric.continuous_iff.mp (it n) b ((n:ℝ)*ε-2) (by linarith)
  refine ⟨δ,hd,fun a ha => ?_⟩
  have h2 := hδ a ha
  have h3 := (L a).dist_pow_map_zero_mul_translationNumber_le n
  have h4 := (L b).dist_pow_map_zero_mul_translationNumber_le n
  let p := (n:ℝ) * (L a).translationNumber
  let q := (n:ℝ) * (L b).translationNumber
  have h5 : dist p q < n*ε := by
    linarith [dist_triangle_left p q (((L a)^n) 0),
      dist_triangle_left (((L a)^n) 0) q (((L b)^n) 0),
      dist_comm (((L b)^n) 0) (((L a)^n) 0)]
  unfold p q at h5
  rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hp] at h5
  rw [Real.dist_eq]
  exact (mul_lt_mul_iff_right₀ hp).mp h5

theorem pickRow (L : ℝ → CircleDeg1Lift)
    (hc : Continuous (fun p : ℝ × ℝ => L p.1 p.2))
    (hshift : ∀ u v, L (u+1) v = L u v + 1) (α : ℝ) :
    ∃ u, (L u).translationNumber = α := by
  have hplus : ∀ n : ℕ, L n 0 = L 0 0 + n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, hshift, ih, add_assoc]
  have hminus : ∀ n : ℕ, L (-(n:ℝ)) 0 = L 0 0 - n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ]
      have hh := hshift (-((n:ℝ)+1)) 0
      rw [show -((n:ℝ)+1)+1 = -n by ring, ih] at hh
      linarith
  obtain ⟨n,hn⟩ := exists_nat_gt (|α| + |L 0 0| + 1)
  have h1 := (L n).dist_map_zero_translationNumber_le
  have h2 := (L (-(n:ℝ))).dist_map_zero_translationNumber_le
  rw [Real.dist_eq,hplus,abs_le] at h1
  rw [Real.dist_eq,hminus,abs_le] at h2
  have hx : α ∈ Icc (L (-(n:ℝ))).translationNumber (L n).translationNumber := by
    constructor <;> linarith [le_abs_self α, neg_le_abs α, le_abs_self (L 0 0), neg_le_abs (L 0 0)]
  obtain ⟨u,_,hu⟩ := intermediate_value_Icc
    (show -(n:ℝ) ≤ n by linarith [Nat.cast_nonneg (α := ℝ) n])
    (continuous_translation L hc).continuousOn hx
  exact ⟨u,hu⟩
end TorusProof
