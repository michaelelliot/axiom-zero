import Torus.Homology
import Torus.Iteration

/-!
# Sharpness of the diagonal degree bound

The triangular fold in the draft is a quarter minus the distance to a quarter
turn. This gives one continuous formula, including at the seam. Combining
these rows with addition on a chosen set of coordinates realizes each
positive degree in the spectrum, including the nonassociative threshold.
-/

noncomputable section
open Function
namespace TorusProof.Sharpness
open TorusProof.Winding
local notation "T" => AddCircle (1 : ℝ)

def q : T := ↑((1 : ℝ)/4)
def p (x : T) : ℝ := 1/4 - ‖x - q‖
def arc (x y : T) : T := x + ↑(p (y - x))

theorem p_range (x : T) : -(1/4 : ℝ) ≤ p x ∧ p x ≤ 1/4 := by
  have h := AddCircle.norm_le_half_period 1 (x := x-q) one_ne_zero
  rw [abs_one] at h
  unfold p
  constructor <;> linarith [norm_nonneg (x-q)]

theorem p_fix {x : ℝ} (h : -(1/4 : ℝ) ≤ x ∧ x ≤ 1/4) : p ↑x = x := by
  unfold p q
  rw [← AddCircle.coe_sub, (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr,
    abs_of_nonpos (by linarith : x - 1/4 ≤ 0)]
  · linarith
  · rw [abs_one, abs_le]
    constructor <;> linarith

theorem arc_continuous : Continuous (uncurry arc) :=
  continuous_fst.add ((AddCircle.continuous_mk' 1).comp
    (continuous_const.sub ((continuous_snd.sub continuous_fst).sub continuous_const).norm))

theorem arc_same (x : T) : arc x x = x := by
  have h0 : p 0 = 0 := by simpa using p_fix (x := 0) (by norm_num)
  simp [arc, h0]

theorem arc_retract (x y : T) : arc x (arc x y) = arc x y := by
  simp only [arc, add_sub_cancel_left, p_fix (p_range _)]

theorem q_steps :
    arc (arc 0 q) (q+q) = q+q ∧ arc 0 (arc q (q+q)) = 0 ∧ q+q ≠ 0 := by
  have hq : p q = 1/4 := p_fix (by norm_num)
  have hqq : p (q+q) = 0 := by
    unfold p
    rw [add_sub_cancel_left]
    unfold q
    rw [(AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr] <;> norm_num
  have h1 : arc 0 q = q := by simp only [arc, sub_zero, zero_add, hq]; rfl
  have h2 : arc q (q+q) = q+q := by simp only [arc, add_sub_cancel_left, hq]; rfl
  rw [h1, h2]
  refine ⟨rfl, by simp [arc, hqq], ?_⟩
  unfold q
  rw [← AddCircle.coe_add, Ne, AddCircle.coe_eq_zero_iff_of_mem_Ico (by norm_num [Set.mem_Ico])]
  norm_num

variable {ι : Type} [DecidableEq ι] (s : Finset ι)

def mixed (x y : Tor ι) : Tor ι := fun i =>
  if i ∈ s then x i + y i else arc (x i) (y i)

theorem mixed_continuous : Continuous (uncurry (mixed s)) := by
  refine continuous_pi fun i => ?_
  have hx := (continuous_apply (A := fun _ : ι => T) i).comp
    (continuous_fst (X := Tor ι) (Y := Tor ι))
  have hy := (continuous_apply (A := fun _ : ι => T) i).comp
    (continuous_snd (X := Tor ι) (Y := Tor ι))
  by_cases hi : i ∈ s
  · simp only [uncurry, mixed, ite_eq_left hi]
    exact hx.add hy
  · simp only [uncurry, mixed, ite_eq_right hi]
    have h := arc_continuous.comp (hx.prodMk hy)
    simpa only [Function.comp_def, uncurry] using h

lemma mixed_iterate (x y : Tor ι) (k : ℕ) (i : ι) :
    ((mixed s x)^[k] y) i =
      if i ∈ s then k • x i + y i else if k = 0 then y i else arc (x i) (y i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply']
    by_cases hi : i ∈ s
    · simp only [mixed, ite_eq_left hi] at *
      rw [ih, succ_nsmul]
      abel
    · simp only [mixed, ite_eq_right hi, Nat.succ_ne_zero, ↓reduceIte] at *
      rw [ih]
      split <;> simp [arc_retract]

variable {m : ℕ}

theorem mixed_diagonal (hm : 0 < m) (x : Tor ι) (i : ι) :
    Winding.diagonal m (mixed s) x i = if i ∈ s then m • x i else x i := by
  rw [Winding.diagonal, mixed_iterate]
  rw [← succ_nsmul, Nat.sub_add_cancel hm, arc_same]
  simp

theorem mixed_powerLaw (hm : 0 < m) (x : Tor ι) :
    mixed s (Winding.diagonal m (mixed s) x) = (mixed s x)^[m] := by
  funext y i
  rw [mixed_iterate]
  simp only [mixed, mixed_diagonal s hm, hm.ne', ↓reduceIte]
  split <;> rfl

theorem mixed_nonassoc {i : ι} (hi : i ∉ s) :
    ¬ ∀ x y z, mixed s (mixed s x y) z = mixed s x (mixed s y z) := by
  intro h
  have bad := congrFun (h 0 (fun _ => q) (fun _ => q+q)) i
  simp only [mixed, ite_eq_right hi, Pi.zero_apply, q_steps.1, q_steps.2.1] at bad
  exact q_steps.2.2 bad

theorem mixed_free_row (hs : s.Nonempty) :
    ∃ x, ∀ y, mixed s x y ≠ y := by
  obtain ⟨i,hi⟩ := hs
  refine ⟨fun _ => q+q, fun y hy => q_steps.2.2 ?_⟩
  simpa [mixed,hi] using congrFun hy i

variable [Fintype ι]
theorem mixed_degree (hm : 0 < m) :
    degree (Winding.diagonal m (mixed s)) (diagonal_continuous (mixed_continuous s) m)
      = (m : ℤ)^s.card := by
  let d : ι → ℤ := fun i => if i ∈ s then m else 1
  let L : V ι × V ι → V ι := fun z i => (d i : ℝ) * z.1 i
  have hc : Continuous L := continuous_pi fun i =>
    continuous_const.mul ((continuous_apply i).comp continuous_fst)
  have h : Profile (fun x _ => Winding.diagonal m (mixed s) x) (Matrix.diagonal d) 0 := by
    refine ⟨L, hc, ?_, ?_⟩
    · intro x y
      funext i
      dsimp only
      rw [mixed_diagonal s hm]
      by_cases hi : i ∈ s
      · rw [ite_eq_left hi]
        change ((↑(d i) * x i : ℝ) : T) = m • (↑(x i) : T)
        rw [← AddCircle.coe_nsmul, nsmul_eq_mul]
        simp [d,hi]
      · simp [L, d, proj, hi]
    · intro x y a b
      funext i
      simp [L, inc, Matrix.mulVec_diagonal, mul_add]
  rw [degree_eq_det _ h, Matrix.det_diagonal]
  unfold d
  rw [← Finset.prod_filter]
  simp

/-- At the next degree below the maximum, the operation can fail associativity.
In dimensions at least two it can even have a fixed-point-free left translation. -/
theorem sharp_threshold (hm : 2 ≤ m) (i : ι) :
    ∃ (F : Tor ι → Tor ι → Tor ι) (hF : Continuous (uncurry F)),
      (∀ x, F (Winding.diagonal m F x) = (F x)^[m]) ∧
      degree (Winding.diagonal m F) (diagonal_continuous hF m) =
        (m : ℤ)^(Fintype.card ι - 1) ∧
      (¬ ∀ x y z, F (F x y) z = F x (F y z)) ∧
      (1 < Fintype.card ι → ∃ x, ∀ y, F x y ≠ y) := by
  let t := Finset.univ.erase i
  have hc : t.card = Fintype.card ι - 1 := Finset.card_erase_of_mem (Finset.mem_univ i)
  refine ⟨mixed t, mixed_continuous t, mixed_powerLaw t (by omega), ?_,
    mixed_nonassoc t (Finset.notMem_erase i _), ?_⟩
  · rw [mixed_degree t (by omega), hc]
  · intro hn
    apply mixed_free_row
    rw [← Finset.card_pos, hc]
    omega

/-- A constant operation gives diagonal degree zero in positive dimension. -/
theorem zero_degree [Nonempty ι] (hm : 2 ≤ m) :
    ∃ (F : Tor ι → Tor ι → Tor ι) (hF : Continuous (uncurry F)),
      (∀ x, F (Winding.diagonal m F x) = (F x)^[m]) ∧
      degree (Winding.diagonal m F) (diagonal_continuous hF m) = 0 := by
  let F : Tor ι → Tor ι → Tor ι := fun _ _ => 0
  have it (n : ℕ) (hn : 0 < n) (x y : Tor ι) : (F x)^[n] y = 0 := by
    cases n with
    | zero => omega
    | succ n => rw [iterate_succ_apply']
  refine ⟨F, continuous_const, fun x => funext fun y => (it m (by omega) x y).symm, ?_⟩
  have h : Profile (fun x _ => Winding.diagonal m F x) 0 0 := by
    have hh : Winding.diagonal m F = fun _ => 0 := funext fun x => it (m-1) (by omega) x x
    rw [hh]
    exact profile_const 0
  rw [degree_eq_det _ h, Matrix.det_zero]

end TorusProof.Sharpness
