import Torus.Iteration
import Mathlib.Tactic.Abel

open Function
namespace TorusProof

/-- A single straightened row with dense sparse orbit determines the whole product. -/
theorem conjugateOfDenseRow {X : Type*} [TopologicalSpace X] [T2Space X]
    [AddCommGroup X] [ContinuousAdd X] {F : X → X → X} {m : ℕ} (hm : 2 ≤ m)
    (hF : Continuous (uncurry F)) (hp : ∀ x, F (diagonal F m x) = (F x)^[m])
    (h : X ≃ₜ X) (a α : X) (ha : ∀ y, h (F a y) = h y + α)
    (hd : DenseRange fun j : ℕ => (m^j : ℕ) • α) :
    ∃ g : X ≃ₜ X, (∀ x y, g (F x y) = g x + g y) ∧
      ∀ x, g x = h x + (α - h a) := by
  let g := h.trans (Homeomorph.addRight (α - h a))
  have hg : ∀ x, g x = h x + (α - h a) := fun _ => rfl
  have hi : ∀ (i : ℕ) (y : X), g ((F a)^[i] y) = g y + i • α := by
    intro i y
    induction i with
    | zero => simp
    | succ i ih =>
      rw [iterate_succ_apply', hg, ha, succ_nsmul, ← add_assoc, ← ih, hg]; abel
  let v := fun j : ℕ => (diagonal F m)^[j] a
  have hv : ∀ j, g (v j) = (m^j : ℕ) • α := by
    intro j
    have hz : 1 ≤ m^j := pow_pos (show 0 < m by omega) _
    have hga : g a = α := by rw [hg]; abel
    unfold v
    rw [sparseInputs hm hp, hi, hga, add_comm, ← succ_nsmul, Nat.sub_add_cancel hz]
  have hvd : DenseRange v := by
    have hv' : v = g.symm ∘ fun j : ℕ => (m^j : ℕ) • α := by
      funext j
      rw [comp_apply, ← hv, g.symm_apply_apply]
    rw [hv']
    exact g.symm.surjective.denseRange.comp hd g.symm.continuous
  refine ⟨g,fun x y => ?_,hg⟩
  have eq : (fun z => g (F z y)) = (fun z => g z + g y) := by
    apply hvd.equalizer (g.continuous.comp (hF.comp (continuous_id.prodMk continuous_const)))
      (g.continuous.add continuous_const)
    funext j
    simp only [comp_apply, Pi.add_apply, hv, id_eq, uncurry_apply_pair]
    rw [show F (v j) = (F a)^[m^j] from sparseRows hp a j, hi, add_comm]
  exact congrFun eq x
end TorusProof
