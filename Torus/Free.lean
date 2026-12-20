import Torus.Rigidity
import Torus.FixedPower

open Function
namespace TorusProof
local notation "C" => AddCircle (1:ℝ)
variable {F : C → C → C} {k : ℕ}

/-- The fixed-point test for arbitrary m=k+1. -/
theorem circle_free_power_iff (hk : 0 < k) (hF : Continuous (uncurry F))
    (hp : ∀ x y, F ((F x)^[k] x) y = (F x)^[k+1] y) :
    (∃ a, ∀ y, (F a)^[k] y ≠ y) ↔ ∃ h : C ≃ₜ C, ∀ x y, h (F x y) = h x + h y := by
  constructor
  · rintro ⟨a,ha⟩
    obtain ⟨L,hL,q,p₁,p₂⟩ := circle_winding_of_fixed_power_free hk hF hp ha
    obtain ⟨h,hh,_⟩ := circle_rigidity_lift (m := k+1) (by omega) hF
      (fun x => funext (hp x)) hL q p₁ p₂
    exact ⟨h,hh⟩
  · rintro ⟨h,hh⟩
    let r := (1/2:ℝ) / k
    obtain ⟨a,ha⟩ := h.surjective (r : C)
    have it (y : C) (j : ℕ) : h ((F a)^[j] y) = j • (r : C) + h y := by
      induction j with
      | zero => simp
      | succ j ih => rw [iterate_succ_apply', hh, ih, ha, succ_nsmul', add_assoc]
    have hr : k • (r:C) = halfTurn := by
      rw [← AddCircle.coe_nsmul, nsmul_eq_mul]
      unfold r halfTurn
      rw [mul_div_cancel₀ _ (by positivity : (k:ℝ) ≠ 0)]
    refine ⟨a,fun y hy => halfTurn_ne_zero ?_⟩
    have he := it y k
    rw [hy, hr] at he
    exact add_right_cancel (he.symm.trans (zero_add _).symm)

theorem circle_free_dichotomy (hk : 0 < k) (hF : Continuous (uncurry F))
    (hp : ∀ x y, F ((F x)^[k] x) y = (F x)^[k+1] y)
    {a : C} (hfree : ∀ y, F a y ≠ y) :
    (∀ x y, (F x)^[k] y = y) ∨ ∃ h : C ≃ₜ C, ∀ x y, h (F x y) = h x + h y := by
  rcases circle_winding_or_finite_order hk hF hp hfree with h | ⟨L,hL,q,p₁,p₂⟩
  · exact Or.inl h
  · obtain ⟨g,hg,_⟩ := circle_rigidity_lift (m := k+1) (by omega) hF
      (fun x => funext (hp x)) hL q p₁ p₂
    exact Or.inr ⟨g,hg⟩
end TorusProof
