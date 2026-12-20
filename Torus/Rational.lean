import Torus.Homogeneous
import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Projective rigidity with rational rows

The algebraic reduction is isolated in RationalInverseCriterion. The rest
of the proof constructs inverse rows, verifies all hypotheses of that
criterion, and then identifies the unique fractional-linear operation.
-/

noncomputable section
open Function
namespace TorusProof.Homogeneous

/-- A rational formula in the finite chart, away from the zeros of its
denominator. No prescription is made at those zeros or at infinity. -/
def RationalMap (f : Point → Point) : Prop :=
  ∃ P Q : Polynomial ℝ, Q ≠ 0 ∧ ∀ x : ℝ, Q.eval x ≠ 0 →
    f (finite x) = finite (P.eval x / Q.eval x)

/-- The one-variable algebraic statement needed in the proof below. -/
def RationalInverseCriterion : Prop :=
  ∀ f g : Point → Point, Continuous f → Continuous g →
    LeftInverse g f → RightInverse g f → RationalMap f → RationalMap g → FractionalRow f


theorem finite_injective : Injective finite := by
  intro x y h
  simpa [finite, point_eq, same, finiteRep] using h

private theorem dense_except_finite {s : Set ℝ} (hs : s.Finite) : Dense sᶜ := by
  induction s, hs using Set.Finite.induction_on with
  | empty => simp
  | @insert a s _ _ ih =>
    rw [show (insert a s)ᶜ = sᶜ ∩ ({a}ᶜ : Set ℝ) by ext; simp [and_comm]]
    exact ih.inter_of_isOpen_right (dense_compl_singleton a) isOpen_compl_singleton

open Filter in
/-- Two distinct regular inputs force nonzero determinant. The resulting
continuous map to the quotient has the prescribed values at every pole. -/
theorem fractionalRow_of_cofinite {f : Point → Point} (hc : Continuous f) (hi : Injective f)
    (h : ∃ a b c d : ℝ, ∀ᶠ x in cofinite, c*x+d ≠ 0 ∧
      f (finite x) = finite ((a*x+b)/(c*x+d))) : FractionalRow f := by
  obtain ⟨a,b,c,d,h⟩ := h
  obtain ⟨x,hx,ex⟩ := h.exists
  have hne : ∀ᶠ y : ℝ in cofinite, y ≠ x := by
    rw [eventually_cofinite]
    simp
  obtain ⟨y,hyx,hy,ey⟩ := (hne.and h).exists
  have det : a*d - b*c ≠ 0 := by
    intro he
    apply hyx
    apply finite_injective
    apply hi
    rw [ey, ex]
    apply congrArg finite
    apply (div_eq_div_iff hy hx).mpr
    linear_combination (y-x) * he
  have valid (t : ℝ) : a*t+b ≠ 0 ∨ c*t+d ≠ 0 := by
    by_contra! hbad
    apply det
    linear_combination a*hbad.2 - c*hbad.1
  let r : ℝ → Rep := fun t => ⟨(a*t+b,c*t+d), valid t⟩
  have hr : Continuous r := by
    exact (((continuous_const.mul continuous_id).add continuous_const).prodMk
      ((continuous_const.mul continuous_id).add continuous_const)).subtype_mk _
  have hg : Continuous (fun t => point (r t)) := continuous_quotient_mk'.comp hr
  have he : f ∘ finite = fun t => point (r t) := by
    refine Continuous.ext_on (dense_except_finite (eventually_cofinite.mp h))
      (hc.comp finite_continuous) hg ?_
    intro t ht
    obtain ⟨ht,et⟩ := not_not.mp ht
    change f (finite t) = point (r t)
    rw [et, finite, point_eq]
    dsimp only [same, finiteRep, r]
    rw [div_mul_cancel₀ _ ht, one_mul]
  exact ⟨a,b,c,d,fun t => ⟨valid t, congrFun he t⟩⟩

local notation "T" => AddCircle (1 : ℝ)

variable {F : Point → Point → Point}

/-- Continuity extends the first two rules from the finite chart. In circle
coordinates these force both windings, hence conjugacy to an additive law. -/
theorem finite_rules_conjugacy (hc : Continuous (uncurry F))
    (hl : ∀ x y, F (F x x) y = F x (F x y))
    (h₀ : ∀ x, F (finite x) (finite 0) = finite x)
    (h₁ : ∀ x, F (finite x) (finite (-x)) = finite 0) :
    ∃ h : Point ≃ₜ T, ∀ x y, h (F x y) = h x + h y := by
  let N (x : Point) := chart (-chart.symm x)
  have hn : Continuous N := chart.continuous.comp chart.symm.continuous.neg
  have he₀ : (fun x => F x (finite 0)) = id :=
    finite_ext (hc.comp (continuous_id.prodMk continuous_const)) continuous_id h₀
  have he₁ : (fun x => F x (N x)) = fun _ => finite 0 := by
    apply finite_ext (hc.comp (continuous_id.prodMk hn)) continuous_const
    intro x
    have hx : N (finite x) = finite (-x) := chart_negation (finiteRep x)
    change F (finite x) (N (finite x)) = finite 0
    rw [hx, h₁]
  let G : T → T → T := fun x y => chart.symm (F (chart x) (chart y))
  have hG : Continuous (uncurry G) :=
    chart.symm.continuous.comp (hc.comp (chart.continuous.prodMap chart.continuous))
  have hL (x y : T) : G (G x x) y = G x (G x y) := by
    simp only [G, chart.apply_symm_apply, hl]
  have hG₀ (x : T) : G x 0 = x := by
    have h : F (chart x) (finite 0) = chart x := congrFun he₀ (chart x)
    simp only [G, chart_zero, h, chart.symm_apply_apply]
  have hG₁ (x : T) : G x (-x) = 0 := by
    have h : F (chart x) (N (chart x)) = finite 0 := congrFun he₁ (chart x)
    simp only [N, chart.symm_apply_apply] at h
    simp only [G, h, ← chart_zero, chart.symm_apply_apply]
  obtain ⟨L,hL',hp,h₁',h₂'⟩ := circle_winding_of_inverse hG hG₀ hG₁
  obtain ⟨h,he,_⟩ := circle_rigidity_lift (m := 2) le_rfl hG
    (fun x => funext (hL x)) hL' hp h₁' h₂'
  refine ⟨chart.symm.trans h, ?_⟩
  intro x y
  simpa only [Homeomorph.trans_apply, G, chart.apply_symm_apply] using he (chart.symm x) (chart.symm y)

/-- The inverse of the row at finite x is exactly the row at finite −x. -/
theorem opposite_row_inverse (hc : Continuous (uncurry F))
    (hl : ∀ x y, F (F x x) y = F x (F x y))
    (h₀ : ∀ x, F (finite x) (finite 0) = finite x)
    (h₁ : ∀ x, F (finite x) (finite (-x)) = finite 0) (x : ℝ) :
    LeftInverse (F (finite (-x))) (F (finite x)) ∧
      RightInverse (F (finite (-x))) (F (finite x)) := by
  obtain ⟨h,he⟩ := finite_rules_conjugacy hc hl h₀ h₁
  have hz : h (finite 0) = 0 := by
    have h' := he (finite 0) (finite 0)
    rw [h₀] at h'
    exact add_left_cancel (h'.symm.trans (add_zero _).symm)
  have hneg : h (finite (-x)) = -h (finite x) := by
    apply eq_neg_of_add_eq_zero_right
    rw [← he, h₁, hz]
  constructor <;> intro z <;> apply h.injective <;>
    rw [he, he, hneg] <;> abel

/-- Rationality is needed only for the rows with finite nonzero labels.
The three prescribed images are also only used at finite inputs. -/
theorem rational_rows_force_law (criterion : RationalInverseCriterion)
    (hc : Continuous (uncurry F)) (hl : ∀ x y, F (F x x) y = F x (F x y))
    (hr : ∀ x : ℝ, x ≠ 0 → RationalMap (F (finite x)))
    (h₀ : ∀ x, F (finite x) (finite 0) = finite x)
    (h₁ : ∀ x, F (finite x) (finite (-x)) = finite 0)
    (h₂ : ∀ x, x ≠ 0 → F (finite x) (finite (1/x)) = infinity) :
    F = law := by
  apply fractional_rows_force_law hc _ h₀ h₁ h₂
  intro x hx
  obtain ⟨hleft,hright⟩ := opposite_row_inverse hc hl h₀ h₁ x
  exact criterion _ _ (hc.comp (continuous_const.prodMk continuous_id))
    (hc.comp (continuous_const.prodMk continuous_id)) hleft hright
    (hr x hx) (hr (-x) (neg_ne_zero.mpr hx))

/-- Homogeneous-coordinate formulation of the corollary. -/
theorem rational_projective_formula (criterion : RationalInverseCriterion)
    (hc : Continuous (uncurry F)) (hl : ∀ x y, F (F x x) y = F x (F x y))
    (hr : ∀ x, RationalMap (F x))
    (h₀ : ∀ x : Point, F x (finite 0) = x)
    (h₁ : ∀ x : Rep, F (point x) (point (opposite x)) = finite 0)
    (h₂ : ∀ x : Rep, F (point x) (point (swap x)) = infinity)
    (x y : Rep) : F (point x) (point y) = point (product x y) := by
  have hs (t : ℝ) (ht : t ≠ 0) : F (finite t) (finite (1/t)) = infinity := by
    have he : finite (1/t) = point (swap (finiteRep t)) := by
      rw [finite, point_eq]
      dsimp only [same, finiteRep, swap]
      rw [div_mul_cancel₀ _ ht, one_mul]
    rw [he]
    exact h₂ (finiteRep t)
  rw [rational_rows_force_law criterion hc hl (fun _ _ => hr _) (fun _ => h₀ _)
    (fun t => h₁ (finiteRep t)) hs, law_rep]

end TorusProof.Homogeneous
