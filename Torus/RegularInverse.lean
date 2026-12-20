import Torus.Periodic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Group.Quotient

/-!
# Regularity of the inverse coordinate map

Differentiating the translation identity in its second argument compares
the ranges of the derivatives of H at any two points. Modulo one fixed
range, H has zero derivative everywhere. The mean value theorem makes
this quotient map constant, and surjectivity forces the range to be full.
-/

open Function
namespace TorusProof.Winding

section Abstract
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : E ≃ₜ E} {L : E → E → E} {k : E}

omit [FiniteDimensional ℝ E] in
private lemma derivative_in_range (hH : Differentiable ℝ H)
    (hL : ∀ u, Differentiable ℝ (L u))
    (he : ∀ u v, H (L u v) = H u + H v + k) (z y w : E) :
    fderiv ℝ H y w ∈ (fderiv ℝ H z).toLinearMap.range := by
  obtain ⟨u, hu⟩ := H.surjective (H z - k - H y)
  have hz : L u y = z := H.injective (by rw [he, hu, sub_add_cancel, sub_add_cancel])
  have hcomp := (hH (L u y)).hasFDerivAt.comp y (hL u y).hasFDerivAt
  have heq : (H ∘ L u) = fun t => H u + H t + k := funext (he u)
  rw [heq, hz] at hcomp
  have hder := hcomp.unique (((hH y).hasFDerivAt.const_add (H u)).add_const k)
  exact ⟨fderiv ℝ (L u) y w, congrArg (fun D : E →L[ℝ] E => D w) hder⟩

/-- The conjugacy has invertible derivative everywhere, even when the
rows are only assumed individually differentiable. -/
theorem derivative_bijective_of_translation (hH : Differentiable ℝ H)
    (hL : ∀ u, Differentiable ℝ (L u))
    (he : ∀ u v, H (L u v) = H u + H v + k) (z : E) :
    Bijective (fderiv ℝ H z) := by
  let S := (fderiv ℝ H z).toLinearMap.range
  have : IsClosed (S : Set E) := S.closed_of_finiteDimensional
  have hzero (y : E) : fderiv ℝ (S.mkQL ∘ H) y = 0 := by
    rw [(S.mkQL.hasFDerivAt.comp y (hH y).hasFDerivAt).fderiv]
    apply ContinuousLinearMap.ext
    intro w
    exact (Submodule.Quotient.mk_eq_zero S).mpr (derivative_in_range hH hL he z y w)
  have hconst := is_const_of_fderiv_eq_zero (S.mkQL.differentiable.comp hH) hzero
  have hs : Surjective (fderiv ℝ H z).toLinearMap := by
    intro v
    obtain ⟨x, hx⟩ := H.surjective v
    obtain ⟨y, hy⟩ := H.surjective 0
    have hv := hconst x y
    rw [comp_apply, comp_apply, hx, hy, map_zero] at hv
    exact (Submodule.Quotient.mk_eq_zero S).mp hv
  exact ⟨LinearMap.injective_iff_surjective.mpr hs, hs⟩

/-- A homeomorphism intertwining differentiable rows with translations
inherits the same nonzero degree of smoothness for its inverse. -/
theorem contDiff_symm_of_translation {n : WithTop ℕ∞} (hn : n ≠ 0)
    (hH : ContDiff ℝ n H) (hL : ∀ u, Differentiable ℝ (L u))
    (he : ∀ u v, H (L u v) = H u + H v + k) :
    ContDiff ℝ n H.symm := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  let D := fderiv ℝ H (H.symm x)
  have hb := derivative_bijective_of_translation (hH.differentiable hn) hL he (H.symm x)
  let e := (LinearEquiv.ofBijective D.toLinearMap hb).toContinuousLinearEquiv
  have hd : HasFDerivAt H (e : E →L[ℝ] E) (H.symm x) :=
    (hH.differentiable hn (H.symm x)).hasFDerivAt
  exact H.toOpenPartialHomeomorph.contDiffAt_symm (a := x) (f₀' := e)
    (Set.mem_univ x) hd hH.contDiffAt

end Abstract

/-- Application to the jointly smooth lift of the torus law. -/
theorem Family.contDiff_symm {ι : Type} [Fintype ι]
    {H : V ι ≃ₜ V ι} {L : Family ι} {k : V ι} {n : ℕ}
    (hn : 1 ≤ n) (hH : ContDiff ℝ n H) (hL : ContDiff ℝ n (uncurry L.row))
    (he : ∀ u v, H (L.row u v) = H u + H v + k) :
    ContDiff ℝ n H.symm := by
  have hn' : (n : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  exact contDiff_symm_of_translation hn' hH
    (fun u => (hL.comp ((contDiff_const (c := u)).prodMk contDiff_id)).differentiable hn') he

end TorusProof.Winding
