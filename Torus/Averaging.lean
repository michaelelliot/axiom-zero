import Torus.Periodic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Abel
import Torus.Integral

/-!
# Regularity of the change of coordinates by Haar averaging

A measurable set of representatives suffices for the second variable.
The inverse chart maps the closed unit cube to a compact set, on which
differentiation of the row displacement under the integral is valid.
-/
noncomputable section
open MeasureTheory TopologicalSpace Function Set
namespace TorusProof.Winding
variable {ι : Type} [Fintype ι]

/-- Representatives in the half-open unit cube give a measurable section
with range contained in the closed unit cube. -/
private theorem bounded_section (ι : Type) [Fintype ι] :
    ∃ r : Tor ι → V ι, Measurable r ∧ (∀ t, proj (r t) = t) ∧
      ∀ t, r t ∈ Icc (0 : V ι) 1 := by
  let e := AddCircle.measurableEquivIco (1 : ℝ) 0
  let r : Tor ι → V ι := fun t i => (e (t i)).val
  refine ⟨r, Measurable.of_eval (fun i =>
    measurable_subtype_coe.comp (e.measurable.comp (measurable_pi_apply i))), ?_, ?_⟩
  · intro t
    funext i
    exact AddCircle.coe_equivIco (a := (0 : ℝ)) (y := t i)
  · intro t
    refine ⟨fun i => (e (t i)).property.1, fun i => ?_⟩
    have h := (e (t i)).property.2.le
    exact h.trans_eq (zero_add _)

omit [Fintype ι] in
/-- The displacement of the inverse lift is a continuous function on the torus. -/
private theorem inverse_error {H : V ι ≃ₜ V ι}
    (hs : ∀ v a, H (v + inc a) = H v + inc a) :
    ∃ P : Tor ι → V ι, Continuous P ∧ ∀ x, P (proj x) = H.symm x - x := by
  have hs' (v : V ι) (a : Z ι) : H.symm (v + inc a) = H.symm v + inc a := by
    apply H.injective
    rw [hs, H.apply_symm_apply, H.apply_symm_apply]
  let U : V ι × V ι → V ι := fun p => H.symm p.1 - p.1
  have hU : Continuous U := (H.symm.continuous.comp continuous_fst).sub continuous_fst
  have hu (x y : V ι) (a b : Z ι) : U (x + inc a, y + inc b) = U (x,y) := by
    simp only [U, hs', add_sub_add_right_eq_sub]
  obtain ⟨p, hp, he⟩ := descend_periodic hU hu
  exact ⟨fun t => p (t, proj 0), hp.comp (continuous_id.prodMk continuous_const),
    fun x => he x 0⟩

/-- The mean of a translated periodic error equals its original mean. -/
private theorem integral_error_cancel {ν : Measure (Tor ι)} [IsProbabilityMeasure ν]
    [ν.IsAddLeftInvariant] {P : Tor ι → V ι} (hp : Continuous P) (w : V ι) :
    (∫ t, w + P (proj w + t) - P t ∂ν) = w := by
  have hi : Integrable P ν := hp.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have ht : Integrable (fun t => P (proj w + t)) ν :=
    (hp.comp (continuous_const.add continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have ha : Integrable (fun t => w + P (proj w + t)) ν := (integrable_const w).add ht
  rw [integral_sub ha hi, integral_add (integrable_const w) ht,
    integral_add_left_eq_self, add_sub_cancel_right]
  simp

/-- Exact integral identity with a compactly supported probability measure.
The measure is obtained by transporting normalized Haar measure through the
inverse lift after choosing bounded representatives. -/
theorem average_conjugacy {H : V ι ≃ₜ V ι} {L : Family ι} {k : V ι}
    (hs : ∀ v a, H (v + inc a) = H v + inc a)
    (he : ∀ u v, H (L.row u v) = H u + H v + k) :
    ∃ (K : Set (V ι)) (μ : Measure (V ι)), IsCompact K ∧ IsProbabilityMeasure μ ∧
      (∀ᵐ v ∂μ, v ∈ K) ∧ (∀ u, (∫ v, L.row u v - v ∂μ) = H u + k) := by
  let ν := Measure.addHaarMeasure (⊤ : PositiveCompacts (Tor ι))
  let : IsProbabilityMeasure ν :=
    ⟨Measure.addHaarMeasure_self (K₀ := (⊤ : PositiveCompacts (Tor ι)))⟩
  obtain ⟨r, hr, hproj, hcube⟩ := bounded_section ι
  let s : Tor ι → V ι := H.symm ∘ r
  have hsm : Measurable s := H.symm.continuous.measurable.comp hr
  let K := H.symm '' Icc (0 : V ι) 1
  have hK : IsCompact K := isCompact_Icc.image H.symm.continuous
  refine ⟨K, ν.map s, hK, ?_, ?_, ?_⟩
  · exact (Measure.isProbabilityMeasure_map_iff hsm.aemeasurable).mpr inferInstance
  · apply (ae_map_iff hsm.aemeasurable hK.measurableSet).mpr
    exact Filter.Eventually.of_forall (fun t => ⟨r t, hcube t, rfl⟩)
  · obtain ⟨P, hp, hp'⟩ := inverse_error hs
    intro u
    have hc : Continuous (fun v => L.row u v - v) :=
      (L.cont.comp (continuous_const.prodMk continuous_id)).sub continuous_id
    rw [integral_map hsm.aemeasurable hc.aestronglyMeasurable]
    have hdis (t : Tor ι) :
        L.row u (s t) - s t = H u + k + P (proj (H u + k) + t) - P t := by
      have hL : L.row u (s t) = H.symm (H u + k + r t) := by
        apply H.injective
        rw [he, H.apply_symm_apply]
        dsimp only [s, comp_apply]
        rw [H.apply_symm_apply, add_right_comm]
      have h1 : P (proj (H u + k) + t) = H.symm (H u + k + r t) - (H u + k + r t) := by
        simpa only [proj_add, hproj] using hp' (H u + k + r t)
      have h2 : P t = H.symm (r t) - r t := by simpa only [hproj] using hp' (r t)
      rw [hL, h1, h2]
      dsimp only [s, comp_apply]
      abel
    simp_rw [hdis]
    exact integral_error_cancel hp (H u + k)

/-- Integer-equivariant conjugacies of finite-dimensional torus laws
inherit any finite differentiability order of the joint row map. -/
theorem contDiff_conjugacy {n : ℕ} {H : V ι ≃ₜ V ι} {L : Family ι} {k : V ι}
    (hs : ∀ v a, H (v + inc a) = H v + inc a)
    (he : ∀ u v, H (L.row u v) = H u + H v + k)
    (hr : ContDiff ℝ n (uncurry L.row)) : ContDiff ℝ n H := by
  obtain ⟨K, μ, hK, hprob, hμ, hid⟩ := average_conjugacy hs he
  let f := fun u v => L.row u v - v
  have hf : ContDiff ℝ n (uncurry f) := hr.sub contDiff_snd
  have hd := contDiff_integral_compact hK hμ hf
  have heq : (fun u => (∫ v, f u v ∂μ) - k) = H := by
    funext u
    exact (congrArg (· - k) (hid u)).trans (add_sub_cancel_right _ _)
  rw [← heq]
  exact hd.sub contDiff_const

end TorusProof.Winding
end
