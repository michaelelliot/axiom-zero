import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Finite-order smoothness of a parameter integral

The measure can be a pushforward through a measurable section.
On each closed parameter ball times the compact set carrying the measure,
continuity bounds every derivative used in the induction.
-/

noncomputable section
open Function MeasureTheory Filter Topology Metric

namespace TorusProof.Winding
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  {μ : Measure F} [IsFiniteMeasure μ] {K : Set F}

/-- A compactly carried finite measure preserves joint C^n regularity
in the parameter. The compact set need only have full measure. -/
theorem contDiff_integral_compact (hK : IsCompact K) (hs : ∀ᵐ v ∂μ, v ∈ K)
    {n : ℕ} {f : E → F → G} (hf : ContDiff ℝ n (uncurry f)) :
    ContDiff ℝ n (fun u => ∫ v, f u v ∂μ) := by
  induction n generalizing G with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero] at hf ⊢
    refine continuous_iff_continuousAt.mpr fun u => ?_
    obtain ⟨C, hC⟩ := ((isCompact_closedBall u 1).prod hK).exists_bound_of_continuousOn
      hf.continuousOn
    refine continuousAt_of_dominated (F := f) ?_ ?_ (integrable_const C) ?_
    · exact Eventually.of_forall fun x =>
        (hf.comp (continuous_const (y := x) |>.prodMk continuous_id)).aestronglyMeasurable
    · filter_upwards [closedBall_mem_nhds u zero_lt_one] with x hx
      exact hs.mono fun y hy => hC (x,y) ⟨hx, hy⟩
    · exact Eventually.of_forall fun v =>
        (hf.comp (continuous_id.prodMk (continuous_const (y := v)))).continuousAt
  | succ n ih =>
    have hc (x : E) : Continuous (f x) :=
      hf.continuous.comp (continuous_const.prodMk continuous_id)
    rw [Nat.cast_succ, contDiff_succ_iff_hasFDerivAt] at hf ⊢
    obtain ⟨D, hD, hd⟩ := hf
    let g : E → F → E →L[ℝ] G := fun x y =>
      (D (x,y)).comp (ContinuousLinearMap.inl ℝ E F)
    have hg : ContDiff ℝ n (uncurry g) :=
      hD.clm_comp (contDiff_const (c := ContinuousLinearMap.inl ℝ E F))
    refine ⟨_, ih hg, fun u => ?_⟩
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (hc u).continuousOn
    have hi : Integrable (f u) μ :=
      (integrable_const B).mono' (hc u).aestronglyMeasurable (hs.mono fun v hv => hB v hv)
    obtain ⟨C, hC⟩ := ((isCompact_closedBall u 1).prod hK).exists_bound_of_continuousOn
      hg.continuous.continuousOn
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := f) (F' := g)
      (closedBall_mem_nhds u zero_lt_one) ?_ hi ?_ ?_ (integrable_const C) ?_
    · exact Eventually.of_forall fun x => (hc x).aestronglyMeasurable
    · have hgu : Continuous (g u) :=
        hg.continuous.comp (continuous_const.prodMk continuous_id)
      exact hgu.aestronglyMeasurable
    · exact hs.mono fun v hv x hx => hC (x,v) ⟨hx, hv⟩
    · exact Eventually.of_forall fun v x _ =>
        HasFDerivAt.comp (f := fun z : E => (z,v)) (g := uncurry f) (𝕜 := ℝ) x
          (hd (x,v)) (hasFDerivAt_prodMk_left x v)

/-- A measurable change of the integration variable is allowed. In
particular, there is no smoothness requirement on a fundamental-domain
section used to turn torus points into representatives. -/
theorem contDiff_integral_compact_comp {X : Type} [MeasurableSpace X]
    {ν : Measure X} [IsFiniteMeasure ν] {r : X → F}
    (hK : IsCompact K) (hr : AEMeasurable r ν) (hs : ∀ᵐ x ∂ν, r x ∈ K)
    {n : ℕ} {f : E → F → G} (hf : ContDiff ℝ n (uncurry f)) :
    ContDiff ℝ n (fun u => ∫ x, f u (r x) ∂ν) := by
  have hk : ∀ᵐ v ∂ν.map r, v ∈ K := (ae_map_iff hr hK.measurableSet).mpr hs
  have he (u : E) : (∫ v, f u v ∂ν.map r) = ∫ x, f u (r x) ∂ν := by
    have hc : Continuous (f u) := hf.continuous.comp (continuous_const.prodMk continuous_id)
    exact integral_map hr hc.aestronglyMeasurable
  simp_rw [← he]
  exact contDiff_integral_compact hK hk hf

end TorusProof.Winding
