import Torus.Verified
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Tactic.FieldSimp

/-!
# Rescaled iterates of a lift of the diagonal

The limit and the error estimate hold on any real Banach space.
On the torus, equivariance of a lift makes the error term bounded and
gives a semiconjugacy homotopic to the identity. The rigidity theorem
then gives an exact criterion for the existence of a compatible law.
-/

noncomputable section
open Function Filter Topology

namespace TorusProof.Winding

section Banach
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {m : ℕ} {d : E → E} {M : ℝ}

/-- The jth approximation to the change of coordinates. -/
def rescaledIterate (m : ℕ) (d : E → E) (j : ℕ) (v : E) : E :=
  (m : ℝ)⁻¹ ^ j • d^[j] v

/-- The candidate coordinate map, defined pointwise. -/
def scalingLimit (m : ℕ) (d : E → E) (v : E) : E :=
  limUnder atTop fun j : ℕ => rescaledIterate m d j v

private lemma cast_gt_one (hm : 2 ≤ m) : 1 < (m : ℝ) :=
  by exact_mod_cast (show 1 < m from hm)

/-- The incremental error is exactly the rescaled displacement. -/
theorem rescaledIterate_sub (hm : 2 ≤ m) (d : E → E) (v : E) (j : ℕ) :
    rescaledIterate m d (j+1) v - rescaledIterate m d j v =
      (m : ℝ)⁻¹ ^ (j+1) • (d (d^[j] v) - m • d^[j] v) := by
  have hm0 := (zero_lt_one.trans (cast_gt_one hm)).ne'
  unfold rescaledIterate
  rw [iterate_succ_apply', smul_sub, ← Nat.cast_smul_eq_nsmul ℝ, pow_succ,
    mul_smul, mul_smul, inv_smul_smul₀ hm0]

private lemma rescaled_step (hm : 2 ≤ m) (hM : ∀ v, ‖d v - m • v‖ ≤ M) (v : E) (j : ℕ) :
    dist (rescaledIterate m d j v) (rescaledIterate m d (j+1) v) ≤
      M / m * (m : ℝ)⁻¹ ^ j := by
  rw [dist_comm, dist_eq_norm, rescaledIterate_sub hm, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (hM _) (by positivity)).trans_eq ?_
  rw [pow_succ, div_eq_mul_inv]
  ring

variable [CompleteSpace E]

theorem tendsto_rescaledIterate (hm : 2 ≤ m) (hM : ∀ v, ‖d v - m • v‖ ≤ M) (v : E) :
    Tendsto (fun j => rescaledIterate m d j v) atTop (𝓝 (scalingLimit m d v)) :=
  (cauchySeq_of_le_geometric _ _ (inv_lt_one_of_one_lt₀ (cast_gt_one hm))
    (rescaled_step hm hM v)).tendsto_limUnder

/-- The uniform geometric error bound, including j = 0. -/
theorem scalingLimit_bound (hm : 2 ≤ m) (hM : ∀ v, ‖d v - m • v‖ ≤ M) (v : E) (j : ℕ) :
    ‖scalingLimit m d v - rescaledIterate m d j v‖ ≤ M / (((m : ℝ) - 1) * m ^ j) := by
  have hm' := cast_gt_one hm
  have hm0 := zero_lt_one.trans hm'
  have hm1 := sub_pos.mpr hm'
  rw [← dist_eq_norm, dist_comm]
  refine (dist_le_of_le_geometric_of_tendsto _ _ (inv_lt_one_of_one_lt₀ hm')
    (rescaled_step hm hM v) (tendsto_rescaledIterate hm hM v) j).trans_eq ?_
  rw [inv_pow, show 1 - (m : ℝ)⁻¹ = ((m : ℝ) - 1) / m by field_simp]
  field_simp

theorem uniform_rescaledIterate (hm : 2 ≤ m) (hM : ∀ v, ‖d v - m • v‖ ≤ M) :
    TendstoUniformly (rescaledIterate m d) (scalingLimit m d) atTop := by
  have ht : Tendsto (fun j : ℕ => M / (((m : ℝ) - 1) * m ^ j)) atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (inv_lt_one_of_one_lt₀ (cast_gt_one hm))).const_mul (M / ((m : ℝ) - 1))
    simpa only [inv_pow, ← div_eq_mul_inv, div_mul_eq_div_div, mul_zero] using h
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with j hj
  intro v
  rw [dist_eq_norm]
  exact (scalingLimit_bound hm hM v j).trans_lt hj

theorem continuous_scalingLimit (hm : 2 ≤ m) (hd : Continuous d)
    (hM : ∀ v, ‖d v - m • v‖ ≤ M) : Continuous (scalingLimit m d) :=
  (uniform_rescaledIterate hm hM).continuous
    (Eventually.of_forall (fun j => (hd.iterate j).const_smul ((m : ℝ)⁻¹ ^ j))).frequently

/-- Shifting the index once gives the exact semiconjugacy equation. -/
theorem scalingLimit_semiconj (hm : 2 ≤ m) (hM : ∀ v, ‖d v - m • v‖ ≤ M) (v : E) :
    scalingLimit m d (d v) = m • scalingLimit m d v := by
  have hm0 := (zero_lt_one.trans (cast_gt_one hm)).ne'
  have he (j : ℕ) : m • rescaledIterate m d (j+1) v = rescaledIterate m d j (d v) := by
    simp only [rescaledIterate, iterate_succ_apply, ← Nat.cast_smul_eq_nsmul ℝ,
      pow_succ', mul_smul, smul_inv_smul₀ hm0]
  have ht := ((tendsto_add_atTop_iff_nat 1).mpr
    (tendsto_rescaledIterate hm hM v)).const_smul m
  simp only [he] at ht
  exact tendsto_nhds_unique (tendsto_rescaledIterate hm hM (d v)) ht

/-- Any other exact semiconjugacy with bounded displacement has the
same values as the limit. No invertibility assumption is used. -/
theorem scalingLimit_unique (hm : 2 ≤ m) (hM : ∀ v, ‖d v - m • v‖ ≤ M)
    {H : E → E} {B : ℝ} (hb : ∀ v, ‖H v - v‖ ≤ B)
    (he : ∀ v, H (d v) = m • H v) : scalingLimit m d = H := by
  have hm' := cast_gt_one hm
  have hm0 := (zero_lt_one.trans hm').ne'
  funext v
  have hi (j : ℕ) : H (d^[j] v) = (m : ℝ) ^ j • H v := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [iterate_succ_apply', he, ih, pow_succ', mul_smul, Nat.cast_smul_eq_nsmul]
  refine tendsto_nhds_unique (tendsto_rescaledIterate hm hM v)
    (tendsto_iff_dist_tendsto_zero.mpr ?_)
  have ht : Tendsto (fun j : ℕ => (m : ℝ)⁻¹ ^ j * B) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (inv_lt_one_of_one_lt₀ hm')).mul_const B
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => dist_nonneg) ?_
  intro j
  have heq : H v = (m : ℝ)⁻¹ ^ j • H (d^[j] v) := by
    rw [hi, inv_pow, inv_smul_smul₀ (pow_ne_zero _ hm0)]
  change dist (rescaledIterate m d j v) (H v) ≤ _
  rw [dist_comm, dist_eq_norm, heq, rescaledIterate, ← smul_sub, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (hb _) (by positivity)

end Banach

section Torus
variable {ι : Type} [Fintype ι] {m : ℕ} {d : V ι → V ι} {D : Tor ι → Tor ι}

/-- The linear part of the deck action cancels the normalizing factor. -/
theorem rescaledIterate_shift (hm : 2 ≤ m) (hs : ∀ v a, d (v + inc a) = d v + inc (m • a))
    (j : ℕ) (v : V ι) (a : Z ι) :
    rescaledIterate m d j (v + inc a) = rescaledIterate m d j v + inc a := by
  have hm0 := (zero_lt_one.trans (cast_gt_one hm)).ne'
  have hi : d^[j] (v + inc a) = d^[j] v + inc ((m ^ j : ℕ) • a) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [iterate_succ_apply', iterate_succ_apply', ih, hs, pow_succ', mul_smul]
  unfold rescaledIterate
  rw [hi, smul_add, inc_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_pow, inv_pow,
    inv_smul_smul₀ (pow_ne_zero _ hm0)]

/-- Existence of the uniform displacement bound from the deck action. -/
theorem diagonal_displacement_bound (hd : Continuous d)
    (hs : ∀ v a, d (v + inc a) = d v + inc (m • a)) :
    ∃ M : ℝ, ∀ v, ‖d v - m • v‖ ≤ M := by
  refine bound_periodic (hd.sub (continuous_id.const_smul m)) ?_
  intro v a
  rw [hs, inc_nsmul, smul_add, add_sub_add_right_eq_sub]

theorem scalingLimit_shift (hm : 2 ≤ m) (hd : Continuous d)
    (hs : ∀ v a, d (v + inc a) = d v + inc (m • a)) (v : V ι) (a : Z ι) :
    scalingLimit m d (v + inc a) = scalingLimit m d v + inc a := by
  obtain ⟨M, hM⟩ := diagonal_displacement_bound hd hs
  have ht := tendsto_rescaledIterate hm hM (v + inc a)
  simp only [rescaledIterate_shift hm hs] at ht
  exact tendsto_nhds_unique ht ((tendsto_rescaledIterate hm hM v).add tendsto_const_nhds)

omit [Fintype ι] in
private lemma project_nsmul (k : ℕ) (v : V ι) : proj (k • v) = k • proj v :=
  (AddMonoidHom.mk' proj proj_add).map_nsmul k v

/-- On any finite-dimensional torus the limit descends to a continuous
surjective semiconjugacy homotopic to the identity. -/
theorem torus_scalingLimit (hm : 2 ≤ m) (hd : Continuous d)
    (hs : ∀ v a, d (v + inc a) = d v + inc (m • a))
    (hp : ∀ v, proj (d v) = D (proj v)) :
    ∃ (κ : Tor ι → Tor ι) (hκ : Continuous κ), Surjective κ ∧
      (∀ v, proj (scalingLimit m d v) = κ (proj v)) ∧
      (∀ x, κ (D x) = m • κ x) ∧
      ContinuousMap.Homotopic ⟨κ, hκ⟩ (ContinuousMap.id _) := by
  obtain ⟨M, hM⟩ := diagonal_displacement_bound hd hs
  have hc := continuous_scalingLimit hm hd hM
  have hshift := scalingLimit_shift hm hd hs
  obtain ⟨κ, hκ, he⟩ := descend_H hc hshift
  refine ⟨κ, hκ, ?_, he, ?_, homotopic_of_shift hc hshift hκ he⟩
  · have ho := surjective_of_shift (ballFixedPoint ι) (n := 1) zero_lt_one hc
      (fun v a => by rw [one_smul, hshift])
    intro x
    obtain ⟨v, rfl⟩ := proj_surjective x
    obtain ⟨w, rfl⟩ := ho v
    exact ⟨proj w, (he w).symm⟩
  · intro x
    obtain ⟨v, rfl⟩ := proj_surjective x
    rw [← hp, ← he, scalingLimit_semiconj hm hM, project_nsmul, he]

omit [Fintype ι] in
/-- Lift a self-map homotopic to the identity, retaining the full deck action. -/
theorem identity_lift_of_homotopic {h : Tor ι → Tor ι} (hh : Continuous h)
    (hn : ContinuousMap.Homotopic ⟨h, hh⟩ (ContinuousMap.id _)) :
    ∃ H : V ι → V ι, Continuous H ∧ (∀ v a, H (v + inc a) = H v + inc a) ∧
      ∀ v, proj (H v) = h (proj v) := by
  obtain ⟨P⟩ := hn.symm
  have aux (i : ι) : ∃ u : Tor ι → ℝ, Continuous u ∧
      ∀ x, (↑(u x) : AddCircle (1 : ℝ)) = (h x - x) i := by
    let f : C(unitInterval × Tor ι, AddCircle (1 : ℝ)) :=
      ⟨fun t => (P t - t.2) i, (continuous_apply i).comp (P.continuous.sub continuous_snd)⟩
    let z : C(Tor ι, ℝ) := ⟨fun _ => 0, continuous_const⟩
    have h0 (x : Tor ι) : f (0,x) = ↑(z x) := by
      change (P (0,x) - x) i = (↑(0 : ℝ) : AddCircle (1 : ℝ))
      rw [P.apply_zero]
      change (x - x) i = _
      rw [sub_self, AddCircle.coe_zero]
      rfl
    let l := unitCircle_covering.liftHomotopy f z h0
    refine ⟨fun x => l (1,x), l.continuous.comp (continuous_const.prodMk continuous_id),
      fun x => ?_⟩
    have h1 : (↑(l (1,x)) : AddCircle (1 : ℝ)) = (P (1,x) - x) i :=
      congrFun (unitCircle_covering.liftHomotopy_lifts f z h0) (1,x)
    rw [P.apply_one] at h1
    exact h1
  choose u hu he using aux
  let b : Tor ι → V ι := fun x i => u i x
  have hb : Continuous b := continuous_pi hu
  have heq (x : Tor ι) : proj (b x) = h x - x := funext fun i => he i x
  refine ⟨fun v => v + b (proj v), continuous_id.add (hb.comp proj_continuous), ?_, ?_⟩
  · intro v a
    dsimp only
    rw [proj_add, proj_inc, add_zero, add_right_comm]
  · intro v
    rw [proj_add, heq, add_sub_cancel]

/-- The limit agrees with any normalized semiconjugacy up to a fixed
translation killed by m - 1. The competing map need not be injective. -/
theorem torus_scalingLimit_translation (hm : 2 ≤ m) (hd : Continuous d)
    (hs : ∀ v a, d (v + inc a) = d v + inc (m • a))
    (hp : ∀ v, proj (d v) = D (proj v))
    {h : Tor ι → Tor ι} (hh : Continuous h)
    (hn : ContinuousMap.Homotopic ⟨h, hh⟩ (ContinuousMap.id _))
    (he : ∀ x, h (D x) = m • h x) :
    ∃ t : Tor ι, (m - 1) • t = 0 ∧ ∀ v, proj (scalingLimit m d v) = h (proj v) + t := by
  obtain ⟨H, hH, hshift, hproj⟩ := identity_lift_of_homotopic hh hn
  obtain ⟨M, hM⟩ := diagonal_displacement_bound hd hs
  let c := H (d 0) - m • H 0
  have hc (v : V ι) : H (d v) - m • H v = c := by
    refine diff_const (hH.comp hd) (hH.const_smul m) ?_ v 0
    intro w
    change proj (H (d w)) = proj (m • H w)
    rw [project_nsmul, hproj, hproj, hp, he]
  let t := ((m : ℝ) - 1)⁻¹ • c
  have ht : m • t - t = c := by
    have h := smul_inv_smul₀ (sub_pos.mpr (cast_gt_one hm)).ne' c
    rw [sub_smul, one_smul, Nat.cast_smul_eq_nsmul] at h
    exact h
  let G : V ι → V ι := fun v => H v + t
  have hg (v : V ι) : G (d v) = m • G v := by
    simp only [G, smul_add, sub_eq_iff_eq_add'.mp (hc v)]
    rw [add_assoc, ← ht, sub_add_cancel]
  have hper (v : V ι) (a : Z ι) : G (v + inc a) - (v + inc a) = G v - v := by
    unfold G
    rw [hshift, add_right_comm, add_sub_add_right_eq_sub]
  obtain ⟨B, hb⟩ := bound_periodic ((hH.add continuous_const).sub continuous_id) hper
  have heq := scalingLimit_unique hm hM (H := G) hb hg
  refine ⟨proj t, ?_, fun v => by simp only [heq, G, proj_add, hproj]⟩
  have hct : proj c = 0 := by
    unfold c
    rw [proj_sub, project_nsmul, hproj, hproj, hp, he, sub_self]
  rw [← ht, proj_sub, project_nsmul] at hct
  apply (add_eq_right (b := proj t)).mp
  rw [← succ_nsmul, Nat.sub_add_cancel (by omega : 1 ≤ m)]
  exact sub_eq_zero.mp hct

/-- A normalized conjugacy makes the descended limit a homeomorphism. -/
theorem torus_scalingLimit_homeomorph (hm : 2 ≤ m) (hd : Continuous d)
    (hs : ∀ v a, d (v + inc a) = d v + inc (m • a))
    (hp : ∀ v, proj (d v) = D (proj v))
    (h : Tor ι ≃ₜ Tor ι)
    (hn : ContinuousMap.Homotopic ⟨h, h.continuous⟩ (ContinuousMap.id _))
    (he : ∀ x, h (D x) = m • h x) :
    ∃ κ : Tor ι ≃ₜ Tor ι, (∀ v, proj (scalingLimit m d v) = κ (proj v)) ∧
      ∀ x, κ (D x) = m • κ x := by
  obtain ⟨t, _, ht⟩ := torus_scalingLimit_translation hm hd hs hp h.continuous hn he
  let κ := h.trans (Homeomorph.addRight t)
  have hk (v : V ι) : proj (scalingLimit m d v) = κ (proj v) := ht v
  obtain ⟨M, hM⟩ := diagonal_displacement_bound hd hs
  refine ⟨κ, hk, fun x => ?_⟩
  obtain ⟨v, rfl⟩ := proj_surjective x
  rw [← hp, ← hk, scalingLimit_semiconj hm hM, project_nsmul, hk]

/-- The deck action mI gives determinant m^n. -/
theorem degree_of_scaling_shift [DecidableEq ι] (hd : Continuous d)
    (hs : ∀ v a, d (v + inc a) = d v + inc (m • a))
    (hp : ∀ v, proj (d v) = D (proj v)) (hD : Continuous D) :
    degree D hD = (m : ℤ) ^ Fintype.card ι := by
  have he : Profile (fun x _ => D x) ((m : ℤ) • (1 : Matrix ι ι ℤ)) 0 := by
    refine ⟨fun t => d t.1, hd.comp continuous_fst, fun x _ => hp x, ?_⟩
    intro x y a b
    simp only [hs, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.zero_mulVec, add_zero,
      Nat.cast_smul_eq_nsmul]
  rw [degree_eq_det hD he, Matrix.det_smul, Matrix.det_one, mul_one]

variable [Nonempty ι]

/-- When a compatible power law exists, the projected limit is a
homeomorphism, with no conjugacy assumed in the hypotheses. -/
theorem scalingLimit_of_law (hm : 2 ≤ m) (hd : Continuous d)
    (hs : ∀ v a, d (v + inc a) = d v + inc (m • a))
    {F : Tor ι → Tor ι → Tor ι} (hF : Continuous (uncurry F))
    (hlaw : ∀ x, F (diagonal m F x) = (F x)^[m])
    (hp : ∀ v, proj (d v) = diagonal m F (proj v)) :
    ∃ κ : Tor ι ≃ₜ Tor ι, (∀ v, proj (scalingLimit m d v) = κ (proj v)) ∧
      ∀ x, κ (diagonal m F x) = m • κ x := by
  classical
  have hdeg := degree_of_scaling_shift hd hs hp (diagonal_continuous hF m)
  obtain ⟨h, hh, hn⟩ := (torus_max_degree_iff hF hm hlaw).mp hdeg
  exact torus_scalingLimit_homeomorph hm hd hs hp h hn (diagonal_add_coords hm h hh)

/-- The injectivity diagnostic for a prescribed lift with deck action mI.
The sole requirement on κ is that it is the projected limit. -/
theorem scalingLimit_diagnostic (hm : 2 ≤ m) (hd : Continuous d)
    (hs : ∀ v a, d (v + inc a) = d v + inc (m • a))
    (hp : ∀ v, proj (d v) = D (proj v))
    {κ : Tor ι → Tor ι} (hk : ∀ v, proj (scalingLimit m d v) = κ (proj v)) :
    Injective κ ↔ ∃ F : Tor ι → Tor ι → Tor ι, Continuous (uncurry F) ∧
      (∀ x, F (diagonal m F x) = (F x)^[m]) ∧ diagonal m F = D := by
  classical
  constructor
  · intro hi
    obtain ⟨g, hg, ho, he, hsem, _⟩ := torus_scalingLimit hm hd hs hp
    have heq : κ = g := by
      funext x
      obtain ⟨v, rfl⟩ := proj_surjective x
      exact (hk v).symm.trans (he v)
    subst κ
    let h : Tor ι ≃ₜ Tor ι :=
      Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g ⟨hi, ho⟩) hg
    have hD : Continuous D := by
      have hq := proj_open.isQuotientMap (proj_continuous (ι := ι)) proj_surjective
      apply hq.continuous_iff.mpr
      rw [show D ∘ proj = proj ∘ d from (funext hp).symm]
      exact proj_continuous.comp hd
    exact (torus_realization hm hD (degree_of_scaling_shift hd hs hp hD)).mpr ⟨h, hsem⟩
  · rintro ⟨F, hF, hlaw, rfl⟩
    obtain ⟨g, he, _⟩ := scalingLimit_of_law hm hd hs hF hlaw hp
    have heq : κ = ⇑g := by
      funext x
      obtain ⟨v, rfl⟩ := proj_surjective x
      exact (hk v).symm.trans (he v)
    rw [heq]
    exact g.injective

/-- The same test directly on the limit upstairs, without choosing a
representative for the descended map. -/
theorem scalingLimit_injective_iff (hm : 2 ≤ m) (hd : Continuous d)
    (hs : ∀ v a, d (v + inc a) = d v + inc (m • a))
    (hp : ∀ v, proj (d v) = D (proj v)) :
    Injective (scalingLimit m d) ↔ ∃ F : Tor ι → Tor ι → Tor ι, Continuous (uncurry F) ∧
      (∀ x, F (diagonal m F x) = (F x)^[m]) ∧ diagonal m F = D := by
  obtain ⟨κ, _, _, hk, _, _⟩ := torus_scalingLimit hm hd hs hp
  rw [← scalingLimit_diagnostic hm hd hs hp hk]
  constructor
  · intro hi x y h
    obtain ⟨u, rfl⟩ := proj_surjective x
    obtain ⟨v, rfl⟩ := proj_surjective y
    rw [← hk, ← hk] at h
    obtain ⟨a, ha⟩ := proj_shift h
    rw [← scalingLimit_shift hm hd hs] at ha
    rw [hi ha, proj_add, proj_inc, add_zero]
  · intro hi u v h
    have he : proj u = proj v := hi (by rw [← hk, ← hk, h])
    obtain ⟨a, ha⟩ := proj_shift he
    rw [ha, scalingLimit_shift hm hd hs] at h
    rw [ha, add_eq_left.mp h, add_zero]

/-- For squaring, the actual projected limit recovers every product. -/
theorem scalingLimit_square_formula (hd : Continuous d)
    (hs : ∀ v a, d (v + inc a) = d v + inc (2 • a))
    {F : Tor ι → Tor ι → Tor ι} (hF : Continuous (uncurry F))
    (hlaw : ∀ x y, F (F x x) y = F x (F x y))
    (hp : ∀ v, proj (d v) = F (proj v) (proj v)) :
    ∃ κ : Tor ι ≃ₜ Tor ι, (∀ v, proj (scalingLimit 2 d v) = κ (proj v)) ∧
      ∀ x y, F x y = κ.symm (κ x + κ y) := by
  obtain ⟨κ, hk, he⟩ := scalingLimit_of_law (m := 2) le_rfl hd hs hF
    (fun x => funext (hlaw x)) hp
  exact ⟨κ, hk, torus_square_formula κ F hF hlaw he⟩

end Torus
end TorusProof.Winding
