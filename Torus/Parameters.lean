import Torus.Section
import Mathlib.Topology.Instances.RealVectorSpace
import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.Algebra.Category.Grp.Injective

/-!
# Lifting the parameters of a torus quotient

Lifting individual one-parameter subgroups suffices. Apply the lifting
theorem to the coordinate lines, then add the continuous lifts.
-/
noncomputable section
open Function

namespace TorusProof.Winding

/-- One-parameter subgroup lifting for compact abelian quotients.
Both homomorphisms in the commuting triangle are continuous. -/
def LiftOneParameter : Prop :=
  ∀ (G H : Type) [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [CompactSpace G] [T2Space G] [AddCommGroup H] [TopologicalSpace H]
    [IsTopologicalAddGroup H] [CompactSpace H] [T2Space H]
    (ρ : G →+ H), Continuous ρ → Surjective ρ →
    ∀ θ : ℝ →+ H, Continuous θ →
    ∃ s : ℝ →+ G, Continuous s ∧ ∀ t, ρ (s t) = θ t

theorem liftParameters_of_oneParameter (h : LiftOneParameter) (ι : Type) [Fintype ι] :
    LiftParameters ι := by
  classical
  intro G _ _ _ _ _ ρ hc ho
  let θ : ι → ℝ →+ Tor ι := fun i => AddMonoidHom.mk'
    (fun t => proj (Pi.single i t)) (fun t u => by simp only [Pi.single_add, proj_add])
  have hθ (i : ι) : Continuous (θ i) :=
    proj_continuous.comp (continuous_pi fun j => by
      by_cases hj : j = i
      · subst j
        simp only [Pi.single_eq_same]
        exact continuous_id
      · simp only [Pi.single_eq_of_ne hj]
        exact continuous_const)
  choose s hs he using fun i => h G (Tor ι) ρ hc ho (θ i) (hθ i)
  refine ⟨fun v => ∑ i, s i (v i), continuous_finsetSum _ fun i _ => (hs i).comp
    (continuous_apply i), fun v => ?_⟩
  simp only [map_sum, he]
  funext j
  rw [Finset.sum_apply, Finset.sum_eq_single j]
  · change (↑((Pi.single j (v j) : V ι) j) : AddCircle (1 : ℝ)) = ↑(v j)
    rw [Pi.single_eq_same]
  · intro i _ hi
    change (↑((Pi.single i (v i) : V ι) j) : AddCircle (1 : ℝ)) = 0
    rw [Pi.single_eq_of_ne (Ne.symm hi), AddCircle.coe_zero]
  · intro h
    exact False.elim (h (Finset.mem_univ _))

local notation "T" => AddCircle (1 : ℝ)

/-- The character separation theorem for compact Hausdorff abelian groups. -/
def SeparateCharacters : Prop :=
  ∀ (G : Type) [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [CompactSpace G] [T2Space G] (x y : G), x ≠ y → ∃ χ : G →ₜ+ T, χ x ≠ χ y

namespace Characters
open Filter Topology

/-- Lift a one-parameter subgroup of the circle to a real scalar. -/
private theorem real_velocity (f : ℝ →ₜ+ T) :
    ∃ u : ℝ, ∀ t : ℝ, (↑(t*u) : T) = f t := by
  let g : C(ℝ, T) := ⟨f, f.continuous⟩
  have h0 : (↑(0 : ℝ) : T) = g 0 := (AddCircle.coe_zero _).trans (map_zero f).symm
  obtain ⟨l, ⟨hl, he⟩, _⟩ := unitCircle_covering.existsUnique_continuousMap_lifts g 0 0 h0
  have hp (t : ℝ) : (↑(l t) : T) = f t := congrFun he t
  have hadd (s t : ℝ) : l (s+t) = l s + l t := by
    have h : (fun x => l (s+x)) = fun x => l s + l x := by
      refine unitCircle_covering.eq_of_comp_eq
        (l.continuous.comp (continuous_const.add continuous_id))
        (continuous_const.add l.continuous) ?_ 0 ?_
      · funext x
        change (↑(l (s+x)) : T) = ↑(l s + l x)
        rw [AddCircle.coe_add, hp, hp, hp, map_add]
      · simp only [hl, add_zero]
    exact congrFun h t
  let L := (AddMonoidHom.mk' l hadd).toRealLinearMap l.continuous
  refine ⟨l 1, fun t => ?_⟩
  have hh : l t = t * l 1 := by
    have h : L (t • (1 : ℝ)) = t • L 1 := map_smul L t 1
    rw [smul_eq_mul, mul_one, smul_eq_mul] at h
    exact h
  rw [← hh, hp]

private theorem velocity_unique {s u : ℝ}
    (h : ∀ t : ℝ, (↑(t*s) : T) = ↑(t*u)) : s = u := by
  have hh : (fun t : ℝ => t*s) = fun t => t*u := by
    refine unitCircle_covering.eq_of_comp_eq (continuous_id.mul continuous_const)
      (continuous_id.mul continuous_const) (funext h) 0 ?_
    simp
  simpa using congrFun hh 1

private def velocity : (ℝ →ₜ+ T) →+ ℝ := AddMonoidHom.mk'
    (fun f => (real_velocity f).choose) (by
      intro f g
      apply velocity_unique
      intro t
      rw [(real_velocity (f+g)).choose_spec, mul_add, AddCircle.coe_add,
        (real_velocity f).choose_spec, (real_velocity g).choose_spec]
      rfl)

private theorem velocity_spec (f : ℝ →ₜ+ T) (t : ℝ) : (↑(t * velocity f) : T) = f t :=
  (real_velocity f).choose_spec t

/-- A continuous character of a single circle is an integer multiple. -/
private theorem integer_weight (f : T →ₜ+ T) : ∃ n : ℤ, ∀ z, f z = n • z := by
  let π : ℝ →ₜ+ T := ⟨AddMonoidHom.mk' ((↑) : ℝ → T) (AddCircle.coe_add _),
    AddCircle.continuous_mk' _⟩
  obtain ⟨u, hu⟩ := real_velocity (f.comp π)
  have hz : (↑u : T) = 0 := by
    have h : (↑(1*u) : T) = f (↑(1 : ℝ)) := hu 1
    rw [one_mul] at h
    exact h.trans ((congrArg f (AddCircle.coe_period (1 : ℝ))).trans (map_zero f))
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff _).mp hz
  rw [zsmul_eq_mul, mul_one] at hn
  refine ⟨n, fun z => ?_⟩
  obtain ⟨t, _, rfl⟩ := AddCircle.eq_coe_Ico z
  change (f.comp π) t = n • (t : T)
  rw [← hu, ← AddCircle.coe_zsmul, zsmul_eq_mul, hn, mul_comm]

private theorem circle_has_nonzero : ∃ z : T, z ≠ 0 := by
  refine ⟨↑(1/2 : ℝ), fun h => ?_⟩
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp h
  rw [zsmul_eq_mul, mul_one] at hn
  have h' : 2 * n = (1 : ℤ) := by exact_mod_cast (show 2 * (n : ℝ) = 1 by linarith)
  omega

/-- Each character of an arbitrary product of circles uses finitely many
coordinates. The single-coordinate inputs tend to zero along the cofinite filter. -/
private theorem finite_weights {I : Type} (f : (I → T) →ₜ+ T) :
    ∃ (s : Finset I) (n : I → ℤ), ∀ x : I → T, f x = ∑ i ∈ s, n i • x i := by
  classical
  have hcon (i : I) : Continuous (Pi.single (M := fun _ => T) i : T → I → T) := by
    apply continuous_pi
    intro j
    by_cases hj : j = i
    · subst j
      simp only [Pi.single_eq_same]
      exact continuous_id
    · simp only [Pi.single_eq_of_ne hj]
      exact continuous_const
  let axis (i : I) : T →ₜ+ (I → T) :=
    ⟨AddMonoidHom.mk' (Pi.single (M := fun _ => T) i : T → I → T) (fun _ _ => Pi.single_add _ _ _), hcon i⟩
  choose n hn using fun i => integer_weight (f.comp (axis i))
  have hf : Continuous f := f.continuous
  have hsingle (i : I) (z : T) : f (Pi.single i z) = n i • z := hn i z
  obtain ⟨w, hw⟩ := circle_has_nonzero
  let v : I → I → T := fun i => Pi.single i (DivisibleBy.div w (n i))
  have hlim : Tendsto v cofinite (𝓝 0) := by
    refine tendsto_pi_nhds.mpr fun j => EventuallyEq.tendsto ?_
    filter_upwards [eventually_cofinite_ne j] with i hi
    exact Pi.single_eq_of_ne (Ne.symm hi) _
  have hzero : ∀ᶠ i in cofinite, n i = 0 := by
    have h := (hf.tendsto _).comp hlim
    rw [map_zero] at h
    filter_upwards [h.eventually_ne hw.symm] with i hi
    by_contra he
    apply hi
    exact (hsingle _ _).trans (DivisibleBy.div_cancel _ he)
  have hfin : {i | ¬ n i = 0}.Finite := eventually_cofinite.mp hzero
  let s := hfin.toFinset
  refine ⟨s, n, fun x => ?_⟩
  let y : Finset I → I → T := fun r => ∑ i ∈ r, Pi.single i (x i)
  have hy : Tendsto y atTop (𝓝 x) := by
    refine tendsto_pi_nhds.mpr fun j => EventuallyEq.tendsto ?_
    filter_upwards [eventually_ge_atTop ({j} : Finset I)] with r hr
    have hj : j ∈ r := hr (Finset.mem_singleton_self _)
    unfold y
    rw [Finset.sum_apply, Finset.sum_eq_single_of_mem j hj, Pi.single_eq_same]
    intro i _ hi
    exact Pi.single_eq_of_ne (Ne.symm hi) _
  apply tendsto_nhds_unique ((hf.tendsto _).comp hy)
  apply EventuallyEq.tendsto
  filter_upwards [eventually_ge_atTop s] with r hr
  simp only [comp_apply, y, map_sum, hsingle]
  symm
  apply Finset.sum_subset hr
  intro i _ hi
  have hz : n i = 0 := by
    by_contra h
    exact hi (hfin.mem_toFinset.mpr h)
  rw [hz, zero_smul]

variable {G : Type} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [CompactSpace G] [T2Space G]

private def ev (g : G) : (G →ₜ+ T) →+ T :=
  AddMonoidHom.mk' (fun χ => χ g) (fun _ _ => rfl)

private def embedding (G : Type) [AddCommGroup G] [TopologicalSpace G] :
    G →+ ((G →ₜ+ T) → T) :=
  AddMonoidHom.mk' (fun g χ => χ g) (fun g h => funext fun χ => map_add χ g h)

omit [IsTopologicalAddGroup G] [CompactSpace G] [T2Space G] in
private theorem embedding_cont : Continuous (embedding G) :=
  continuous_pi fun χ => χ.continuous

private theorem embedding_inj (hs : SeparateCharacters) : Injective (embedding G) := by
  intro x y h
  by_contra he
  obtain ⟨χ, hχ⟩ := hs G x y he
  exact hχ (congrFun h χ)

omit [IsTopologicalAddGroup G] [T2Space G] in
/-- Compact biduality from character separation, using separation again
on the quotient of the product by the closed evaluation image. -/
private theorem eval_exists (hs : SeparateCharacters) (ξ : (G →ₜ+ T) →+ T) :
    ∃ x : G, ∀ χ : G →ₜ+ T, χ x = ξ χ := by
  let D := (G →ₜ+ T)
  let A := (embedding G).range
  have hc : IsClosed (A : Set (D → T)) := (isCompact_range embedding_cont).isClosed
  let q := QuotientAddGroup.mk' A
  have he : q ξ = 0 := by
    by_contra h
    obtain ⟨ψ, hψ⟩ := hs ((D → T) ⧸ A) (q ξ) 0 h
    let f : (D → T) →ₜ+ T := ψ.comp ⟨q, QuotientAddGroup.continuous_mk⟩
    obtain ⟨s, n, hn⟩ := finite_weights f
    have hf (g : G) : f (embedding G g) = 0 := by
      have hz : q (embedding G g) = 0 := (QuotientAddGroup.eq_zero_iff _).mpr
        (AddMonoidHom.mem_range.mpr ⟨g, rfl⟩)
      exact (congrArg ψ hz).trans (map_zero ψ)
    have hz : (∑ χ ∈ s, n χ • χ : D) = 0 := by
      apply ContinuousAddMonoidHom.ext
      intro g
      change ev g (∑ χ ∈ s, n χ • χ) = 0
      simp only [map_sum, map_zsmul]
      exact (hn (embedding G g)).symm.trans (hf g)
    apply hψ
    change f ξ = ψ 0
    rw [hn, map_zero]
    have hzero := congrArg ξ hz
    simpa only [map_sum, map_zsmul, map_zero] using hzero
  obtain ⟨g, hg⟩ := AddMonoidHom.mem_range.mp ((QuotientAddGroup.eq_zero_iff _).mp he)
  exact ⟨g, fun χ => congrFun hg χ⟩

/-- A real functional on the character group determines a continuous
one-parameter subgroup of the original compact group. -/
private theorem integrate_velocity (hs : SeparateCharacters) (u : (G →ₜ+ T) →+ ℝ) :
    ∃ a : ℝ →+ G, Continuous a ∧ ∀ (t : ℝ) (χ : G →ₜ+ T), χ (a t) = ↑(t * u χ) := by
  let ξ (t : ℝ) : (G →ₜ+ T) →+ T := AddMonoidHom.mk'
    (fun χ => (↑(t * u χ) : T)) fun χ ψ => by simp only [map_add, mul_add, AddCircle.coe_add]
  choose b hb using fun t => eval_exists hs (ξ t)
  have he (t : ℝ) (χ : G →ₜ+ T) : χ (b t) = ↑(t * u χ) := hb t χ
  have hadd (s t : ℝ) : b (s+t) = b s + b t := by
    apply embedding_inj hs
    funext χ
    change χ (b (s+t)) = χ (b s + b t)
    rw [map_add, he, he, he, add_mul, AddCircle.coe_add]
  have hc : Continuous b := by
    apply (embedding_cont.isClosedEmbedding (embedding_inj (G := G) hs)).toIsEmbedding.continuous_iff.mpr
    apply continuous_pi
    intro χ
    change Continuous (fun t => χ (b t))
    simp only [he]
    exact (AddCircle.continuous_mk' _).comp (continuous_id.mul continuous_const)
  exact ⟨AddMonoidHom.mk' b hadd, hc, he⟩

theorem oneParameter_of_separation (hs : SeparateCharacters) : LiftOneParameter := by
  intro G H _ _ _ _ _ _ _ _ _ _ ρ hc ho θ hθ
  let ρ' : G →ₜ+ H := ⟨ρ, hc⟩
  let θ' : ℝ →ₜ+ H := ⟨θ, hθ⟩
  let i : (H →ₜ+ T) →+ (G →ₜ+ T) := AddMonoidHom.mk'
    (fun χ => χ.comp ρ') (fun _ _ => rfl)
  have hi : Injective i := by
    intro χ ψ heq
    apply ContinuousAddMonoidHom.ext
    intro x
    obtain ⟨g, rfl⟩ := ho x
    exact congrArg (fun φ : G →ₜ+ T => φ g) heq
  let j : (H →ₜ+ T) →+ (ℝ →ₜ+ T) := AddMonoidHom.mk'
    (fun χ => χ.comp θ') (fun _ _ => rfl)
  obtain ⟨u, hu⟩ := (Module.Baer.of_divisible ℝ).extension_property_addMonoidHom
    i hi (velocity.comp j)
  obtain ⟨a, ha, he⟩ := integrate_velocity hs u
  refine ⟨a, ha, fun t => ?_⟩
  apply embedding_inj hs
  funext χ
  change (i χ) (a t) = (j χ) t
  have he' : u (i χ) = velocity (j χ) := congrArg (fun f => f χ) hu
  rw [he, he', velocity_spec]

end Characters

theorem liftParameters_of_separation (hs : SeparateCharacters) (ι : Type) [Fintype ι] :
    LiftParameters ι :=
  liftParameters_of_oneParameter (Characters.oneParameter_of_separation hs) ι

end TorusProof.Winding
