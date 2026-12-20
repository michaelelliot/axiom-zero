import Torus.Periodic

/-!
# A section over the universal cover forces a torus homeomorphism

Write the lift as H(v) = v + b(proj v). If h(S v) = c + proj v, the
explicit lift T(v) = c' + v - b(S v) satisfies H(T v) = c' + v.
A ball fixed point argument makes T onto, so H is injective.

The hypothesis LiftParameters below concerns only compact abelian groups.
It is separate from the argument with an already given S.
-/
noncomputable section
open Function

namespace TorusProof.Winding

/-- Continuous lifting of the vector parameters of a torus quotient. -/
def LiftParameters (ι : Type) : Prop :=
  ∀ (G : Type) [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [CompactSpace G] [T2Space G] (ρ : G →+ Tor ι),
    Continuous ρ → Surjective ρ → ∃ s : V ι → G, Continuous s ∧ ∀ v, ρ (s v) = proj v

variable {ι : Type} {H : V ι → V ι} {h : Tor ι → Tor ι}
  {S : V ι → Tor ι} {c : Tor ι}

/-- The periodic displacement is a continuous function on the base. -/
theorem displacement_H (hH : Continuous H) (hs : ∀ v a, H (v + inc a) = H v + inc a) :
    ∃ b : Tor ι → V ι, Continuous b ∧ ∀ v, H v = v + b (proj v) := by
  let U : V ι × V ι → V ι := fun t => H t.1 - t.1
  have hc : Continuous U := (hH.comp continuous_fst).sub continuous_fst
  have hh (x y : V ι) (a b : Z ι) : U (x + inc a, y + inc b) = U (x,y) := by
    simp only [U, hs, add_sub_add_right_eq_sub]
  obtain ⟨u, hu, he⟩ := descend_periodic hc hh
  refine ⟨fun x => u (x, proj 0), hu.comp (continuous_id.prodMk continuous_const), fun v => ?_⟩
  dsimp only
  rw [he]
  exact (add_sub_cancel _ _).symm

theorem descend_H (hH : Continuous H) (hs : ∀ v a, H (v + inc a) = H v + inc a) :
    ∃ h : Tor ι → Tor ι, Continuous h ∧ ∀ v, proj (H v) = h (proj v) := by
  obtain ⟨b, hb, he⟩ := displacement_H hH hs
  exact ⟨fun x => x + proj (b x), continuous_id.add (proj_continuous.comp hb),
    fun v => by rw [he, proj_add]⟩

theorem homotopic_of_shift (hH : Continuous H) (hs : ∀ v a, H (v + inc a) = H v + inc a)
    (hh : Continuous h) (hp : ∀ v, proj (H v) = h (proj v)) :
    ContinuousMap.Homotopic ⟨h, hh⟩ (ContinuousMap.id _) := by
  obtain ⟨b, hb, he⟩ := displacement_H hH hs
  apply ContinuousMap.Homotopic.symm
  refine ⟨⟨⟨fun t => t.2 + proj ((t.1.val : ℝ) • b t.2), ?_⟩, ?_, ?_⟩⟩
  · exact continuous_snd.add (proj_continuous.comp
      ((continuous_subtype_val.comp continuous_fst).smul (hb.comp continuous_snd)))
  · intro x
    change x + proj ((0 : ℝ) • b x) = x
    simp
  · intro x
    obtain ⟨v, rfl⟩ := proj_surjective x
    change proj v + proj ((1 : ℝ) • b (proj v)) = h (proj v)
    rw [one_smul, ← hp, he, proj_add]

theorem homotopic_translate_of_shift (hH : Continuous H)
    (hs : ∀ v a, H (v + inc a) = H v + inc a)
    (hh : Continuous h) (hp : ∀ v, proj (H v) = h (proj v)) (d : Tor ι) :
    ContinuousMap.Homotopic ⟨fun x => h x + d, hh.add continuous_const⟩
      (ContinuousMap.id _) := by
  obtain ⟨t, rfl⟩ := proj_surjective d
  apply homotopic_of_shift (H := fun v => H v + t) (hH.add continuous_const)
  · intro v a
    rw [hs, add_right_comm]
  · intro v
    rw [proj_add, hp]

variable [Fintype ι]

/-- Onto for a lift T whose composition with H is translation. -/
theorem onto_section_lift (hB : BallFixedPoint ι)
    {b : Tor ι → V ι} (hb : Continuous b) (hS : Continuous S) (w : V ι) :
    Surjective (fun v => w + v - b (S v)) := by
  intro y
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hb.continuousOn
  let f : V ι → V ι := fun v => (y - w) + b (S v)
  let R : ℝ := max 1 (‖y - w‖ + C)
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hf : Continuous f := continuous_const.add (hb.comp hS)
  have hball (x : V ι) (_ : ‖x‖ ≤ R) : ‖f x‖ ≤ R := by
    exact le_trans (le_trans (norm_add_le _ _)
      (add_le_add_right (hC (S x) (Set.mem_univ _)) _)) (le_max_right _ _)
  obtain ⟨x, hx⟩ := hB R hR f hf hball
  change y - w + b (S x) = x at hx
  refine ⟨x, ?_⟩
  change w + x - b (S x) = y
  rw [add_sub_assoc, sub_eq_iff_eq_add.mpr hx.symm, add_sub_cancel]

/-- The section over Euclidean space is enough. It need not be periodic. -/
theorem homeo_of_section (hB : BallFixedPoint ι)
    (hH : Continuous H) (hs : ∀ v a, H (v + inc a) = H v + inc a)
    (hh : Continuous h) (hp : ∀ v, proj (H v) = h (proj v))
    (hS : Continuous S) (he : ∀ v, h (S v) = c + proj v) :
    ∃ g : Tor ι ≃ₜ Tor ι, ⇑g = h := by
  obtain ⟨w, rfl⟩ := proj_surjective c
  obtain ⟨b, hb, hdisp⟩ := displacement_H hH hs
  have hbase (x : Tor ι) : h x = x + proj (b x) := by
    obtain ⟨v, rfl⟩ := proj_surjective x
    rw [← hp, hdisp, proj_add]
  let T : V ι → V ι := fun v => w + v - b (S v)
  have ho : Surjective T := onto_section_lift hB hb hS w
  have hproj (v : V ι) : proj (T v) = S v := by
    unfold T
    rw [proj_sub, proj_add, ← he v, hbase, add_sub_cancel_right]
  have hcomp (v : V ι) : H (T v) = w + v := by
    rw [hdisp, hproj]
    exact sub_add_cancel _ _
  have hi : Injective H := by
    intro x y hxy
    obtain ⟨x, rfl⟩ := ho x
    obtain ⟨y, rfl⟩ := ho y
    rw [hcomp, hcomp] at hxy
    exact congrArg T (add_left_cancel hxy)
  have hinj : Injective h := by
    intro x y hxy
    obtain ⟨x, rfl⟩ := proj_surjective x
    obtain ⟨y, rfl⟩ := proj_surjective y
    rw [← hp, ← hp] at hxy
    obtain ⟨a, ha⟩ := proj_shift hxy
    rw [← hs] at ha
    rw [hi ha, proj_add, proj_inc, add_zero]
  have hsurj : Surjective h := by
    intro y
    obtain ⟨v, hv⟩ := proj_surjective (y - proj w)
    exact ⟨S v, by rw [he, hv, add_sub_cancel]⟩
  let e := Equiv.ofBijective h ⟨hinj, hsurj⟩
  have hc : Continuous e := hh
  exact ⟨hc.homeoOfEquivCompactToT2, rfl⟩

/-- An orbit map intertwining h with a compact abelian torus quotient
provides the section used above. -/
theorem homeo_of_parameters (hB : BallFixedPoint ι) (hP : LiftParameters ι)
    (hH : Continuous H) (hs : ∀ v a, H (v + inc a) = H v + inc a)
    (hh : Continuous h) (hp : ∀ v, proj (H v) = h (proj v))
    {G : Type} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [CompactSpace G] [T2Space G] (ρ : G →+ Tor ι) (hρ : Continuous ρ)
    (ho : Surjective ρ) {E : G → Tor ι} (hE : Continuous E) (he : ∀ g, h (E g) = c + ρ g) :
    ∃ g : Tor ι ≃ₜ Tor ι, ⇑g = h := by
  obtain ⟨s, hc, hl⟩ := hP G ρ hρ ho
  apply homeo_of_section hB hH hs hh hp (c := c) (hE.comp hc)
  intro v
  rw [Function.comp_apply, he, hl]

end TorusProof.Winding
