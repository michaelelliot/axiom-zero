import Torus.Limit

/-! A normalized torus conjugacy has a homeomorphic lift. -/
noncomputable section
open Function
namespace TorusProof.Winding
variable {ι : Type} {F : Tor ι → Tor ι → Tor ι}

theorem standard_lift (h : StandardProduct F) {L : Family ι} (hL : L.Projects F) :
    ∃ (g : Tor ι ≃ₜ Tor ι) (H : V ι ≃ₜ V ι) (k : V ι),
      (∀ x y, g (F x y) = g x + g y) ∧
      (∀ v a, H (v + inc a) = H v + inc a) ∧
      (∀ v, proj (H v) = g (proj v)) ∧
      (∀ u v, H (L.row u v) = H u + H v + k) := by
  obtain ⟨g, hg, hn⟩ := h
  obtain ⟨H, hc, hs, hp⟩ := identity_lift_of_homotopic g.continuous hn
  obtain ⟨b,hb,he⟩ := displacement_H hc hs
  have hbase (x : Tor ι) : g x = x + proj (b x) := by
    obtain ⟨v,rfl⟩ := proj_surjective x
    rw [← hp, he, proj_add]
  let J : V ι → V ι := fun v => v - b (g.symm (proj v))
  have hJ : Continuous J := continuous_id.sub (hb.comp (g.symm.continuous.comp proj_continuous))
  have hji : LeftInverse J H := by
    intro v
    unfold J
    rw [hp,g.symm_apply_apply,he,add_sub_cancel_right]
  have hij : RightInverse J H := by
    intro v
    have hproj : proj (J v) = g.symm (proj v) := by
      unfold J
      rw [proj_sub,sub_eq_iff_eq_add]
      exact (g.apply_symm_apply _).symm.trans (hbase (g.symm (proj v)))
    rw [he,hproj]
    exact sub_add_cancel _ _
  let A : V ι ≃ₜ V ι := ⟨⟨H,J,hji,hij⟩,hc,hJ⟩
  let k := H (L.row 0 0) - (H 0 + H 0)
  refine ⟨g,A,k,hg,hs,hp,fun u v => ?_⟩
  change H (L.row u v) = H u + H v + k
  apply sub_eq_iff_eq_add'.mp
  refine diff_const (hc.comp L.cont) ((hc.comp continuous_fst).add (hc.comp continuous_snd))
    ?_ (u,v) (0,0)
  rintro ⟨x,y⟩
  change proj (H (L.row x y)) = proj (H x + H y)
  rw [hp,hL,hg,proj_add,hp,hp]

end TorusProof.Winding
