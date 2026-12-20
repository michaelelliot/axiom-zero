import Torus.LiftHomeo
import Torus.RegularInverse
import Torus.Averaging

/-! Smoothness in the standard local coordinates on a flat torus. -/
open Function
namespace TorusProof.Winding

/-- At maximal degree, a C^r joint lift gives a C^r conjugacy and inverse
in universal-cover coordinates. -/
theorem smooth_rigidity {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {F : Tor ι → Tor ι → Tor ι} {m r : ℕ}
    (hF : Continuous (uncurry F)) (hm : 2 ≤ m)
    (hp : ∀ x, F ((F x)^[m-1] x) = (F x)^[m])
    (hd : degree (diagonal m F) (diagonal_continuous hF m) = (m : ℤ) ^ Fintype.card ι)
    (hr : 1 ≤ r) {L : Family ι} (hL : L.Projects F)
    (hc : ContDiff ℝ r (uncurry L.row)) :
    ∃ (g : Tor ι ≃ₜ Tor ι) (H : V ι ≃ₜ V ι),
      (∀ x y, g (F x y) = g x + g y) ∧
      (∀ v a, H (v + inc a) = H v + inc a) ∧
      (∀ v, proj (H v) = g (proj v)) ∧
      ContDiff ℝ r H ∧ ContDiff ℝ r H.symm := by
  obtain ⟨g,H,k,hg,hs,hπ,he⟩ := standard_lift ((torus_max_degree_iff hF hm hp).mp hd) hL
  have hh := contDiff_conjugacy hs he hc
  exact ⟨g,H,hg,hs,hπ,hh,Family.contDiff_symm hr hh hc he⟩
end TorusProof.Winding
