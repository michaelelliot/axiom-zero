import Torus.Periodic
import Torus.Harfe.apply_cubical_sperner

/-!
# Brouwer's theorem for the balls used in the periodic-row argument

Use the cubical theorem of harfe (see Harfe/LICENSE and Harfe/README.md).
On a finite family of real coordinates the norm is the supremum norm,
so an affine change of coordinates identifies our ball with the unit cube.
-/

noncomputable section
namespace TorusProof.Winding

theorem ballFixedPoint (ι : Type) [Fintype ι] : BallFixedPoint ι := by
  intro R hR f hf hball
  let e := Fintype.equivFin ι
  let C := @unit_cube (Fintype.card ι)
  let fromCube : C → V ι := fun z i => 2 * R * z.val (e i) - R
  have hfrom : Continuous fromCube := continuous_pi fun i =>
    (continuous_const.mul ((continuous_apply (e i)).comp continuous_subtype_val)).sub
      continuous_const
  have hr : 0 < 2 * R := by positivity
  have hnorm (z : C) : ‖fromCube z‖ ≤ R := by
    apply (pi_norm_le_iff_of_nonneg hR.le).mpr
    intro i
    rw [Real.norm_eq_abs, abs_le]
    have lo : 0 ≤ z.val (e i) := z.property.1 (e i)
    have hi : z.val (e i) ≤ 1 := z.property.2 (e i)
    unfold fromCube
    constructor <;> nlinarith
  let G := fun (z : C) (j : Fin (Fintype.card ι)) =>
    (f (fromCube z) (e.symm j) + R) / (2 * R)
  have hg : Continuous G := continuous_pi fun j =>
    (((continuous_apply (e.symm j)).comp (hf.comp hfrom)).add continuous_const).div_const _
  have hG (z : C) : G z ∈ C := by
    have h (j : Fin (Fintype.card ι)) := (pi_norm_le_iff_of_nonneg hR.le).mp
      (hball _ (hnorm z)) (e.symm j)
    constructor <;> intro j <;> specialize h j <;> rw [Real.norm_eq_abs, abs_le] at h
    · exact div_nonneg (by linarith) hr.le
    · exact (div_le_one hr).mpr (by linarith)
  let g : C(C, C) := ⟨fun z => ⟨G z, hG z⟩, hg.subtype_mk hG⟩
  obtain ⟨z,hz⟩ := fixed_point_unit_cube g
  refine ⟨fromCube z, ?_⟩
  funext i
  have he : G z (e i) = z.val (e i) := congrFun (congrArg Subtype.val hz) (e i)
  unfold G at he
  rw [e.symm_apply_apply, div_eq_iff hr.ne'] at he
  change f (fromCube z) i = 2 * R * z.val (e i) - R
  linarith

end TorusProof.Winding
