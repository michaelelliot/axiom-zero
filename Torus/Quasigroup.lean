import Torus.Periodic
import Torus.Homology
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Left alternativity with nonzero partial degrees. -/
open Function Matrix
namespace TorusProof.Winding
variable {ι : Type} [Fintype ι] [DecidableEq ι] {F : Tor ι → Tor ι → Tor ι}

private theorem idem_matrix {A : Matrix ι ι ℤ} (ha : A.det ≠ 0) (he : A * A = A) : A = 1 := by
  have h : A.det = 1 := by
    apply mul_left_cancel₀ ha
    rw [← det_mul, he, mul_one]
  have hu : IsUnit A.det := by simp [h]
  exact (A.isUnit_iff_isUnit_det.mpr hu).mul_left_cancel (he.trans (mul_one A).symm)

theorem partial_degree_profile (hF : Continuous (uncurry F))
    (hp : ∀ x y, F (F x x) y = F x (F x y))
    (a b : Tor ι)
    (hl : degree (fun x => F x a) (hF.comp (continuous_id.prodMk continuous_const)) ≠ 0)
    (hr : degree (F b) (hF.comp (continuous_const.prodMk continuous_id)) ≠ 0) :
    Profile F 1 1 := by
  obtain ⟨A,B,h⟩ := profile_exists hF
  have eA := h.comp profile_fst (profile_const a)
  have eB := h.comp (profile_const b) profile_fst
  simp only [mul_one, mul_zero, add_zero, zero_add] at eA eB
  have ha0 : A.det ≠ 0 := fun hz => hl ((degree_eq_det (d := fun x => F x a) (hF.comp (continuous_id.prodMk continuous_const)) eA).trans hz)
  have hb0 : B.det ≠ 0 := fun hz => hr ((degree_eq_det (d := F b) (hF.comp (continuous_const.prodMk continuous_id)) eB).trans hz)
  obtain ⟨hB,hA⟩ := h.equations 2 (fun x => funext (hp x))
  have hb := idem_matrix hb0 (by simpa only [pow_two] using hB)
  rw [hb] at hA
  simp only [show 2 - 1 = (1:ℕ) by rfl, one_pow, Finset.sum_range_zero, one_mul,
    Finset.sum_range_succ, zero_add, mul_add, mul_one, add_mul] at hA
  have ha := idem_matrix ha0 (add_right_cancel hA)
  rwa [ha, hb] at h

theorem degree_ne_zero_of_bijective {f : Tor ι → Tor ι} (hc : Continuous f) (h : Bijective f) :
    degree f hc ≠ 0 := by
  let e : Tor ι ≃ₜ Tor ι := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f h) hc
  obtain ⟨A,ha⟩ := selfmap_profile hc
  obtain ⟨B,hb⟩ := selfmap_profile e.symm.continuous
  have he := hb.comp ha (profile_const 0)
  have eq (x : Tor ι) : e.symm (f x) = x := e.symm_apply_apply x
  simp only [eq, mul_zero, add_zero] at he
  have hd := congrArg Matrix.det (he.unique profile_fst).1
  rw [det_mul, det_one] at hd
  rw [degree_eq_det hc ha]
  intro hzero
  rw [hzero,mul_zero] at hd
  exact zero_ne_one hd
end TorusProof.Winding
