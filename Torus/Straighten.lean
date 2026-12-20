import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Dynamics.Circle.RotationNumber.TranslationNumber
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-!
# From a recurrent circle lift to a conjugacy

A lift of degree one need not be continuous. Mathlib's abstract
semiconjugacy is therefore insufficient by itself. The lemmas here
establish strict monotonicity by recurrence and continuity by density.
-/

open Set Function CircleDeg1Lift
namespace TorusProof

private abbrev C := AddCircle (1 : ℝ)

private lemma same_mod_int {x y : ℝ} (h : (x : C) = (y : C)) :
    ∃ k : ℤ, x = y + k := by
  have h' : ((x - y : ℝ) : C) = 0 := by
    rw [AddCircle.coe_sub, h, sub_self]
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff 1).mp h'
  rw [zsmul_eq_mul, mul_one] at hk
  exact ⟨k, (sub_eq_iff_eq_add'.mp hk.symm)⟩

lemma lift_respects_mod {x y : ℝ} (H : CircleDeg1Lift) (h : (x : C) = (y : C)) :
    (H x : C) = (H y : C) := by
  obtain ⟨k, rfl⟩ := same_mod_int h
  rw [H.map_add_int, AddCircle.coe_add]
  have he : ((k : ℝ) : C) = 0 := (AddCircle.coe_eq_zero_iff 1).mpr
    ⟨k, by rw [zsmul_eq_mul, mul_one]⟩
  rw [he, add_zero]

/-- The semiconjugacy intertwines all natural powers. -/
lemma semiconj_iter (f H : CircleDeg1Lift) (a : ℝ)
    (h : ∀ x, H (f x) = H x + a) (x : ℝ) (n : ℕ) :
    H (f^[n] x) = H x + n * a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', h, ih, Nat.cast_succ, add_mul, one_mul, add_assoc]

private lemma semiconj_strict (f H : CircleDeg1Lift) (a : ℝ)
    (h : ∀ x, H (f x) = H x + a)
    (hd : DenseRange (fun j : ℤ => j • (a : C)))
    (hr : ∀ (x : ℝ) (U : Set C), IsOpen U → (x : C) ∈ U →
      ∃ n : ℕ, 0 < n ∧ (↑(f^[n] x) : C) ∈ U) :
    StrictMono H := by
  intro x y hxy
  by_contra! hle
  have hconst : ∀ z ∈ Ioo x y, H z = H x :=
    fun z hz => le_antisymm ((H.mono hz.2.le).trans hle) (H.mono hz.1.le)
  obtain ⟨z, hz⟩ := exists_between hxy
  obtain ⟨n, hn, w, hw, hquot⟩ := hr z ((fun t : ℝ => (t : C)) '' Ioo x y)
    (QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo) ⟨z, hz, rfl⟩
  have hzero : addOrderOf (a : C) = 0 := AddCircle.denseRange_zsmul_iff.mp hd
  apply (addOrderOf_eq_zero_iff'.mp hzero) n hn
  have heq := lift_respects_mod H hquot
  rw [semiconj_iter f H a h z n, hconst w hw, hconst z hz, AddCircle.coe_add,
      ← nsmul_eq_mul, AddCircle.coe_nsmul] at heq
  exact add_left_cancel (heq.symm.trans (add_zero _).symm)

private lemma semiconj_cont (f H : CircleDeg1Lift) (a : ℝ)
    (h : ∀ x, H (f x) = H x + a)
    (hd : DenseRange (fun j : ℕ => (↑((j : ℝ) * a) : C))) :
    Continuous H := by
  have hsurj : Surjective (fun x : C => (H 0 : C) + x) :=
    fun y => ⟨y - (H 0 : C), add_sub_cancel _ _⟩
  have hd' := hsurj.denseRange.comp hd (continuous_id.const_add (H 0 : C))
  apply H.monotone.continuous_of_denseRange
  apply (QuotientAddGroup.dense_preimage_mk.mpr hd').mono
  intro y hy
  obtain ⟨n, hn⟩ := hy
  have heq : (y : C) = (H (f^[n] 0) : C) := by
    rw [semiconj_iter f H a h 0 n, AddCircle.coe_add]
    exact hn.symm
  obtain ⟨k, hk⟩ := same_mod_int heq
  exact ⟨f^[n] 0 + k, (H.map_add_int _ _).trans hk.symm⟩

/-- A recurrent orientation-preserving lift with dense forward rotation
orbit admits an increasing homeomorphic lift conjugating it to translation. -/
theorem straighten_dense (f : CircleDeg1Lift) (hf : Function.Bijective f)
    (hd : DenseRange (fun j : ℕ => (↑((j : ℝ) * f.translationNumber) : AddCircle (1:ℝ))))
    (hr : ∀ (x : ℝ) (U : Set (AddCircle (1:ℝ))), IsOpen U → (x : AddCircle (1:ℝ)) ∈ U →
      ∃ n : ℕ, 0 < n ∧ (↑(f^[n] x) : AddCircle (1:ℝ)) ∈ U) :
    ∃ H : CircleDeg1Lift, StrictMono H ∧ Continuous H ∧
      ∀ x, H (f x) = H x + f.translationNumber := by
  let a := f.translationNumber
  have hz : DenseRange (fun j : ℤ => j • (a : C)) := by
    apply hd.mono
    rintro _ ⟨n, rfl⟩
    refine ⟨(n : ℤ), ?_⟩
    simp only [natCast_zsmul, ← AddCircle.coe_nsmul, nsmul_eq_mul, a]
  obtain ⟨H, hH⟩ := semiconj_of_isUnit_of_translationNumber_eq
    (isUnit_iff_bijective.mpr hf) (translate (Multiplicative.ofAdd a)).isUnit
    (translationNumber_translate a).symm
  have h : ∀ x, H (f x) = H x + a :=
    fun x => (hH x).trans ((translate_apply a (H x)).trans (add_comm _ _))
  exact ⟨H, semiconj_strict f H a h hz hr, semiconj_cont f H a h hd, h⟩

theorem straighten (f : CircleDeg1Lift) (hf : Function.Bijective f)
    (hd : DenseRange (fun j : ℕ => (↑(((2^j : ℕ) : ℝ) * f.translationNumber) : AddCircle (1:ℝ))))
    (hr : ∀ (x : ℝ) (U : Set (AddCircle (1:ℝ))), IsOpen U → (x : AddCircle (1:ℝ)) ∈ U →
      ∃ n : ℕ, 0 < n ∧ (↑(f^[n] x) : AddCircle (1:ℝ)) ∈ U) :
    ∃ H : CircleDeg1Lift, StrictMono H ∧ Continuous H ∧
      ∀ x, H (f x) = H x + f.translationNumber := by
  apply straighten_dense f hf _ hr
  apply hd.mono
  rintro _ ⟨j, rfl⟩
  exact ⟨2^j, rfl⟩

/-- A continuous strictly monotone degree-one lift descends to a homeomorphism. -/
theorem descend_lift (H : CircleDeg1Lift) (hs : StrictMono H) (hc : Continuous H) :
    ∃ h : AddCircle (1 : ℝ) ≃ₜ AddCircle (1 : ℝ),
      ∀ x : ℝ, h (x : AddCircle (1 : ℝ)) = (H x : AddCircle (1 : ℝ)) := by
  let q := fun x : ℝ => (x : C)
  have hq : Surjective q := QuotientAddGroup.mk_surjective
  choose repr hrepr using (show Surjective q from hq)
  let g := fun y : C => q (H (repr y))
  have hg : ∀ x : ℝ, g (q x) = q (H x) :=
    fun x => lift_respects_mod H (hrepr (q x))
  have hgi : Injective g := by
    intro x y hxy
    obtain ⟨u, rfl⟩ := hq x
    obtain ⟨v, rfl⟩ := hq y
    rw [hg, hg] at hxy
    obtain ⟨k, hk⟩ := same_mod_int hxy
    have he : u = v + k := hs.injective (hk.trans (H.map_add_int _ _).symm)
    rw [he]
    change (↑(v + k : ℝ) : C) = (v : C)
    have he' : ((k : ℝ) : C) = 0 := (AddCircle.coe_eq_zero_iff 1).mpr
      ⟨k, by rw [zsmul_eq_mul, mul_one]⟩
    rw [AddCircle.coe_add, he', add_zero]
  have hgs : Surjective g := by
    intro x
    obtain ⟨u, rfl⟩ := hq x
    obtain ⟨v, rfl⟩ := (H.continuous_iff_surjective.mp hc) u
    exact ⟨q v, hg v⟩
  have hgc : Continuous g := by
    have hqo : IsOpenQuotientMap q := QuotientAddGroup.isOpenQuotientMap_mk
    apply hqo.continuous_comp_iff.mp
    rw [show g ∘ q = q ∘ H from funext hg]
    exact QuotientAddGroup.continuous_mk.comp hc
  exact ⟨@Continuous.homeoOfEquivCompactToT2 _ _ _ _ _ _ (Equiv.ofBijective g ⟨hgi, hgs⟩) hgc,
    hg⟩

end TorusProof
