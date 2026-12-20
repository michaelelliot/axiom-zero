import Torus.Brouwer
import Torus.Compact
import Torus.Closure
import Torus.Section
import Torus.Semi
import Torus.Propagate
import Torus.DenseLaw

/-!
# The higher-dimensional argument

The two named inputs are visible as hypotheses, never as axioms. The proof
uses one-parameter lifting for compact abelian groups in place of the
interpolation and character argument in the manuscript.
-/
noncomputable section
open Function
namespace TorusProof.Winding
variable {ι : Type} [Fintype ι] [DecidableEq ι] {F : Tor ι → Tor ι → Tor ι} {m : ℕ}

def StandardProduct (F : Tor ι → Tor ι → Tor ι) : Prop :=
  ∃ g : Tor ι ≃ₜ Tor ι, (∀ x y, g (F x y) = g x + g y) ∧
    ContinuousMap.Homotopic ⟨g, g.continuous⟩ (ContinuousMap.id _)

theorem rigidity_of_profile (hN : NoSmallFiniteActions ι) (hP : LiftParameters ι)
    (hF : Continuous (uncurry F)) (hm : 2 ≤ m)
    (hp : ∀ x, F ((F x)^[m-1] x) = (F x)^[m])
    (hprof : Profile F 1 1) : StandardProduct F := by
  have hB := ballFixedPoint ι
  obtain ⟨L, hL⟩ := hprof.family
  obtain ⟨u,α,_,_,K,_,hdense,hK,_,hpowers,hdrift,_⟩ :=
    Family.compact_drift hB (boundedPeriodicity_of_noSmallFiniteActions hN) hL hF hm hp
  have hpow := fun n => (hpowers n).1
  obtain ⟨H,hH,hs,he⟩ := Family.semiconj_of_compact_drift hL hK hpow hdrift
  obtain ⟨h,hh,hπ⟩ := descend_H hH hs
  have hr (x : Tor ι) : h (F (proj u) x) = h x + proj α := by
    obtain ⟨v,rfl⟩ := proj_surjective x
    rw [← hL, ← hπ, he, proj_add, hπ]
  have hdn : DenseRange (fun j : ℕ => (m^j : ℕ) • proj α) := by
    have eq : (fun j : ℕ => (m^j : ℕ) • proj α) = (fun j : ℕ => proj ((m^j : ℕ) • α)) := by
      funext j i
      exact (AddCircle.coe_nsmul (1:ℝ) (x := α i) (n := m^j)).symm
    rw [eq]
    exact hdense
  have hd : DenseRange (fun n : ℕ => n • proj α) := by
    apply hdn.mono
    rintro _ ⟨j,rfl⟩
    exact ⟨m^j,rfl⟩
  have hf : Continuous (F (proj u)) := hF.comp (continuous_const.prodMk continuous_id)
  have hbij := Family.torus_row_bijective hB hL hF hm hp (proj u)
  refine powerClosure hf hbij ⟨K,hK,hpow⟩ 0 hh hr hd ?_
  intro G _ _ _ _ _ ρ hc hρ E hE heq
  obtain ⟨g,rfl⟩ := homeo_of_parameters hB hP hH hs hh hπ ρ hc hρ hE heq
  obtain ⟨k,hk,hkg⟩ := conjugateOfDenseRow hm hF hp g (proj u) (proj α) hr hdn
  refine ⟨k,hk,?_⟩
  have hh' := homotopic_translate_of_shift hH hs hh hπ (proj α - g (proj u))
  have ee : (⟨k,k.continuous⟩ : C(Tor ι,Tor ι)) =
      ⟨fun x => g x + (proj α - g (proj u)),hh.add continuous_const⟩ :=
    DFunLike.ext _ _ hkg
  rw [ee]
  exact hh'

omit [Fintype ι] [DecidableEq ι] in
theorem StandardProduct.unit (h : StandardProduct F) :
    ∃ e, (∀ y, F e y = y) ∧ (∀ x, F x e = x) := by
  obtain ⟨g,hg,_⟩ := h
  obtain ⟨e,he⟩ := g.surjective 0
  refine ⟨e,fun y => g.injective ?_,fun x => g.injective ?_⟩
  · rw [hg, he, zero_add]
  · rw [hg, he, add_zero]

theorem rigidity_of_unit (hN : NoSmallFiniteActions ι) (hP : LiftParameters ι)
    (hF : Continuous (uncurry F)) (hm : 2 ≤ m)
    (hp : ∀ x, F ((F x)^[m-1] x) = (F x)^[m])
    (e : Tor ι) (hl : ∀ y, F e y = y) (hr : ∀ x, F x e = x) :
    StandardProduct F :=
  rigidity_of_profile hN hP hF hm hp (profile_of_identity hF e hl hr)

theorem homotopic_iff_standard (hN : NoSmallFiniteActions ι) (hP : LiftParameters ι)
    (hF : Continuous (uncurry F)) (hm : 2 ≤ m)
    (hp : ∀ x, F ((F x)^[m-1] x) = (F x)^[m]) :
    ContinuousMap.Homotopic ⟨uncurry F, hF⟩ torusAddition ↔ StandardProduct F := by
  rw [← profile_iff_homotopic]
  refine ⟨rigidity_of_profile hN hP hF hm hp,fun h => ?_⟩
  obtain ⟨e,hl,hr⟩ := h.unit
  exact profile_of_identity hF e hl hr

variable [Nonempty ι]

/-- The degree threshold in positive dimension, with both topological inputs explicit. -/
theorem torus_threshold (hN : NoSmallFiniteActions ι) (hP : LiftParameters ι)
    (hF : Continuous (uncurry F)) (hm : 2 ≤ m)
    (hp : ∀ x, F ((F x)^[m-1] x) = (F x)^[m]) :
    (m : ℤ) ^ (Fintype.card ι - 1) < degree (diagonal m F) (diagonal_continuous hF m) ↔
      StandardProduct F :=
  (threshold_iff_homotopic hF hm hp).trans (homotopic_iff_standard hN hP hF hm hp)

theorem torus_maximal (hN : NoSmallFiniteActions ι) (hP : LiftParameters ι)
    (hF : Continuous (uncurry F)) (hm : 2 ≤ m)
    (hp : ∀ x, F ((F x)^[m-1] x) = (F x)^[m]) :
    degree (diagonal m F) (diagonal_continuous hF m) = (m : ℤ) ^ Fintype.card ι ↔
      StandardProduct F :=
  (maximal_iff_homotopic hF hm hp).trans (homotopic_iff_standard hN hP hF hm hp)

end TorusProof.Winding
