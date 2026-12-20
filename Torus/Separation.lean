import Torus.Parameters
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Topology.Algebra.ContinuousMonoidHom
import TauCeti.RepresentationTheory.Compact.RepresentativeDensity
import TauCeti.RepresentationTheory.Compact.UnitaryModel

/-!
# Separation by continuous characters of compact abelian groups

Tau Ceti's Peter–Weyl theorem separates points by finite-dimensional
unitary matrix coefficients. To obtain a character separating b from 1,
work inside the range of π(b) − I. This subspace contains no nonzero
fixed vector of π(b). A minimal nonzero invariant subspace in the range
is a common eigenspace, even for an infinite commuting family.
-/
noncomputable section
open Function Set
open scoped InnerProductSpace
namespace TorusProof.Winding

/-- A commuting family has a common eigenvector in every nonzero
invariant subspace. Minimality is taken only over natural dimensions. -/
private theorem common_vector {I E : Type*} [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E] (A : I → Module.End ℂ E)
    (hc : ∀ i j v, A i (A j v) = A j (A i v))
    {R : Submodule ℂ E} (hne : R ≠ ⊥) (hr : ∀ i, ∀ v ∈ R, A i v ∈ R) :
    ∃ v ∈ R, v ≠ 0 ∧ ∀ i, ∃ z : ℂ, A i v = z • v := by
  let S : Set (Submodule ℂ E) :=
    {W | W ≤ R ∧ W ≠ ⊥ ∧ ∀ i, ∀ v ∈ W, A i v ∈ W}
  have hS : S.Nonempty := ⟨R, le_rfl, hne, hr⟩
  obtain ⟨W, ⟨hWR, hW, hA⟩, hmin⟩ :=
    (measure (fun U : Submodule ℂ E => Module.finrank ℂ U)).wf.has_min S hS
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
  refine ⟨v, hWR hv, hv0, fun i => ?_⟩
  let : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hW
  let T : Module.End ℂ W := (A i).restrict (hA i)
  obtain ⟨z, hz⟩ := Module.End.exists_eigenvalue T
  obtain ⟨w, hw⟩ := hz.exists_hasEigenvector
  let Q := W ⊓ (A i).eigenspace z
  have hQ : Q ∈ S := by
    refine ⟨inf_le_left.trans hWR, ?_, ?_⟩
    · have hzw : A i w.val = z • w.val := congrArg Subtype.val hw.apply_eq_smul
      have hwQ : w.val ∈ Q := ⟨w.property, Module.End.mem_eigenspace_iff.mpr hzw⟩
      intro hbot
      rw [hbot, Submodule.mem_bot] at hwQ
      exact hw.2 (Subtype.ext hwQ)
    · intro j u hu
      refine ⟨hA j _ hu.1, Module.End.mem_eigenspace_iff.mpr ?_⟩
      rw [hc, Module.End.mem_eigenspace_iff.mp hu.2, map_smul]
  have hWQ : W ≤ Q := by
    by_contra h
    exact hmin Q hQ (Submodule.finrank_lt_finrank_of_lt
      (show Q < W from lt_of_le_not_ge inf_le_left h))
  exact ⟨z, Module.End.mem_eigenspace_iff.mp (hWQ hv).2⟩

/-- Compress the representation to a common eigenline in the range of
A b − I. The eigenvalue is continuous as an inner product quotient. -/
private theorem character_of_action {B E : Type*} [CommGroup B] [TopologicalSpace B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (A : B → Module.End ℂ E) (hm : ∀ s t w, A (s*t) w = A s (A t w))
    (hu : ∀ s v w, ⟪A s v, A s w⟫_ℂ = ⟪v, w⟫_ℂ)
    (ht : ∀ w, Continuous (fun s => A s w)) (b : B) (hb : ∃ w, A b w ≠ w) :
    ∃ χ : B → Circle, Continuous χ ∧ (∀ s t, χ (s*t) = χ s * χ t) ∧ χ b ≠ 1 := by
  have hc (s t : B) (w : E) : A s (A t w) = A t (A s w) := by
    rw [← hm, ← hm, mul_comm]
  let R := LinearMap.range (A b - LinearMap.id)
  have hr : R ≠ ⊥ := by
    obtain ⟨w, hw⟩ := hb
    have hwR : A b w - w ∈ R := ⟨w, rfl⟩
    intro h
    rw [h, Submodule.mem_bot] at hwR
    exact hw (sub_eq_zero.mp hwR)
  have hAR (s : B) : ∀ v ∈ R, A s v ∈ R := by
    rintro v ⟨w, rfl⟩
    refine ⟨A s w, ?_⟩
    change A b (A s w) - A s w = A s (A b w - w)
    rw [map_sub, hc]
  obtain ⟨v, hvR, hv, hall⟩ := common_vector A hc hr hAR
  have hmov : A b v ≠ v := by
    intro hfix
    obtain ⟨w, hw⟩ := hvR
    change A b w - w = v at hw
    have he := hu b w v
    rw [hfix] at he
    apply hv
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    calc
      ⟪v, v⟫_ℂ = ⟪A b w - w, v⟫_ℂ := congrArg (fun z => ⟪z, v⟫_ℂ) hw.symm
      _ = 0 := by rw [inner_sub_left, he, sub_self]
  choose z hz using hall
  have hnorm (s : B) : ‖z s‖ = 1 := by
    have hs := (LinearMap.norm_map_iff_inner_map_map (A s)).mpr (hu s) v
    rw [hz, norm_smul] at hs
    exact mul_right_cancel₀ (norm_ne_zero_iff.mpr hv) (hs.trans (one_mul _).symm)
  have hcontinuous : Continuous z := by
    have heq : z = fun s => ⟪v, A s v⟫_ℂ / ⟪v, v⟫_ℂ := by
      funext s
      rw [hz, inner_smul_right, mul_div_cancel_right₀ _ (inner_self_ne_zero.mpr hv)]
    rw [heq]
    exact (continuous_const.inner (ht v)).div_const _
  let χ : B → Circle := fun s => ⟨z s, mem_sphere_zero_iff_norm.mpr (hnorm s)⟩
  refine ⟨χ, hcontinuous.subtype_mk _, ?_, ?_⟩
  · intro s t
    apply Circle.ext
    change z (s*t) = z s * z t
    apply smul_left_injective ℂ hv
    calc
      z (s*t) • v = A t (A s v) := by rw [← hz, mul_comm, hm]
      _ = (z s * z t) • v := by rw [hz s, map_smul, hz t, smul_smul]
  · intro h
    have heq : z b = 1 := congrArg (fun c : Circle => (c : ℂ)) h
    exact hmov (by rw [hz, heq, one_smul])

private theorem character_at_quotient {B : Type} [CommGroup B] [TopologicalSpace B]
    [IsTopologicalGroup B] [CompactSpace B] [T2Space B] (b : B) (hb : b ≠ 1) :
    ∃ χ : B → Circle, Continuous χ ∧ (∀ s t, χ (s*t) = χ s * χ t) ∧ χ b ≠ 1 := by
  let : MeasurableSpace B := borel B
  let : BorelSpace B := ⟨rfl⟩
  obtain ⟨f, hf, hsep⟩ := TauCeti.exists_isRepresentative_apply_ne (𝕜 := ℂ) b 1 hb
  obtain ⟨n, ρ, hρ, hunit, v, w, rfl⟩ :=
    TauCeti.isRepresentative_iff_exists_isUnitary.mp hf
  let A (s : B) := (ρ s).toLinearMap
  refine character_of_action A ?_ hunit (fun u => hρ.clm_apply continuous_const) b ⟨v, ?_⟩
  · intro s t u
    dsimp only [A]
    rw [map_mul]
    rfl
  · intro hv
    change ρ b v = v at hv
    apply hsep
    rw [TauCeti.ContRepresentation.matrixCoeff_apply,
      TauCeti.ContRepresentation.matrixCoeff_apply, hv, map_one]
    rfl

/-- Continuous characters into the additive unit circle distinguish any
two points of a compact Hausdorff abelian group. -/
theorem separateCharacters_pw : SeparateCharacters := by
  intro G _ _ _ _ _ x y hxy
  let : T2Space (Multiplicative G) := ‹T2Space G›
  let j : G → Multiplicative G := Multiplicative.ofAdd
  have hn : j x / j y ≠ 1 := div_ne_one.mpr (fun h => hxy (Multiplicative.ofAdd.injective h))
  obtain ⟨ψ, hc, hm, hsep⟩ := character_at_quotient (j x / j y) hn
  let e := AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)
  let h : G → AddCircle (1 : ℝ) := fun u => e.symm (ψ (j u))
  have he (u : G) : e (h u) = ψ (j u) := e.apply_symm_apply _
  have hadd (u v : G) : h (u+v) = h u + h v := by
    apply e.injective
    have headd (r s : AddCircle (1 : ℝ)) : e (r+s) = e r * e s := by
      simp only [e, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_add]
    rw [he, headd, he, he, ← hm]
    rfl
  have ht : Continuous h := e.symm.continuous.comp (hc.comp continuous_ofAdd)
  refine ⟨⟨AddMonoidHom.mk' h hadd, ht⟩, ?_⟩
  intro hEq
  change h x = h y at hEq
  apply hsep
  apply mul_right_cancel (b := ψ (j y))
  rw [← hm, div_mul_cancel, one_mul, ← he, ← he, hEq]

end TorusProof.Winding
end
