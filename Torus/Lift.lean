import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Covering.Quotient
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Instances.ZMultiples
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Dynamics.Circle.RotationNumber.TranslationNumber
import Mathlib.Tactic.Linarith

/-!
# Lifting continuous unital binary operations on the circle

The universal projection is a covering map. A continuous binary operation
with identity zero admits a jointly continuous lift normalised on both axes.
The lift induces surjective rows. Under injectivity downstairs each lifted
row is a strictly increasing, bijective degree-one circle lift.
-/
noncomputable section
open Set Function
namespace TorusProof

local notation "T" => AddCircle (1 : ℝ)

/-- The quotient by a discrete additive subgroup is a covering map. -/
theorem unitCircle_covering : IsCoveringMap ((↑) : ℝ → T) :=
  (AddSubgroup.isAddQuotientCoveringMap_of_comm (AddSubgroup.zmultiples (1 : ℝ))
    (SetLike.isDiscrete_iff_discreteTopology.mpr inferInstance)).isCoveringMap

theorem circle_winding_of_identity {F : T → T → T} (hF : Continuous (Function.uncurry F))
    (hzero : ∀ y, F 0 y = y) (hzeror : ∀ x, F x 0 = x) :
    ∃ L : ℝ → ℝ → ℝ, Continuous (Function.uncurry L) ∧
      (∀ u v : ℝ, (↑(L u v) : T) = F ↑u ↑v) ∧
      (∀ u v : ℝ, L (u+1) v = L u v + 1) ∧
      (∀ u v : ℝ, L u (v+1) = L u v + 1) ∧ (∀ u, L u 0 = u) := by
  let p : ℝ → T := (↑)
  have hp : Continuous p := AddCircle.continuous_mk' (1 : ℝ)
  let f : C(ℝ × ℝ, T) :=
    ⟨fun t => F (p t.1) (p t.2), hF.comp ((hp.comp continuous_fst).prodMk (hp.comp continuous_snd))⟩
  have hz : p 0 = f (0,0) := (hzero (p 0)).symm
  obtain ⟨l, ⟨hl, he⟩, _⟩ := unitCircle_covering.existsUnique_continuousMap_lifts f (0,0) 0 hz
  have hproj (u v : ℝ) : p (l (u,v)) = F (p u) (p v) := congrFun he (u,v)
  have haxis₁ : (fun u : ℝ => l (u,0)) = id := by
    refine unitCircle_covering.eq_of_comp_eq (l.continuous.comp (continuous_id.prodMk continuous_const))
      continuous_id ?_ 0 hl
    ext u
    exact (hproj u 0).trans (hzeror (p u))
  have haxis₂ : (fun v : ℝ => l (0,v)) = id := by
    refine unitCircle_covering.eq_of_comp_eq (l.continuous.comp (continuous_const.prodMk continuous_id))
      continuous_id ?_ 0 hl
    ext v
    exact (hproj 0 v).trans (hzero (p v))
  have hp1 (u : ℝ) : p (u+1) = p u := AddCircle.coe_add_period _ _
  have hu : (fun t : ℝ × ℝ => l (t.1+1,t.2)) = (fun t => l t + 1) := by
    refine unitCircle_covering.eq_of_comp_eq
      (l.continuous.comp ((continuous_fst.add continuous_const).prodMk continuous_snd))
      (l.continuous.add continuous_const) ?_ (0,0) ?_
    · funext t
      change p (l (t.1+1,t.2)) = p (l (t.1,t.2) + 1)
      rw [hp1, hproj, hp1, hproj]
    · change l (0+1,0) = l (0,0) + 1
      rw [hl]
      exact congrFun haxis₁ _
  have hv : (fun t : ℝ × ℝ => l (t.1,t.2+1)) = (fun t => l t + 1) := by
    refine unitCircle_covering.eq_of_comp_eq
      (l.continuous.comp (continuous_fst.prodMk (continuous_snd.add continuous_const)))
      (l.continuous.add continuous_const) ?_ (0,0) ?_
    · funext t
      change p (l (t.1,t.2+1)) = p (l (t.1,t.2) + 1)
      rw [hp1, hproj, hp1, hproj]
    · change l (0,0+1) = l (0,0) + 1
      rw [hl]
      exact congrFun haxis₂ _
  exact ⟨fun u v => l (u,v), l.continuous, hproj, fun u v => congrFun hu (u,v),
    fun u v => congrFun hv (u,v), fun u => congrFun haxis₁ u⟩

/-- A circle operation whose rows admit continuous degree-one lifts has surjective rows. -/
theorem circleRows_surjective_of_winding {F : T → T → T} {L : ℝ → ℝ → ℝ}
    (hL : Continuous (Function.uncurry L))
    (hproj : ∀ u v : ℝ, (↑(L u v) : T) = F ↑u ↑v)
    (hp2 : ∀ u v : ℝ, L u (v+1) = L u v + 1) :
    ∀ x, Function.Surjective (F x) := by
  intro x y
  obtain ⟨u, _, rfl⟩ := AddCircle.eq_coe_Ico x
  have hcu : Continuous (L u) := hL.comp (continuous_const.prodMk continuous_id)
  have hhit : y ∈ ((↑) : ℝ → T) '' Icc (L u 0) (L u 0 + 1) := by
    rw [AddCircle.coe_image_Icc_eq]
    exact mem_univ _
  obtain ⟨v, hv, rfl⟩ := hhit
  have hbound : L u 1 = L u 0 + 1 := by simpa using hp2 u 0
  rw [← hbound] at hv
  obtain ⟨w, _, hw⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 1 from zero_le_one)
    hcu.continuousOn hv
  exact ⟨↑w, (hproj u w).symm.trans (congrArg ((↑) : ℝ → T) hw)⟩

/-- A continuous unital circle operation has surjective rows by the intermediate value theorem. -/
theorem circleRows_surjective {F : T → T → T} (hF : Continuous (Function.uncurry F))
    (hzero : ∀ y, F 0 y = y) (hzeror : ∀ x, F x 0 = x) :
    ∀ x, Function.Surjective (F x) := by
  obtain ⟨L, hL, hproj, _, hp2, _⟩ := circle_winding_of_identity hF hzero hzeror
  exact circleRows_surjective_of_winding hL hproj hp2

/-- Injectivity downstairs forces strict increase upstairs, since a degree-one
lift cannot be decreasing. -/
theorem circleRows_strictMono {F : T → T → T} {L : ℝ → ℝ → ℝ}
    (hL : Continuous (Function.uncurry L))
    (hproj : ∀ u v : ℝ, (↑(L u v) : T) = F ↑u ↑v)
    (hp2 : ∀ u v : ℝ, L u (v+1) = L u v + 1)
    (hinj : ∀ x, Function.Injective (F x)) : ∀ u, StrictMono (L u) := by
  have hcu (u : ℝ) : Continuous (L u) := hL.comp (continuous_const.prodMk continuous_id)
  have hinjL (u : ℝ) : Injective (L u) := by
    intro x y h
    have hxy : (x : T) = (y : T) := hinj ↑u <| by rw [← hproj, ← hproj, h]
    have hh : ((x-y : ℝ) : T) = 0 := by rw [AddCircle.coe_sub, hxy, sub_self]
    obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff 1).mp hh
    have period : Function.Periodic (fun z => L u z - z) (1 : ℝ) := by
      intro z
      dsimp
      rw [hp2]
      linarith
    have how := period.zsmul k y
    rw [hk, show y + (x-y) = x by linarith] at how
    linarith
  have hmono (u : ℝ) : StrictMono (L u) := by
    refine ((hcu u).strictMono_of_inj (hinjL u)).resolve_right ?_
    intro ha
    have hb : L u 1 = L u 0 + 1 := by simpa using hp2 u 0
    linarith [ha zero_lt_one]
  exact hmono

private theorem mkLift {F : T → T → T} {L : ℝ → ℝ → ℝ}
    (hL : Continuous (Function.uncurry L))
    (hproj : ∀ u v : ℝ, (↑(L u v) : T) = F ↑u ↑v)
    (hp1 : ∀ u v : ℝ, L (u+1) v = L u v + 1)
    (hp2 : ∀ u v : ℝ, L u (v+1) = L u v + 1)
    (hinj : ∀ x, Function.Injective (F x)) :
    ∃ M : ℝ → CircleDeg1Lift, (∀ u v, M u v = L u v) ∧ Continuous (fun p : ℝ × ℝ => M p.1 p.2) ∧
      (∀ u v : ℝ, (↑(M u v) : T) = F ↑u ↑v) ∧
      (∀ u v : ℝ, M (u+1) v = M u v + 1) ∧
      (∀ u, Function.Bijective (M u)) := by
  have hcu (u : ℝ) : Continuous (L u) := hL.comp (continuous_const.prodMk continuous_id)
  have hmono := circleRows_strictMono hL hproj hp2 hinj
  let M : ℝ → CircleDeg1Lift := fun u => ⟨⟨L u, (hmono u).monotone⟩, hp2 u⟩
  refine ⟨M, fun _ _ => rfl, hL, hproj, hp1, fun u => ⟨(hmono u).injective, ?_⟩⟩
  exact (M u).continuous_iff_surjective.mp (hcu u)

/-- A unital operation with injective rows admits a lift by degree-one bijections. -/
theorem circleRows_lift {F : T → T → T} (hF : Continuous (Function.uncurry F))
    (hzero : ∀ y, F 0 y = y) (hzeror : ∀ x, F x 0 = x)
    (hinj : ∀ x, Function.Injective (F x)) :
    ∃ L : ℝ → CircleDeg1Lift, Continuous (fun p : ℝ × ℝ => L p.1 p.2) ∧
      (∀ u v : ℝ, (↑(L u v) : T) = F ↑u ↑v) ∧
      (∀ u v : ℝ, L (u+1) v = L u v + 1) ∧
      (∀ u, Function.Bijective (L u)) ∧ (∀ u, L u 0 = u) := by
  obtain ⟨L, hL, hproj, hp1, hp2, haxis⟩ := circle_winding_of_identity hF hzero hzeror
  obtain ⟨M, he, hM, hMproj, hMshift, hMbij⟩ := mkLift hL hproj hp1 hp2 hinj
  exact ⟨M, hM, hMproj, hMshift, hMbij, fun u => (he u 0).trans (haxis u)⟩

/-- Injectivity downstairs forces strict increase upstairs, since a degree-one
lift cannot be decreasing. -/
theorem circleRows_lift_of_winding {F : T → T → T} {L : ℝ → ℝ → ℝ}
    (hL : Continuous (Function.uncurry L))
    (hproj : ∀ u v : ℝ, (↑(L u v) : T) = F ↑u ↑v)
    (hp1 : ∀ u v : ℝ, L (u+1) v = L u v + 1)
    (hp2 : ∀ u v : ℝ, L u (v+1) = L u v + 1)
    (hinj : ∀ x, Function.Injective (F x)) :
    ∃ M : ℝ → CircleDeg1Lift, Continuous (fun p : ℝ × ℝ => M p.1 p.2) ∧
      (∀ u v : ℝ, (↑(M u v) : T) = F ↑u ↑v) ∧
      (∀ u v : ℝ, M (u+1) v = M u v + 1) ∧
      (∀ u, Function.Bijective (M u)) := by
  obtain ⟨M, _, hM, hMproj, hMshift, hMbij⟩ := mkLift hL hproj hp1 hp2 hinj
  exact ⟨M, hM, hMproj, hMshift, hMbij⟩

end TorusProof
end
