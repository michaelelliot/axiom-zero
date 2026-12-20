import Torus.Main
import Torus.Quasigroup
import Torus.Newman
import Torus.Separation
import HSFormal.Newman.Newman

/-!
# Torus rigidity with the auxiliary topology discharged

This is the entry point to the proof. The prime-order theorem comes from
HSFormal and compact character separation uses Tau Ceti's Peter–Weyl proof.
-/
noncomputable section
open Function
namespace TorusProof.Winding
variable {ι : Type} [Fintype ι] [DecidableEq ι] {F : Tor ι → Tor ι → Tor ι} {m : ℕ}

omit [DecidableEq ι] in
theorem newman_verified : NoSmallFiniteActions ι :=
  noSmallFiniteActions_of_newman HSFormal.Newman.newmanPrimeOrder

omit [DecidableEq ι] in
theorem parameters_verified : LiftParameters ι :=
  liftParameters_of_separation separateCharacters_pw ι

theorem torus_homotopy_iff (hF : Continuous (uncurry F)) (hm : 2 ≤ m)
    (hp : ∀ x, F ((F x)^[m-1] x) = (F x)^[m]) :
    ContinuousMap.Homotopic ⟨uncurry F, hF⟩ torusAddition ↔ StandardProduct F :=
  homotopic_iff_standard newman_verified parameters_verified hF hm hp

theorem torus_unital (hF : Continuous (uncurry F)) (hm : 2 ≤ m)
    (hp : ∀ x, F ((F x)^[m-1] x) = (F x)^[m])
    (e : Tor ι) (hl : ∀ y, F e y = y) (hr : ∀ x, F x e = x) :
    StandardProduct F :=
  rigidity_of_unit newman_verified parameters_verified hF hm hp e hl hr

theorem torus_partial_degrees (hF : Continuous (uncurry F))
    (hp : ∀ x y, F (F x x) y = F x (F x y))
    (a b : Tor ι)
    (hl : degree (fun x => F x a) (hF.comp (continuous_id.prodMk continuous_const)) ≠ 0)
    (hr : degree (F b) (hF.comp (continuous_const.prodMk continuous_id)) ≠ 0) :
    StandardProduct F :=
  rigidity_of_profile newman_verified parameters_verified hF (m := 2) le_rfl
    (fun x => funext (hp x)) (partial_degree_profile hF hp a b hl hr)

theorem torus_quasigroup (hF : Continuous (uncurry F))
    (hp : ∀ x y, F (F x x) y = F x (F x y))
    (hl : ∀ a, Bijective (fun x => F x a)) (hr : ∀ b, Bijective (F b)) :
    StandardProduct F :=
  torus_partial_degrees hF hp 0 0
    (degree_ne_zero_of_bijective _ (hl 0)) (degree_ne_zero_of_bijective _ (hr 0))

variable [Nonempty ι]

/-- Main result, with 'StandardProduct' expanded in the conclusion. -/
theorem torus_rigidity (hF : Continuous (uncurry F)) (hm : 2 ≤ m)
    (hp : ∀ x, F ((F x)^[m-1] x) = (F x)^[m]) :
    (m : ℤ) ^ (Fintype.card ι - 1) < degree (diagonal m F) (diagonal_continuous hF m) ↔
    ∃ g : Tor ι ≃ₜ Tor ι, (∀ x y, g (F x y) = g x + g y) ∧
      ContinuousMap.Homotopic ⟨g, g.continuous⟩ (ContinuousMap.id _) :=
  torus_threshold newman_verified parameters_verified hF hm hp

theorem torus_max_degree_iff (hF : Continuous (uncurry F)) (hm : 2 ≤ m)
    (hp : ∀ x, F ((F x)^[m-1] x) = (F x)^[m]) :
    degree (diagonal m F) (diagonal_continuous hF m) = (m : ℤ) ^ Fintype.card ι ↔
      StandardProduct F :=
  torus_maximal newman_verified parameters_verified hF hm hp

/-- A prescribed map of degree m^n occurs precisely when it is conjugate
to multiplication by m. No classification hypothesis is needed. -/
theorem torus_realization {D : Tor ι → Tor ι} (hm : 2 ≤ m) (hD : Continuous D)
    (hd : degree D hD = (m : ℤ) ^ Fintype.card ι) :
    (∃ F : Tor ι → Tor ι → Tor ι, Continuous (uncurry F) ∧
      (∀ x, F (TorusProof.diagonal F m x) = (F x)^[m]) ∧ TorusProof.diagonal F m = D) ↔
      ∃ h : Tor ι ≃ₜ Tor ι, ∀ x, h (D x) = m • h x := by
  apply power_exists_iff_conjugate hm
  intro F hF hp he
  subst D
  obtain ⟨h,hh,_⟩ := (torus_max_degree_iff hF hm hp).mp hd
  exact ⟨h,hh⟩

theorem torus_count_of_realizable {D : Tor ι → Tor ι} (hm : 2 ≤ m) (hD : Continuous D)
    (hd : degree D hD = (m : ℤ) ^ Fintype.card ι)
    (hex : ∃ F : Tor ι → Tor ι → Tor ι, Continuous (uncurry F) ∧
      (∀ x, F (TorusProof.diagonal F m x) = (F x)^[m]) ∧ TorusProof.diagonal F m = D) :
    Nat.card {F : Tor ι → Tor ι → Tor ι // Continuous (uncurry F) ∧
      (∀ x, F (TorusProof.diagonal F m x) = (F x)^[m]) ∧ TorusProof.diagonal F m = D} =
      (m - 1) ^ Fintype.card ι := by
  obtain ⟨h,he⟩ := (torus_realization hm hD hd).mp hex
  simpa only [Nat.card_eq_fintype_card] using torus_exact_count hm h he

end TorusProof.Winding
