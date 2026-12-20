import Torus.Iteration
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.Separation.Connected
import Torus.DenseOrbit
import Mathlib.Tactic.Abel

/-!
# Reconstruction from the power map

A continuous map commuting with multiplication by m on a torus is affine.
Here the proof uses finite torsion and connectedness, so it needs no lift
of the commuting map and no homotopy normalisation of a conjugacy.
-/

noncomputable section
open Set Filter Topology Function
namespace TorusProof

section General
variable {X : Type*} [AddCommGroup X] [TopologicalSpace X]
  [IsTopologicalAddGroup X] [PreconnectedSpace X] [T2Space X]

/-- On a connected group with finite torsion at each level and sequentially dense
m-power torsion, continuous maps commuting with multiplication by m are affine. -/
theorem affine_of_commuting_nsmul {m : ℕ} (hm : 1 < m)
    (hfin : ∀ n : ℕ, 0 < n → {x : X | n • x = 0}.Finite)
    (hd : ∀ y : X, ∃ s : ℕ → X, Tendsto s atTop (𝓝 y) ∧ ∀ k, (m ^ k : ℕ) • s k = 0)
    (u : X → X) (hu : Continuous u) (hc : ∀ z, u (m • z) = m • u z) (x y : X) :
    u (x + y) = u x + u y - u 0 := by
  have hp (k : ℕ) (z : X) : u ((m ^ k : ℕ) • z) = (m ^ k : ℕ) • u z := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', mul_smul, hc, ih, mul_smul]
  obtain ⟨s, hs, ht⟩ := hd y
  have hstep (k : ℕ) : u (x + s k) = u x + u (s k) - u 0 := by
    let δ := fun z : X => u (z + s k) - u z
    have hδ : Continuous δ := (hu.comp (continuous_id.add continuous_const)).sub hu
    have hf : (range δ).Finite := by
      refine (hfin (m ^ k) (pow_pos (Nat.zero_lt_of_lt hm) k)).subset ?_
      rintro _ ⟨z, rfl⟩
      change (m ^ k : ℕ) • (u (z + s k) - u z) = 0
      rw [smul_sub, ← hp, ← hp, smul_add, ht, add_zero, sub_self]
    have he : δ x = δ 0 := by
      by_contra hne
      exact (isPreconnected_range hδ).infinite_of_nontrivial
        ⟨δ x, mem_range_self _, δ 0, mem_range_self _, hne⟩ hf
    unfold δ at he
    rw [zero_add] at he
    rw [sub_eq_iff_eq_add.mp he]
    abel
  exact isClosed_eq (hu.comp (continuous_const.add continuous_id))
    ((continuous_const.add hu).sub continuous_const) |>.mem_of_tendsto hs
      (Eventually.of_forall hstep)

end General

variable {ι : Type*}

lemma torus_torsion_finite [Finite ι] (n : ℕ) (hn : 0 < n) :
    {x : ι → UnitAddCircle | n • x = 0}.Finite := by
  refine (Set.Finite.pi (fun _ : ι => AddCircle.finite_torsion (1 : ℝ) hn)).subset ?_
  exact fun _ hx i _ => congrFun hx i


/-- Explicit parametrisation of all points killed by n. -/
def circleTorsionEquiv {n : ℕ} (hn : 0 < n) :
    {x : UnitAddCircle // n • x = 0} ≃ ZMod n := by
  letI : NeZero n := ⟨hn.ne'⟩
  let f : ZMod n → {x : UnitAddCircle // n • x = 0} :=
    fun j => ⟨ZMod.toAddCircle j, by
      rw [← map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, map_zero]⟩
  refine (Equiv.ofBijective f ⟨?_, ?_⟩).symm
  · exact fun i j hij => ZMod.toAddCircle_injective n (congrArg Subtype.val hij)
  · rintro ⟨x, hx⟩
    obtain ⟨j, _, hj⟩ := (AddCircle.nsmul_eq_zero_iff hn).mp hx
    refine ⟨(j : ZMod n), Subtype.ext ?_⟩
    change ZMod.toAddCircle (j : ZMod n) = x
    rw [ZMod.toAddCircle_natCast]
    simpa only [mul_one] using hj

def torusTorsionEquiv {n : ℕ} (hn : 0 < n) :
    {x : ι → UnitAddCircle // n • x = 0} ≃ (ι → ZMod n) := by
  let e : {x : ι → UnitAddCircle // n • x = 0} ≃
      {x : ι → UnitAddCircle // ∀ i, n • x i = 0} :=
    Equiv.subtypeEquivRight fun _ => ⟨fun h i => congrFun h i, fun h => funext h⟩
  exact e.trans (Equiv.subtypePiEquivPi.trans (Equiv.piCongrRight fun _ => circleTorsionEquiv hn))


section Products
variable {X : Type*} [AddCommGroup X] [TopologicalSpace X]
  {m : ℕ} {D : X → X} {F : X → X → X}

omit [TopologicalSpace X] in
lemma iterate_add_coords (h : X → X) (hF : ∀ x y, h (F x y) = h x + h y)
    (x y : X) (k : ℕ) : h ((F x)^[k] y) = k • h x + h y := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply', hF, ih, succ_nsmul]
    abel

omit [TopologicalSpace X] in
lemma diagonal_add_coords (hm : 1 < m) (h : X → X)
    (hF : ∀ x y, h (F x y) = h x + h y) (x : X) :
    h (diagonal F m x) = m • h x := by
  rw [diagonal, iterate_add_coords h hF, ← succ_nsmul, Nat.sub_add_cancel hm.le]

variable [IsTopologicalAddGroup X]

/-- Every law in addition coordinates is continuous and satisfies the row power equation. -/
lemma conjugate_power_law (hm : 1 < m) (h : X ≃ₜ X)
    (hF : ∀ x y, h (F x y) = h x + h y) :
    Continuous (uncurry F) ∧ ∀ x, F (diagonal F m x) = (F x)^[m] := by
  constructor
  · have he : uncurry F = fun p : X × X => h.symm (h p.1 + h p.2) := by
      funext p
      rw [uncurry, ← hF, h.symm_apply_apply]
    rw [he]
    exact h.symm.continuous.comp
      ((h.continuous.comp continuous_fst).add (h.continuous.comp continuous_snd))
  · intro x
    funext y
    apply h.injective
    rw [hF, diagonal_add_coords hm h hF, iterate_add_coords h hF]

/-- Pull back addition translated by t in the fixed coordinates h. -/
def translatedLaw (h : X ≃ₜ X) (t x y : X) : X :=
  h.symm (h x + h y + t)

lemma translatedLaw_valid (hm : 1 < m) (h : X ≃ₜ X) (hD : ∀ x, h (D x) = m • h x)
    (t : X) (ht : (m - 1) • t = 0) :
    (∃ g : X ≃ₜ X, ∀ x y, g (translatedLaw h t x y) = g x + g y) ∧
      diagonal (translatedLaw h t) m = D := by
  let g := h.trans (Homeomorph.addRight t)
  have hg (x y : X) : g (translatedLaw h t x y) = g x + g y := by
    change h (h.symm (h x + h y + t)) + t = h x + t + (h y + t)
    rw [h.apply_symm_apply]
    abel
  refine ⟨⟨g, hg⟩, ?_⟩
  funext x
  apply g.injective
  rw [diagonal_add_coords hm g hg]
  have hmt : m • t = t := by
    calc
      _ = ((m - 1) + 1) • t := by rw [Nat.sub_add_cancel hm.le]
      _ = t := by rw [succ_nsmul, ht, zero_add]
  change m • (h x + t) = h (D x) + t
  rw [smul_add, hmt, hD]

omit [IsTopologicalAddGroup X] in
lemma translatedLaw_injective (h : X ≃ₜ X) : Injective (translatedLaw h) := by
  intro t s he
  exact add_left_cancel (h.symm.injective (congrFun (congrFun he 0) 0))

variable [T2Space X] [PreconnectedSpace X]

/-- In any fixed coordinates conjugating D to multiplication by m, the only
freedom in the operation is a translation by an (m−1)-torsion point. -/
theorem translatedLaw_classify (hm : 1 < m)
    (hfin : ∀ n : ℕ, 0 < n → {x : X | n • x = 0}.Finite)
    (hd : ∀ y : X, ∃ s : ℕ → X, Tendsto s atTop (𝓝 y) ∧ ∀ k, (m ^ k : ℕ) • s k = 0)
    (h : X ≃ₜ X) (hD : ∀ x, h (D x) = m • h x)
    (g : X ≃ₜ X) (hg : ∀ x y, g (F x y) = g x + g y) (he : diagonal F m = D) :
    ∃ t : X, (m - 1) • t = 0 ∧ F = translatedLaw h t := by
  let u := g.symm.trans h
  have hc (z : X) : u (m • z) = m • u z := by
    obtain ⟨x, rfl⟩ := g.surjective z
    have hx := diagonal_add_coords hm g hg x
    rw [he] at hx
    rw [← hx, Homeomorph.trans_apply, Homeomorph.trans_apply,
      g.symm_apply_apply, g.symm_apply_apply, hD]
  refine ⟨-u 0, ?_, ?_⟩
  · have hzero : (m - 1) • u 0 = 0 := by
      apply (add_eq_right (b := u 0)).mp
      rw [← succ_nsmul, Nat.sub_add_cancel hm.le, ← hc, smul_zero]
    rw [smul_neg, hzero, neg_zero]
  · funext x y
    apply h.injective
    have hxy := affine_of_commuting_nsmul hm hfin hd u u.continuous hc (g x) (g y)
    rw [← hg, Homeomorph.trans_apply, Homeomorph.trans_apply, Homeomorph.trans_apply,
      g.symm_apply_apply, g.symm_apply_apply, g.symm_apply_apply] at hxy
    rw [translatedLaw, h.apply_symm_apply, ← sub_eq_add_neg]
    exact hxy


/-- Explicit bijection between binary laws in addition coordinates and torsion points. -/
def addLawsEquivTorsion (hm : 1 < m)
    (hfin : ∀ n : ℕ, 0 < n → {x : X | n • x = 0}.Finite)
    (hd : ∀ y : X, ∃ s : ℕ → X, Tendsto s atTop (𝓝 y) ∧ ∀ k, (m ^ k : ℕ) • s k = 0)
    (h : X ≃ₜ X) (hD : ∀ x, h (D x) = m • h x) :
    {F : X → X → X // (∃ g : X ≃ₜ X, ∀ x y, g (F x y) = g x + g y) ∧
      diagonal F m = D} ≃ {t : X // (m - 1) • t = 0} := by
  let law := fun t : {t : X // (m - 1) • t = 0} =>
    (⟨translatedLaw h t.val, translatedLaw_valid hm h hD t.val t.property⟩ :
      {F : X → X → X // (∃ g : X ≃ₜ X, ∀ x y, g (F x y) = g x + g y) ∧ diagonal F m = D})
  refine (Equiv.ofBijective law ⟨?_, ?_⟩).symm
  · intro t s he
    exact Subtype.ext (translatedLaw_injective h (congrArg Subtype.val he))
  · rintro ⟨G, ⟨g, hg⟩, he⟩
    obtain ⟨t, ht, rfl⟩ := translatedLaw_classify hm hfin hd h hD g hg he
    exact ⟨⟨t, ht⟩, rfl⟩

/-- For doubling, the translation ambiguity disappears. -/
theorem square_determines_add_law
    (hfin : ∀ n : ℕ, 0 < n → {x : X | n • x = 0}.Finite)
    (hd : ∀ y : X, ∃ s : ℕ → X, Tendsto s atTop (𝓝 y) ∧ ∀ k, (2 ^ k : ℕ) • s k = 0)
    {G : X → X → X}
    (hF : ∃ h : X ≃ₜ X, ∀ x y, h (F x y) = h x + h y)
    (hG : ∃ g : X ≃ₜ X, ∀ x y, g (G x y) = g x + g y)
    (he : ∀ x, F x x = G x x) : F = G := by
  obtain ⟨h, hh⟩ := hF
  obtain ⟨g, hg⟩ := hG
  have hD : ∀ x, h (diagonal F 2 x) = 2 • h x := diagonal_add_coords (by decide) h hh
  obtain ⟨t, ht, e⟩ := translatedLaw_classify (by decide) hfin hd h hD g hg
    (funext fun x => (he x).symm)
  have ht' : t = 0 := by simpa using ht
  rw [e, ht']
  funext x y
  rw [translatedLaw, add_zero, ← hh, h.symm_apply_apply]


/-- For a prescribed D, the exact missing input needed to count *all* continuous
solutions is the implication from the power law to addition in coordinates. -/
def powerLawsEquivAddLaws (hm : 1 < m)
    (hclass : ∀ F : X → X → X, Continuous (uncurry F) →
      (∀ x, F (diagonal F m x) = (F x)^[m]) → diagonal F m = D →
      ∃ g : X ≃ₜ X, ∀ x y, g (F x y) = g x + g y) :
    {F : X → X → X // Continuous (uncurry F) ∧
      (∀ x, F (diagonal F m x) = (F x)^[m]) ∧ diagonal F m = D} ≃
    {F : X → X → X // (∃ g : X ≃ₜ X, ∀ x y, g (F x y) = g x + g y) ∧
      diagonal F m = D} := by
  apply Equiv.subtypeEquivRight
  intro F
  constructor
  · exact fun ⟨hc, hp, he⟩ => ⟨hclass F hc hp he, he⟩
  · rintro ⟨⟨g, hg⟩, he⟩
    exact ⟨(conjugate_power_law hm g hg).1, (conjugate_power_law hm g hg).2, he⟩

omit [T2Space X] [PreconnectedSpace X] in
theorem power_exists_iff_conjugate (hm : 1 < m)
    (hclass : ∀ F : X → X → X, Continuous (uncurry F) →
      (∀ x, F (diagonal F m x) = (F x)^[m]) → diagonal F m = D →
      ∃ g : X ≃ₜ X, ∀ x y, g (F x y) = g x + g y) :
    (∃ F : X → X → X, Continuous (uncurry F) ∧
      (∀ x, F (diagonal F m x) = (F x)^[m]) ∧ diagonal F m = D) ↔
      ∃ h : X ≃ₜ X, ∀ x, h (D x) = m • h x := by
  constructor
  · rintro ⟨F, hc, hp, he⟩
    obtain ⟨g, hg⟩ := hclass F hc hp he
    exact ⟨g, he ▸ diagonal_add_coords hm g hg⟩
  · rintro ⟨h, hD⟩
    obtain ⟨⟨g, hg⟩, he⟩ := translatedLaw_valid hm h hD 0 (smul_zero _)
    exact ⟨translatedLaw h 0, (conjugate_power_law hm g hg).1,
      (conjugate_power_law hm g hg).2, he⟩

end Products

/-- The circle case of uniqueness from the diagonal. -/
theorem circle_square_unique {F G : UnitAddCircle → UnitAddCircle → UnitAddCircle}
    (hF : ∃ h : UnitAddCircle ≃ₜ UnitAddCircle, ∀ x y, h (F x y) = h x + h y)
    (hG : ∃ g : UnitAddCircle ≃ₜ UnitAddCircle, ∀ x y, g (G x y) = g x + g y)
    (he : ∀ x, F x x = G x x) : F = G :=
  square_determines_add_law (fun _ => AddCircle.finite_torsion 1)
    (circle_torsion_seq (by decide)) hF hG he

/-- For a circle diagonal conjugate to multiplication by m, there are exactly
m−1 laws conjugate to addition having that diagonal. -/
theorem circle_reconstruction_count {m : ℕ} (hm : 1 < m)
    {D : UnitAddCircle → UnitAddCircle} (h : UnitAddCircle ≃ₜ UnitAddCircle)
    (hD : ∀ x, h (D x) = m • h x) :
    Nat.card {F : UnitAddCircle → UnitAddCircle → UnitAddCircle //
      (∃ g : UnitAddCircle ≃ₜ UnitAddCircle, ∀ x y, g (F x y) = g x + g y) ∧
      diagonal F m = D} = m - 1 := by
  rw [Nat.card_congr (addLawsEquivTorsion hm (fun _ => AddCircle.finite_torsion 1)
    (circle_torsion_seq hm) h hD), Nat.card_congr (circleTorsionEquiv (Nat.sub_pos_of_lt hm)),
    Nat.card_zmod]

local notation "𝕋" => ι → UnitAddCircle

/-- The torus case of uniqueness from the diagonal. -/
theorem torus_square_unique [Finite ι] {F G : (𝕋) → (𝕋) → (𝕋)}
    (hF : ∃ h : (𝕋) ≃ₜ (𝕋), ∀ x y, h (F x y) = h x + h y)
    (hG : ∃ g : (𝕋) ≃ₜ (𝕋), ∀ x y, g (G x y) = g x + g y)
    (he : ∀ x, F x x = G x x) : F = G :=
  square_determines_add_law torus_torsion_finite (torus_torsion_seq (by decide)) hF hG he

/-- Exactly (m−1)^n distinct products in addition coordinates have the prescribed
diagonal on an n-dimensional torus, provided that diagonal is conjugate to [m]. -/
theorem torus_reconstruction_count [Finite ι] {m : ℕ} (hm : 1 < m)
    {D : (𝕋) → (𝕋)} (h : (𝕋) ≃ₜ (𝕋)) (hD : ∀ x, h (D x) = m • h x) :
    Nat.card {F : (𝕋) → (𝕋) → (𝕋) //
      (∃ g : (𝕋) ≃ₜ (𝕋), ∀ x y, g (F x y) = g x + g y) ∧ diagonal F m = D} =
      (m - 1) ^ Nat.card ι := by
  rw [Nat.card_congr (addLawsEquivTorsion hm torus_torsion_finite
    (torus_torsion_seq hm) h hD), Nat.card_congr (torusTorsionEquiv (ι := ι)
      (Nat.sub_pos_of_lt hm)), Nat.card_fun, Nat.card_zmod]


/-- Counting continuous solutions, conditional only on their classification
at the prescribed diagonal. This isolates the reconstruction step. -/
theorem torus_power_count [Finite ι] {m : ℕ} (hm : 1 < m)
    {D : (𝕋) → (𝕋)} (h : (𝕋) ≃ₜ (𝕋)) (hD : ∀ x, h (D x) = m • h x)
    (hclass : ∀ F : (𝕋) → (𝕋) → (𝕋), Continuous (uncurry F) →
      (∀ x, F (diagonal F m x) = (F x)^[m]) → diagonal F m = D →
      ∃ g : (𝕋) ≃ₜ (𝕋), ∀ x y, g (F x y) = g x + g y) :
    Nat.card {F : (𝕋) → (𝕋) → (𝕋) // Continuous (uncurry F) ∧
      (∀ x, F (diagonal F m x) = (F x)^[m]) ∧ diagonal F m = D} =
      (m - 1) ^ Nat.card ι := by
  rw [Nat.card_congr (powerLawsEquivAddLaws hm hclass)]
  exact torus_reconstruction_count hm h hD

theorem circle_power_count {m : ℕ} (hm : 1 < m)
    {D : UnitAddCircle → UnitAddCircle} (h : UnitAddCircle ≃ₜ UnitAddCircle)
    (hD : ∀ x, h (D x) = m • h x)
    (hclass : ∀ F : UnitAddCircle → UnitAddCircle → UnitAddCircle, Continuous (uncurry F) →
      (∀ x, F (diagonal F m x) = (F x)^[m]) → diagonal F m = D →
      ∃ g : UnitAddCircle ≃ₜ UnitAddCircle, ∀ x y, g (F x y) = g x + g y) :
    Nat.card {F : UnitAddCircle → UnitAddCircle → UnitAddCircle // Continuous (uncurry F) ∧
      (∀ x, F (diagonal F m x) = (F x)^[m]) ∧ diagonal F m = D} = m - 1 := by
  rw [Nat.card_congr (powerLawsEquivAddLaws hm hclass)]
  exact circle_reconstruction_count hm h hD

end TorusProof
