import Torus.Reconstruction

/-!
# Reconstruction for a diagonal with a dense orbit

No degree or group-law classification is assumed. A dense forward orbit
for the diagonal forces commutativity and associativity. If the diagonal
is conjugate to multiplication by m on a finite-dimensional torus, all
solutions are explicit translates of the addition law in these coordinates.
-/

noncomputable section
open Function Topology Filter Set
namespace TorusProof

section Dense
variable {X : Type*} [TopologicalSpace X] [T2Space X]
  {m : ℕ} {F : X → X → X}

/-- A single dense diagonal orbit suffices for commutativity and associativity
on any Hausdorff space. Neither cancellation nor a unit is assumed. -/
theorem dense_diagonal_law (hm : 2 ≤ m) (hF : Continuous (uncurry F))
    (hp : ∀ x, F (diagonal F m x) = (F x)^[m])
    (a : X) (hd : DenseRange fun j : ℕ => (diagonal F m)^[j] a) :
    (∀ x y, F x y = F y x) ∧ (∀ x y z, F (F x y) z = F x (F y z)) := by
  let f := F a
  have hf : Continuous f := hF.comp (continuous_const.prodMk continuous_id)
  have horb : DenseRange fun k : ℕ => f^[k] a := by
    apply hd.mono
    rintro _ ⟨j, rfl⟩
    exact ⟨m^j - 1, (sparseInputs hm hp a j).symm⟩
  have hc (x y : X) (k : ℕ) : F x (f^[k] y) = f^[k] (F x y) := by
    refine hd.induction_on x (p := fun z => F z (f^[k] y) = f^[k] (F z y))
      (isClosed_eq (hF.comp (continuous_id.prodMk continuous_const))
        ((hf.iterate k).comp (hF.comp (continuous_id.prodMk continuous_const)))) ?_
    intro j
    rw [sparseRows hp]
    change f^[m^j] (f^[k] y) = f^[k] (f^[m^j] y)
    rw [← iterate_add_apply, ← iterate_add_apply, Nat.add_comm]
  have ha (x : X) : F x a = f x := by
    refine hd.induction_on x (p := fun z => F z a = f z)
      (isClosed_eq (hF.comp (continuous_id.prodMk continuous_const)) hf) ?_
    intro j
    rw [sparseRows hp, sparseInputs hm hp]
    change f^[m^j] a = f (f^[m^j - 1] a)
    have hpos : 0 < m ^ j := pow_pos (by omega) _
    rw [← iterate_succ_apply' f, show (m^j - 1).succ = m^j by omega]
  have hstep (x : X) (k : ℕ) : F x (f^[k] a) = f^[k+1] x := by
    rw [hc, ha, iterate_succ_apply]
  constructor
  · intro x y
    refine (horb.prodMap horb).induction_on (x, y)
      (p := fun z => F z.1 z.2 = F z.2 z.1)
      (isClosed_eq hF (hF.comp continuous_swap)) ?_
    rintro ⟨i, j⟩
    change F (f^[i] a) (f^[j] a) = F (f^[j] a) (f^[i] a)
    rw [hstep, hstep, ← iterate_add_apply, ← iterate_add_apply,
      show j + 1 + i = i + 1 + j by omega]
  · intro x y z
    refine horb.induction_on z (p := fun t => F (F x y) t = F x (F y t))
      (isClosed_eq (hF.comp (continuous_const.prodMk continuous_id))
        (hF.comp (continuous_const.prodMk (hF.comp (continuous_const.prodMk continuous_id))))) ?_
    intro k
    rw [hstep, hstep, hc]

omit [TopologicalSpace X] [T2Space X] in
lemma diagonal_distributes (hc : ∀ x y, F x y = F y x)
    (ha : ∀ x y z, F (F x y) z = F x (F y z)) (x y : X) :
    diagonal F m (F x y) = F (diagonal F m x) (diagonal F m y) := by
  have hshuffle (u v : X) : F (F x y) (F u v) = F (F x u) (F y v) := by
    rw [ha, ← ha y, hc y u, ha, ha]
  unfold diagonal
  generalize m - 1 = k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply', iterate_succ_apply', iterate_succ_apply', ih, hshuffle]

end Dense

section Coordinates
variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [PreconnectedSpace X] [T2Space X] {m : ℕ} {D : X → X} {F : X → X → X}

private lemma split_of_commuting (hm : 1 < m)
    (hfin : ∀ n : ℕ, 0 < n → {x : X | n • x = 0}.Finite)
    (hd : ∀ y : X, ∃ s : ℕ → X, Tendsto s atTop (𝓝 y) ∧ ∀ k, (m ^ k : ℕ) • s k = 0)
    (G : X → X → X) (hG : Continuous (uncurry G))
    (hc : ∀ x y, G (m • x) (m • y) = m • G x y) (x y : X) :
    G x y = G x 0 + G 0 y - G 0 0 := by
  have hf (n : ℕ) (hn : 0 < n) : {p : X × X | n • p = 0}.Finite := by
    refine ((hfin n hn).prod (hfin n hn)).subset ?_
    exact fun _ hp => ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩
  have ht (p : X × X) :
      ∃ s : ℕ → X × X, Tendsto s atTop (𝓝 p) ∧ ∀ k, (m ^ k : ℕ) • s k = 0 := by
    obtain ⟨a, ha, ha'⟩ := hd p.1
    obtain ⟨b, hb, hb'⟩ := hd p.2
    exact ⟨_, ha.prodMk_nhds hb, fun k => Prod.ext (ha' k) (hb' k)⟩
  let u := fun p : X × X => (G p.1 p.2, (0 : X))
  have hu : Continuous u := hG.prodMk continuous_const
  have he (p : X × X) : u (m • p) = m • u p := Prod.ext (hc _ _) (show (0 : X) = m • (0 : X) from (smul_zero m).symm)
  have hs := congrArg Prod.fst (affine_of_commuting_nsmul hm hf ht u hu he (x, 0) (0, y))
  change G (x + 0) (0 + y) = _ at hs
  rw [add_zero, zero_add] at hs
  exact hs

omit [TopologicalSpace X] [IsTopologicalAddGroup X] [T2Space X] [PreconnectedSpace X] in
/-- A commutative associative law with surjective product map and separated
variables in addition coordinates is addition up to a constant. -/
lemma translated_of_split (G : X → X → X)
    (hcomm : ∀ x y, G x y = G y x) (hassoc : ∀ x y z, G (G x y) z = G x (G y z))
    (hs : ∀ z, ∃ x y, G x y = z) (hsplit : ∀ x y, G x y = G x 0 + G 0 y - G 0 0)
    (x y : X) : G x y = x + y + G 0 0 := by
  have hdiff (u v : X) : G (G u v) 0 - G u v = G 0 (G v 0) - G 0 v := by
    rw [hassoc, hsplit u (G v 0), hsplit u v]
    abel
  have hconst (u v : X) : G (G u v) 0 - G u v = G (G 0 0) 0 - G 0 0 := by
    rw [hdiff u v, ← hdiff 0 v, hcomm 0 v, hdiff v 0, hdiff 0 0]
  have he (z : X) : G z 0 - z = G (G 0 0) 0 - G 0 0 := by
    obtain ⟨u, v, rfl⟩ := hs z
    exact hconst u v
  have hz (z : X) : G z 0 = z + G 0 0 := by
    apply sub_eq_iff_eq_add'.mp
    rw [he, ← he 0, sub_zero]
  rw [hsplit, hcomm 0 y, hz x, hz y]
  abel


/-- If D is conjugate to multiplication by m, the power equation already
forces addition in translated coordinates. This is independent of any
classification of operations with a prescribed degree. -/
theorem conjugate_diagonal_product (hm : 1 < m)
    (hfin : ∀ n : ℕ, 0 < n → {x : X | n • x = 0}.Finite)
    (ht : ∀ x y : X, ∃ s : ℕ → X, Tendsto s atTop (𝓝 x) ∧ ∀ k, (m ^ k : ℕ) • s k = y)
    (horb : ∃ a : X, DenseRange fun j : ℕ => (m^j : ℕ) • a)
    (h : X ≃ₜ X) (hD : ∀ x, h (D x) = m • h x)
    (hF : Continuous (uncurry F)) (hp : ∀ x, F (diagonal F m x) = (F x)^[m])
    (he : diagonal F m = D) :
    ∃ g : X ≃ₜ X, ∀ x y, g (F x y) = g x + g y := by
  subst D
  obtain ⟨a, ha⟩ := horb
  have hd : DenseRange fun j : ℕ => (diagonal F m)^[j] (h.symm a) := by
    have hij (j : ℕ) : (diagonal F m)^[j] (h.symm a) = h.symm ((m^j : ℕ) • a) := by
      induction j with
      | zero => simp
      | succ j ih =>
        apply h.injective
        rw [iterate_succ_apply', hD, ih, h.apply_symm_apply, h.apply_symm_apply,
          pow_succ', mul_smul]
    simp_rw [hij]
    exact h.symm.surjective.denseRange.comp ha h.symm.continuous
  obtain ⟨hc, hassoc⟩ := dense_diagonal_law hm hF hp (h.symm a) hd
  let G := fun x y : X => h (F (h.symm x) (h.symm y))
  have hG : Continuous (uncurry G) :=
    h.continuous.comp (hF.comp ((h.symm.continuous.comp continuous_fst).prodMk
      (h.symm.continuous.comp continuous_snd)))
  have hGc (x y : X) : G x y = G y x := congrArg h (hc _ _)
  have hGa (x y z : X) : G (G x y) z = G x (G y z) := by
    unfold G
    rw [h.symm_apply_apply, h.symm_apply_apply, hassoc]
  have hGs (z : X) : ∃ x y, G x y = z := by
    obtain ⟨s, _, hs⟩ := ht 0 z
    let w := h.symm (s 1)
    have hw : h (diagonal F m w) = z := by
      rw [hD, show h w = s 1 from h.apply_symm_apply _]
      simpa using hs 1
    refine ⟨h w, h ((F w)^[m-2] w), ?_⟩
    unfold G
    rw [h.symm_apply_apply, h.symm_apply_apply, ← iterate_succ_apply' (F w),
      show (m - 2).succ = m-1 by omega]
    exact hw
  have hGe (x y : X) : G (m • x) (m • y) = m • G x y := by
    obtain ⟨u, rfl⟩ := h.surjective x
    obtain ⟨v, rfl⟩ := h.surjective y
    unfold G
    rw [← hD, ← hD, h.symm_apply_apply, h.symm_apply_apply, h.symm_apply_apply,
      h.symm_apply_apply, ← diagonal_distributes hc hassoc, hD]
  have hsplit := split_of_commuting hm hfin (fun x => ht x 0) G hG hGe
  have hprod := translated_of_split G hGc hGa hGs hsplit
  refine ⟨h.trans (Homeomorph.addRight (G 0 0)), fun x y => ?_⟩
  have hx := hprod (h x) (h y)
  unfold G at hx
  rw [h.symm_apply_apply, h.symm_apply_apply] at hx
  change h (F x y) + G 0 0 = h x + G 0 0 + (h y + G 0 0)
  rw [hx]
  unfold G
  abel

end Coordinates

section Circle
local notation "C" => UnitAddCircle
variable {m : ℕ} {D : C → C}

theorem circle_conjugate_diagonal (hm : 2 ≤ m) (h : C ≃ₜ C)
    (hD : ∀ x, h (D x) = m • h x) (F : C → C → C)
    (hF : Continuous (uncurry F)) (hp : ∀ x, F (diagonal F m x) = (F x)^[m])
    (he : diagonal F m = D) :
    ∃ g : C ≃ₜ C, ∀ x y, g (F x y) = g x + g y :=
  conjugate_diagonal_product hm (fun _ => AddCircle.finite_torsion 1)
    (circle_target_seq hm) (circle_dense_orbits hm).nonempty h hD hF hp he

/-- Exact count of all continuous circle solutions with a prescribed
diagonal conjugate to multiplication by m. -/
theorem circle_exact_count (hm : 2 ≤ m) (h : C ≃ₜ C) (hD : ∀ x, h (D x) = m • h x) :
    Nat.card {F : C → C → C // Continuous (uncurry F) ∧
      (∀ x, F (diagonal F m x) = (F x)^[m]) ∧ diagonal F m = D} = m - 1 :=
  circle_power_count hm h hD (circle_conjugate_diagonal hm h hD)

/-- Explicit recovery from a squaring map conjugate to doubling. -/
theorem circle_square_formula (h : C ≃ₜ C) (F : C → C → C)
    (hF : Continuous (uncurry F)) (hp : ∀ x y, F (F x x) y = F x (F x y))
    (hD : ∀ x, h (F x x) = 2 • h x) (x y : C) :
    F x y = h.symm (h x + h y) := by
  have hd : ∀ x, h (diagonal F 2 x) = 2 • h x := hD
  have hclass := circle_conjugate_diagonal (by decide) h hd F hF
    (fun z => funext (hp z)) rfl
  obtain ⟨g, hg⟩ := hclass
  obtain ⟨t, ht, e⟩ := translatedLaw_classify (m := 2) (by decide)
    (fun _ => AddCircle.finite_torsion 1) (circle_torsion_seq (by decide)) h hd g hg rfl
  have hz : t = 0 := by simpa using ht
  rw [e, hz, translatedLaw, add_zero]

end Circle

section Torus
variable {ι : Type*} [Finite ι]
local notation "T" => ι → UnitAddCircle
variable {m : ℕ} {D : (ι → UnitAddCircle) → (ι → UnitAddCircle)}

theorem torus_conjugate_diagonal (hm : 2 ≤ m) (h : (T) ≃ₜ (T))
    (hD : ∀ x, h (D x) = m • h x) (F : (T) → (T) → (T))
    (hF : Continuous (uncurry F)) (hp : ∀ x, F (diagonal F m x) = (F x)^[m])
    (he : diagonal F m = D) :
    ∃ g : (T) ≃ₜ (T), ∀ x y, g (F x y) = g x + g y :=
  conjugate_diagonal_product hm torus_torsion_finite
    (torus_target_seq hm) (torus_dense_orbits hm).nonempty h hD hF hp he

/-- Exact count of all continuous torus solutions with a prescribed
diagonal conjugate to multiplication by m. No degree hypothesis or
classification of solutions is assumed. -/
theorem torus_exact_count (hm : 2 ≤ m) (h : (T) ≃ₜ (T)) (hD : ∀ x, h (D x) = m • h x) :
    Nat.card {F : (T) → (T) → (T) // Continuous (uncurry F) ∧
      (∀ x, F (diagonal F m x) = (F x)^[m]) ∧ diagonal F m = D} =
      (m - 1) ^ Nat.card ι :=
  torus_power_count hm h hD (torus_conjugate_diagonal hm h hD)

/-- Explicit recovery from a squaring map conjugate to doubling, in every
finite dimension. -/
theorem torus_square_formula (h : (T) ≃ₜ (T)) (F : (T) → (T) → (T))
    (hF : Continuous (uncurry F)) (hp : ∀ x y, F (F x x) y = F x (F x y))
    (hD : ∀ x, h (F x x) = 2 • h x) (x y : T) :
    F x y = h.symm (h x + h y) := by
  have hd : ∀ x, h (diagonal F 2 x) = 2 • h x := hD
  obtain ⟨g, hg⟩ := torus_conjugate_diagonal (m := 2) (by decide) h hd F hF
    (fun z => funext (hp z)) rfl
  obtain ⟨t, ht, e⟩ := translatedLaw_classify (m := 2) (by decide)
    torus_torsion_finite (torus_torsion_seq (by decide)) h hd g hg rfl
  have hz : t = 0 := by simpa using ht
  rw [e, hz, translatedLaw, add_zero]

end Torus
end TorusProof
