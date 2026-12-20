import Torus.Iteration
import Mathlib.Topology.Algebra.Semigroup

/-!
# The diagonal orbit criterion under separate continuity

The row equation is used only along one forward orbit of the diagonal.
On that orbit both the points and their left translations commute.
Each equality extends to all points, one input at a time.
-/

open Function Set Topology
namespace TorusProof
variable {X : Type*} {F : X → X → X} {m : ℕ}

/-- Iteration along one orbit requires no hypotheses away from it. -/
theorem diagonal_orbit_powers (hm : 2 ≤ m) (a : X)
    (hp : ∀ j : ℕ, F (diagonal F m ((diagonal F m)^[j] a)) =
      (F ((diagonal F m)^[j] a))^[m]) (j : ℕ) :
    F ((diagonal F m)^[j] a) = (F a)^[m^j] ∧
      (diagonal F m)^[j] a = (F a)^[m^j - 1] a := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iterate_succ_apply']
    constructor
    · rw [hp, ih.1, pow_succ, iterate_mul]
    · change (F ((diagonal F m)^[j] a))^[m - 1] ((diagonal F m)^[j] a) = _
      rw [ih.1, ih.2, ← iterate_mul, ← iterate_add_apply, pow_succ, Nat.mul_sub, Nat.mul_one]
      have h : 0 < m^j := pow_pos (by omega) _
      have : m^j ≤ m^j*m := Nat.le_mul_of_pos_right _ (by omega)
      congr 2
      omega

variable [TopologicalSpace X] [T2Space X]

private lemma commute_of_separate {u : ℕ → X} (hd : DenseRange u) (B : X → X → X)
    (hl : ∀ x, Continuous (B x)) (hr : ∀ y, Continuous (fun x => B x y))
    (hc : ∀ i j, B (u i) (u j) = B (u j) (u i)) (x y : X) :
    B x y = B y x := by
  refine hd.induction_on x (p := fun z => B z y = B y z) (isClosed_eq (hr y) (hl y)) ?_
  intro i
  exact hd.induction_on y (p := fun z => B (u i) z = B z (u i))
    (isClosed_eq (hl (u i)) (hr (u i))) (hc i)

/-- On an arbitrary Hausdorff space, separate continuity and the row
power equation on just one dense diagonal orbit imply that the entire
operation is commutative and associative. -/
theorem dense_diagonal_separate (hm : 2 ≤ m)
    (hL : ∀ x, Continuous (F x)) (hR : ∀ y, Continuous (fun x => F x y))
    (a : X) (hp : ∀ j : ℕ, F (diagonal F m ((diagonal F m)^[j] a)) =
      (F ((diagonal F m)^[j] a))^[m])
    (hd : DenseRange fun j : ℕ => (diagonal F m)^[j] a) :
    (∀ x y, F x y = F y x) ∧ (∀ x y z, F (F x y) z = F x (F y z)) := by
  let u := fun j : ℕ => (diagonal F m)^[j] a
  have hrow (j : ℕ) : F (u j) = (F a)^[m^j] := (diagonal_orbit_powers hm a hp j).1
  have hpt (j : ℕ) : u j = (F a)^[m^j-1] a := (diagonal_orbit_powers hm a hp j).2
  have hc : ∀ x y, F x y = F y x := by
    apply commute_of_separate hd F hL hR
    intro i j
    change F (u i) (u j) = F (u j) (u i)
    rw [hrow, hrow, hpt, hpt, ← iterate_add_apply, ← iterate_add_apply]
    have hi : 0 < m^i := pow_pos (by omega) _
    have hj : 0 < m^j := pow_pos (by omega) _
    rw [show m^i + (m^j - 1) = m^j + (m^i - 1) by omega]
  have hperm (x y z : X) : F x (F y z) = F y (F x z) := by
    refine commute_of_separate hd (fun r s => F r (F s z))
      (fun r => (hL r).comp (hR z)) (fun s => hR (F s z)) ?_ x y
    intro i j
    change F (u i) (F (u j) z) = F (u j) (F (u i) z)
    rw [hrow, hrow, ← iterate_add_apply, ← iterate_add_apply, Nat.add_comm]
  refine ⟨hc, fun x y z => ?_⟩
  rw [hc (F x y), hperm, hc z y]


private lemma dense_tail {u : ℕ → X} (hd : DenseRange u)
    (hiso : ∀ x : X, ¬ IsOpen ({x} : Set X)) (k : ℕ) :
    DenseRange fun j : ℕ => u (k+j) := by
  induction k with
  | zero => simpa
  | succ k ih =>
    let S := closure (range (fun j : ℕ => u (k+1+j)))
    have hs : IsClosed S := isClosed_closure
    have hall (x : X) : x ∈ ({u k} : Set X) ∪ S := by
      refine ih.induction_on x (p := fun z => z ∈ ({u k} : Set X) ∪ S)
        (isClosed_singleton.union hs) ?_
      rintro (_ | j)
      · exact Or.inl rfl
      · exact Or.inr (subset_closure ⟨j, congrArg u (by omega : k+1+j = k+j.succ)⟩)
    intro x
    change x ∈ S
    by_contra h
    have hx : x = u k := (hall x).resolve_right h
    have he : Sᶜ = {u k} := by
      ext y
      exact ⟨fun hy => (hall y).resolve_right hy, fun hy =>
        (show y = u k from hy).symm ▸ (show u k ∈ Sᶜ from hx ▸ h)⟩
    exact hiso (u k) (he ▸ hs.isOpen_compl)

variable [CompactSpace X]

private lemma all_rows_surjective (hm : 2 ≤ m) (hF : Continuous (uncurry F))
    (a : X) (hp : ∀ j : ℕ, F (diagonal F m ((diagonal F m)^[j] a)) =
      (F ((diagonal F m)^[j] a))^[m])
    (hd : DenseRange fun j : ℕ => (diagonal F m)^[j] a)
    (hiso : ∀ x : X, ¬ IsOpen ({x} : Set X)) (x : X) : Surjective (F x) := by
  have hL : Continuous (F a) := hF.comp (continuous_const.prodMk continuous_id)
  have hseq : DenseRange fun k : ℕ => (F a)^[k] a := by
    apply hd.mono
    rintro _ ⟨j, rfl⟩
    exact ⟨m^j - 1, (diagonal_orbit_powers hm a hp j).2.symm⟩
  have hs : Surjective (F a) := by
    intro y
    refine (dense_tail hseq hiso 1).induction_on y (p := fun z => z ∈ range (F a))
      (isCompact_range hL).isClosed ?_
    intro j
    exact ⟨(F a)^[j] a, (iterate_add_apply (F a) 1 j a).symm⟩
  intro y
  have hc : IsClosed {z : X | ∃ w, F z w = y} := by
    have h := ((isClosed_eq hF (continuous_const (y := y))).isCompact.image
      continuous_fst).isClosed
    convert h using 1
    ext z
    simp
  refine hd.induction_on x (p := fun z => ∃ w, F z w = y) hc ?_
  intro j
  rw [(diagonal_orbit_powers hm a hp j).1]
  exact hs.iterate _ y

private lemma identity_and_inverse (hF : Continuous (uncurry F))
    (hc : ∀ x y, F x y = F y x) (ha : ∀ x y z, F (F x y) z = F x (F y z))
    (hs : ∀ x, Surjective (F x)) (a : X) :
    ∃ (e : X) (inv : X → X), Continuous inv ∧ (∀ x, F e x = x) ∧ (∀ x, F x (inv x) = e) := by
  obtain ⟨e, he⟩ := hs a a
  have hu (x : X) : F e x = x := by
    obtain ⟨w, rfl⟩ := hs a x
    rw [← ha, hc e, he]
  choose inv hi using fun x => hs x e
  have huniq (x y : X) (hxy : F x y = e) : inv x = y := by
    calc
      inv x = F (inv x) e := by rw [hc, hu]
      _ = F (inv x) (F x y) := by rw [hxy]
      _ = y := by rw [← ha, hc (inv x), hi, hu]
  refine ⟨e, inv, ?_, hu, hi⟩
  apply continuous_iff_isClosed.mpr
  intro s hs'
  have ht : IsClosed {p : X × X | F p.1 p.2 = e} := isClosed_eq hF continuous_const
  have h := (((isCompact_univ.prod hs'.isCompact).inter_right ht).image continuous_fst).isClosed
  convert h using 1
  ext x
  constructor
  · exact fun hx => ⟨(x, inv x), ⟨⟨mem_univ x, hx⟩, hi x⟩, rfl⟩
  · rintro ⟨⟨x,y⟩, ⟨⟨_, hy⟩, hxy⟩, rfl⟩
    change inv x ∈ s
    rw [huniq _ _ hxy]
    exact hy


/-- A clopen neighborhood of the identity contains the entire late part of
the dense diagonal orbit. A tube about the identity sends that clopen set
into itself, so a single visit to the tube suffices. -/
private lemma connected_of_orbit (hm : 2 ≤ m) (hF : Continuous (uncurry F))
    (a e : X) (hu : ∀ x, F e x = x) (hc : ∀ x y, F x y = F y x)
    (hp : ∀ j : ℕ, F (diagonal F m ((diagonal F m)^[j] a)) =
      (F ((diagonal F m)^[j] a))^[m])
    (hd : DenseRange fun j : ℕ => (diagonal F m)^[j] a)
    (hiso : ∀ x : X, ¬ IsOpen ({x} : Set X)) : ConnectedSpace X := by
  let u := fun j : ℕ => (diagonal F m)^[j] a
  have hfull (s : Set X) (hs : IsClopen s) (he : e ∈ s) : s = univ := by
    have ht : ({e} : Set X) ×ˢ s ⊆ uncurry F ⁻¹' s := by
      rintro ⟨x,y⟩ ⟨hx,hy⟩
      change F x y ∈ s
      rw [show x = e from hx, hu]
      exact hy
    obtain ⟨U,V,hU,_,heU,hsV,hUV⟩ := generalized_tube_lemma isCompact_singleton
      hs.isClosed.isCompact (hs.isOpen.preimage hF) ht
    obtain ⟨_, hx, k, rfl⟩ := dense_iff_inter_open.mp hd U hU ⟨e,heU (mem_singleton _)⟩
    have hstep (y : X) (hy : y ∈ s) : F (u k) y ∈ s := hUV (a := (u k, y)) ⟨hx, hsV hy⟩
    have hpows (j : ℕ) : (F (u k))^[j] e ∈ s := by
      induction j with
      | zero => exact he
      | succ j ih => rw [iterate_succ_apply']; exact hstep _ ih
    have htail (j : ℕ) : u (k+j) ∈ s := by
      have hku : F (u k) e = u k := by rw [hc, hu]
      have hpt (j : ℕ) : u j = (F a)^[m^j-1] a := (diagonal_orbit_powers hm a hp j).2
      have hrow : F (u k) = (F a)^[m^k] := (diagonal_orbit_powers hm a hp k).1
      have hj := hpows (m^j)
      have hpos : 0 < m^j := pow_pos (by omega) _
      have hk : 0 < m^k := pow_pos (by omega) _
      have hmk : m^k ≤ m^k*m^j := Nat.le_mul_of_pos_right _ hpos
      rw [show m^j = (m^j-1).succ by omega, iterate_succ_apply, hku, hrow, hpt,
        ← iterate_mul, ← iterate_add_apply, Nat.mul_sub, Nat.mul_one] at hj
      rw [hpt, pow_add, show m^k*m^j - 1 = m^k*m^j - m^k + (m^k - 1) by omega]
      exact hj
    exact eq_univ_of_forall fun x => (dense_tail hd hiso k).induction_on x
      (p := fun z => z ∈ s) hs.isClosed htail
  refine connectedSpace_iff_clopen.mpr ⟨⟨a⟩, fun s hs => ?_⟩
  by_cases he : e ∈ s
  · exact Or.inr (hfull s hs he)
  · left
    apply eq_empty_iff_forall_notMem.mpr
    intro x
    change x ∈ sᶜ
    rw [hfull sᶜ hs.compl he]
    exact mem_univ _

/-- Under joint continuity on a compact Hausdorff space without isolated
points, the same sparse hypothesis yields a connected abelian topological
group. The conclusion exhibits its identity and continuous inverse. -/
theorem dense_diagonal_compact (hm : 2 ≤ m) (hF : Continuous (uncurry F))
    (a : X) (hp : ∀ j : ℕ, F (diagonal F m ((diagonal F m)^[j] a)) =
      (F ((diagonal F m)^[j] a))^[m])
    (hd : DenseRange fun j : ℕ => (diagonal F m)^[j] a)
    (hiso : ∀ x : X, ¬ IsOpen ({x} : Set X)) :
    ConnectedSpace X ∧ (∀ x y, F x y = F y x) ∧
      (∀ x y z, F (F x y) z = F x (F y z)) ∧
      ∃ (e : X) (inv : X → X), Continuous inv ∧ (∀ x, F e x = x) ∧
        (∀ x, F x (inv x) = e) := by
  obtain ⟨hc, ha⟩ := dense_diagonal_separate hm
    (fun _ => hF.comp (continuous_const.prodMk continuous_id))
    (fun _ => hF.comp (continuous_id.prodMk continuous_const)) a hp hd
  have hs := all_rows_surjective hm hF a hp hd hiso
  obtain ⟨e, inv, hi, hu, hv⟩ := identity_and_inverse hF hc ha hs a
  exact ⟨connected_of_orbit hm hF a e hu hc hp hd hiso, hc, ha, e, inv, hi, hu, hv⟩


omit [CompactSpace X] in
/-- On a finite Hausdorff space a permutation cycle through the whole space
is possible only on a singleton. The injectivity assumption rules out transients. -/
theorem finite_diagonal_cycle [Finite X] (hm : 2 ≤ m)
    (a : X) (hp : ∀ j : ℕ, F (diagonal F m ((diagonal F m)^[j] a)) =
      (F ((diagonal F m)^[j] a))^[m])
    (hd : DenseRange fun j : ℕ => (diagonal F m)^[j] a)
    (hi : Injective (diagonal F m)) : Subsingleton X := by
  have ha := (dense_diagonal_separate hm (F := F) (fun _ => continuous_of_discreteTopology)
    (fun _ => continuous_of_discreteTopology) a hp hd).2
  let : Nonempty X := ⟨a⟩
  let : AddSemigroup X := { add := F, add_assoc := ha }
  obtain ⟨e, he⟩ := exists_idempotent_of_compact_t2_of_continuous_add_left
    (M := X) (fun _ => continuous_of_discreteTopology)
  have hfix : diagonal F m e = e := iterate_fixed (show F e e = e from he) _
  obtain ⟨j, hj⟩ := (Set.toFinite _).isClosed.closure_subset (hd e)
  have heq : a = e := hi.iterate j (hj.trans (iterate_fixed hfix j).symm)
  have hall (x : X) : x = e := by
    refine hd.induction_on x (p := fun y => y = e) isClosed_singleton ?_
    intro k
    rw [heq, iterate_fixed hfix]
  exact ⟨fun x y => (hall x).trans (hall y).symm⟩

end TorusProof
