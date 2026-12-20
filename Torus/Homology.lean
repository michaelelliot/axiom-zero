import Torus.Lift
import Torus.Degree

/-!
# The winding matrices of a continuous torus operation

We construct the joint lift, compute its action on integer translations,
and deduce the determinant spectrum and maximal-degree rigidity of the
diagonal under the power identity. Degree here means the determinant of
the action on the integer lattice of the universal cover.
-/

noncomputable section
open Function Matrix Finset

namespace TorusProof.Winding

abbrev Tor (ι : Type) := ι → AddCircle (1 : ℝ)
abbrev V (ι : Type) := ι → ℝ
abbrev Z (ι : Type) := ι → ℤ

variable {ι : Type}

def proj (x : V ι) : Tor ι := fun i => ↑(x i)
def inc (a : Z ι) : V ι := fun i => ↑(a i)

theorem proj_continuous : Continuous (proj (ι := ι)) :=
  continuous_pi fun i => (AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_apply i)

theorem proj_add (x y : V ι) : proj (x+y) = proj x + proj y := by
  funext i
  exact AddCircle.coe_add _ _ _

theorem proj_sub (x y : V ι) : proj (x-y) = proj x - proj y := by
  funext i
  exact AddCircle.coe_sub _ _ _

@[simp] theorem proj_zero : proj (0 : V ι) = 0 := by
  funext i
  exact AddCircle.coe_zero _

@[simp] theorem proj_inc (a : Z ι) : proj (inc a) = 0 := by
  funext i
  apply (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr
  exact ⟨a i, by simp [inc, zsmul_eq_mul]⟩

theorem ker_proj {x : V ι} (h : proj x = 0) : ∃ a : Z ι, inc a = x := by
  have aux (i : ι) : ∃ n : ℤ, (n : ℝ) = x i := by
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp (congrFun h i)
    exact ⟨n, by simpa [zsmul_eq_mul] using hn⟩
  choose a ha using aux
  exact ⟨a, funext ha⟩

@[simp] theorem inc_zero : inc (0 : Z ι) = 0 := by
  funext i
  simp [inc]

theorem inc_add (a b : Z ι) : inc (a+b) = inc a + inc b := by
  funext i
  simp [inc]

theorem inc_injective : Injective (inc (ι := ι)) := by
  intro a b h
  funext i
  exact Int.cast_injective (α := ℝ) (congrFun h i)

/-- Two lifts differ by a constant. -/
theorem diff_const {X : Type} [TopologicalSpace X] [PreconnectedSpace X]
    {M N : X → V ι} (hM : Continuous M) (hN : Continuous N)
    (he : ∀ x, proj (M x) = proj (N x)) (s t : X) : M s - N s = M t - N t := by
  have hz (x : X) : proj (M x - N x) = 0 := by rw [proj_sub, he, sub_self]
  funext i
  let g : X → ℝ := fun x => (M x - N x) i
  have hc : Continuous g := (continuous_apply i).comp (hM.sub hN)
  have h : g = fun _ => g t := by
    refine unitCircle_covering.eq_of_comp_eq hc continuous_const ?_ t rfl
    funext x
    exact (congrFun (hz x) i).trans (congrFun (hz t) i).symm
  exact congrFun h s

variable {F : Tor ι → Tor ι → Tor ι}

/-- Lift the whole operation from its simply connected parameter space. -/
theorem joint_lift (hF : Continuous (uncurry F)) :
    ∃ L : V ι × V ι → V ι, Continuous L ∧ ∀ x y, proj (L (x,y)) = F (proj x) (proj y) := by
  have lift_one (i : ι) : ∃ l : V ι × V ι → ℝ, Continuous l ∧
      ∀ x y, (↑(l (x,y)) : AddCircle (1 : ℝ)) = F (proj x) (proj y) i := by
    let f : C(V ι × V ι, AddCircle (1 : ℝ)) :=
      ⟨fun t => F (proj t.1) (proj t.2) i, (continuous_apply i).comp
        (hF.comp (proj_continuous.prodMap proj_continuous))⟩
    obtain ⟨u, _, hu⟩ := AddCircle.eq_coe_Ico (f (0,0))
    obtain ⟨l, ⟨_, he⟩, _⟩ := unitCircle_covering.existsUnique_continuousMap_lifts f (0,0) u hu
    exact ⟨l, l.continuous, fun x y => congrFun he (x,y)⟩
  choose l hl hp using lift_one
  exact ⟨fun t i => l i t, continuous_pi hl, fun x y => funext fun i => hp i x y⟩

variable [Fintype ι]

/-- The matrices of a torus operation record its two actions on deck translations. -/
def Profile (F : Tor ι → Tor ι → Tor ι) (A B : Matrix ι ι ℤ) : Prop :=
  ∃ L : V ι × V ι → V ι, Continuous L ∧ (∀ x y, proj (L (x,y)) = F (proj x) (proj y)) ∧
    ∀ x y a b, L (x + inc a, y + inc b) = L (x,y) + inc (A *ᵥ a + B *ᵥ b)

variable [DecidableEq ι]

theorem profile_exists (hF : Continuous (uncurry F)) :
    ∃ A B, Profile F A B := by
  obtain ⟨L, hL, hproj⟩ := joint_lift hF
  have shift (a b : Z ι) : ∃ z : Z ι, ∀ x y, L (x + inc a, y + inc b) = L (x,y) + inc z := by
    let M : V ι × V ι → V ι := fun t => L (t.1 + inc a, t.2 + inc b)
    have hM : Continuous M :=
      hL.comp ((continuous_fst.add continuous_const).prodMk (continuous_snd.add continuous_const))
    have he (t : V ι × V ι) : proj (M t) = proj (L t) := by
      rcases t with ⟨x,y⟩
      simp only [M, hproj, proj_add, proj_inc, add_zero]
    obtain ⟨z, hz⟩ := ker_proj (x := M (0,0) - L (0,0)) (by rw [proj_sub, he, sub_self])
    refine ⟨z, fun x y => sub_eq_iff_eq_add'.mp ?_⟩
    exact (diff_const hM hL he (x,y) (0,0)).trans hz.symm
  choose δ hδ using shift
  have hδadd (a b c d : Z ι) : δ (a+c) (b+d) = δ a b + δ c d := by
    apply inc_injective
    apply add_left_cancel (a := L (0,0))
    calc
      _ = L (0 + inc (a+c), 0 + inc (b+d)) := (hδ (a+c) (b+d) 0 0).symm
      _ = L (0 + inc a + inc c, 0 + inc b + inc d) := by rw [inc_add, inc_add, add_assoc, add_assoc]
      _ = _ := by rw [hδ c d, hδ a b, inc_add, add_assoc]
  let G : Z ι →+ Z ι := AddMonoidHom.mk' (fun a => δ a 0)
    (fun a c => by simpa using hδadd a 0 c 0)
  let H : Z ι →+ Z ι := AddMonoidHom.mk' (fun b => δ 0 b)
    (fun b d => by simpa using hδadd 0 b 0 d)
  refine ⟨LinearMap.toMatrix' G.toIntLinearMap, LinearMap.toMatrix' H.toIntLinearMap,
    L, hL, hproj, fun x y a b => ?_⟩
  rw [hδ, LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec]
  have h : δ a b = δ a 0 + δ 0 b := by simpa using hδadd a 0 0 b
  rw [h]
  rfl

variable {A B C D P Q : Matrix ι ι ℤ} {G H : Tor ι → Tor ι → Tor ι}

/-- The matrices are independent of the lift. -/
theorem Profile.unique (h : Profile F A B) (k : Profile F C D) : A = C ∧ B = D := by
  obtain ⟨L, hL, hpL, htL⟩ := h
  obtain ⟨M, hM, hpM, htM⟩ := k
  have he (t : V ι × V ι) : proj (L t) = proj (M t) :=
    (hpL t.1 t.2).trans (hpM t.1 t.2).symm
  have hδ (a b : Z ι) : A *ᵥ a + B *ᵥ b = C *ᵥ a + D *ᵥ b := by
    have h := diff_const hL hM he (0 + inc a, 0 + inc b) (0,0)
    rw [htL, htM, add_sub_add_comm, add_eq_left, sub_eq_zero] at h
    exact inc_injective h
  constructor
  · apply Matrix.ext_of_mulVec_single
    intro i
    simpa only [mulVec_zero, add_zero] using hδ (Pi.single i 1) 0
  · apply Matrix.ext_of_mulVec_single
    intro i
    simpa only [mulVec_zero, zero_add] using hδ 0 (Pi.single i 1)

theorem profile_fst : Profile (fun x _ : Tor ι => x) 1 0 := by
  exact ⟨Prod.fst, continuous_fst, fun _ _ => rfl, fun _ _ _ _ => by simp⟩

theorem profile_snd : Profile (fun _ y : Tor ι => y) 0 1 := by
  exact ⟨Prod.snd, continuous_snd, fun _ _ => rfl, fun _ _ _ _ => by simp⟩

omit [DecidableEq ι] in
theorem Profile.comp (h : Profile F A B) (g : Profile G C D) (k : Profile H P Q) :
    Profile (fun x y => F (G x y) (H x y)) (A*C+B*P) (A*D+B*Q) := by
  obtain ⟨L, hL, hpL, htL⟩ := h
  obtain ⟨M, hM, hpM, htM⟩ := g
  obtain ⟨N, hN, hpN, htN⟩ := k
  refine ⟨fun t => L (M t, N t), hL.comp (hM.prodMk hN), fun x y => ?_, fun x y a b => ?_⟩
  · rw [hpL, hpM, hpN]
  · dsimp only
    rw [htM, htN, htL]
    simp only [mulVec_add, add_mulVec, mulVec_mulVec]
    rw [add_add_add_comm]

theorem Profile.iterate (h : Profile F A B) (m : ℕ) :
    Profile (fun x y => (F x)^[m] y) ((∑ i ∈ range m, B ^ i) * A) (B ^ m) := by
  induction m with
  | zero => simpa using (profile_snd (ι := ι))
  | succ m ih =>
    rw [geom_sum_succ, add_mul, one_mul, mul_assoc, add_comm _ A, pow_succ']
    simpa only [iterate_succ_apply', mul_one, mul_zero, zero_add] using h.comp profile_fst ih

def diagonal (m : ℕ) (F : Tor ι → Tor ι → Tor ι) : Tor ι → Tor ι :=
  fun x => (F x)^[m-1] x

theorem Profile.diagonal (h : Profile F A B) (m : ℕ) :
    Profile (fun x _ => Winding.diagonal m F x)
      ((∑ i ∈ range (m-1), B ^ i) * A + B ^ (m-1)) 0 := by
  simpa only [Winding.diagonal, mul_one, mul_zero, zero_add] using
    (h.iterate (m-1)).comp profile_fst profile_fst

/-- The power identity forces the two matrix equations needed in the degree lemma. -/
theorem Profile.equations (h : Profile F A B) (m : ℕ)
    (hp : ∀ x, F ((F x)^[m-1] x) = (F x)^[m]) :
    B ^ m = B ∧ A * ((∑ i ∈ range (m-1), B ^ i) * A + B ^ (m-1)) =
      (∑ i ∈ range m, B ^ i) * A := by
  have h1 := h.comp (h.diagonal m) profile_snd
  simp only [Winding.diagonal, hp, mul_zero, zero_add, add_zero, mul_one] at h1
  obtain ⟨hA, hB⟩ := h1.unique (h.iterate m)
  exact ⟨hB.symm, hA⟩

section Degree

omit [Fintype ι] [DecidableEq ι] in
theorem diagonal_continuous (hF : Continuous (uncurry F)) (m : ℕ) :
    Continuous (diagonal m F) := by
  have aux (k : ℕ) : Continuous (fun x => (F x)^[k] x) := by
    induction k with
    | zero => exact continuous_id
    | succ k ih =>
      simp only [iterate_succ_apply']
      exact hF.comp (continuous_id.prodMk ih)
  exact aux (m-1)

theorem selfmap_profile {d : Tor ι → Tor ι} (hd : Continuous d) :
    ∃ E, Profile (fun x _ => d x) E 0 := by
  have hc : Continuous (uncurry (fun x _ : Tor ι => d x)) := hd.comp continuous_fst
  obtain ⟨A, B, h⟩ := profile_exists hc
  exact ⟨A+B, by simpa only [mul_one, mul_zero, zero_add] using h.comp profile_fst profile_fst⟩

/-- Degree on tori via the determinant of the winding matrix. -/
def degree (d : Tor ι → Tor ι) (hd : Continuous d) : ℤ :=
  (selfmap_profile hd).choose.det

theorem degree_eq_det {d : Tor ι → Tor ι} (hd : Continuous d)
    (hE : Profile (fun x _ => d x) A 0) : degree d hd = A.det :=
  congrArg Matrix.det ((selfmap_profile hd).choose_spec.unique hE).1

variable {m : ℕ}

/-- The spectrum theorem with no hypotheses on lifted maps or matrices. -/
theorem diagonal_degree_spectrum (hF : Continuous (uncurry F))
    (hm : 2 ≤ m) (hp : ∀ x, F ((F x)^[m-1] x) = (F x)^[m]) :
    degree (diagonal m F) (diagonal_continuous hF m) = 0 ∨
      ∃ r ≤ Fintype.card ι, degree (diagonal m F) (diagonal_continuous hF m) = (m : ℤ) ^ r ∧
        (r = Fintype.card ι → Profile F 1 1) := by
  obtain ⟨A, B, h⟩ := profile_exists hF
  obtain ⟨hB, hA⟩ := h.equations m hp
  rw [degree_eq_det _ (h.diagonal m)]
  rcases degree_spectrum hm hB hA rfl with he | ⟨r, hr, he, hh⟩
  · exact .inl he
  refine .inr ⟨r, hr, he, fun hmax => ?_⟩
  obtain ⟨rfl, rfl⟩ := hh hmax
  exact h

theorem maximal_degree_profile (hF : Continuous (uncurry F))
    (hm : 2 ≤ m) (hp : ∀ x, F ((F x)^[m-1] x) = (F x)^[m])
    (hd : (m : ℤ) ^ (Fintype.card ι - 1) < degree (diagonal m F) (diagonal_continuous hF m)) :
    Profile F 1 1 := by
  obtain ⟨A, B, h⟩ := profile_exists hF
  obtain ⟨hB, hA⟩ := h.equations m hp
  rw [degree_eq_det _ (h.diagonal m)] at hd
  obtain ⟨rfl, rfl⟩ := maximal_degree_matrices hm hB hA rfl hd
  exact h

theorem maximal_degree_of_profile (hF : Continuous (uncurry F)) (hm : 2 ≤ m)
    (h : Profile F 1 1) : degree (diagonal m F) (diagonal_continuous hF m) =
      (m : ℤ) ^ Fintype.card ι := by
  rw [degree_eq_det _ (h.diagonal m)]
  have hE : (∑ i ∈ range (m-1), (1 : Matrix ι ι ℤ) ^ i) * 1 + 1 ^ (m-1) =
      (m : ℤ) • (1 : Matrix ι ι ℤ) := by
    have h' : m - 1 + 1 = m := by omega
    simp only [one_pow, mul_one, Finset.sum_const, card_range, Nat.cast_smul_eq_nsmul,
      ← succ_nsmul, h']
  rw [hE, det_smul, det_one, mul_one]

end Degree

section Topology

omit [Fintype ι] [DecidableEq ι]

private theorem circle_surj : Surjective ((↑) : ℝ → AddCircle (1 : ℝ)) := by
  intro x
  obtain ⟨u, _, hu⟩ := AddCircle.eq_coe_Ico x
  exact ⟨u, hu⟩

theorem proj_surjective : Surjective (proj (ι := ι)) :=
  Function.Surjective.piMap (f := fun _ : ι => ((↑) : ℝ → AddCircle (1 : ℝ)))
    fun _ => circle_surj

theorem proj_open : IsOpenMap (proj (ι := ι)) :=
  IsOpenMap.piMap (f := fun _ : ι => ((↑) : ℝ → AddCircle (1 : ℝ)))
    (fun _ => unitCircle_covering.isOpenMap) (Filter.Eventually.of_forall fun _ => circle_surj)

theorem proj_shift {x y : V ι} (he : proj x = proj y) : ∃ a : Z ι, x = y + inc a := by
  obtain ⟨a, ha⟩ := ker_proj (x := x-y) (by rw [proj_sub, he, sub_self])
  exact ⟨a, sub_eq_iff_eq_add'.mp ha.symm⟩

/-- A continuous periodic function factors continuously through the quotient. -/
theorem descend_periodic {Y : Type} [TopologicalSpace Y] {U : V ι × V ι → Y}
    (hU : Continuous U) (hh : ∀ x y a b, U (x + inc a, y + inc b) = U (x,y)) :
    ∃ u : Tor ι × Tor ι → Y, Continuous u ∧ ∀ x y, u (proj x, proj y) = U (x,y) := by
  obtain ⟨s, hs⟩ := (proj_surjective (ι := ι)).hasRightInverse
  let u : Tor ι × Tor ι → Y := fun t => U (s t.1, s t.2)
  have he (x y : V ι) : u (proj x, proj y) = U (x,y) := by
    obtain ⟨a, ha⟩ := proj_shift (hs (proj x))
    obtain ⟨b, hb⟩ := proj_shift (hs (proj y))
    dsimp only [u]
    rw [ha, hb, hh]
  have hq : Topology.IsQuotientMap (Prod.map (proj (ι := ι)) (proj (ι := ι))) :=
    (proj_open.prodMap proj_open).isQuotientMap (proj_continuous.prodMap proj_continuous)
      (proj_surjective.prodMap proj_surjective)
  refine ⟨u, hq.continuous_iff.mpr ?_, he⟩
  have h : u ∘ Prod.map proj proj = U := funext fun t => he t.1 t.2
  rwa [h]

end Topology

/-- Two identity matrices are equivalent to a real-valued displacement on the torus. -/
theorem profile_iff_displacement : Profile F 1 1 ↔
    ∃ u : Tor ι × Tor ι → V ι, Continuous u ∧ ∀ x y, proj (u (x,y)) = F x y - (x+y) := by
  constructor
  · rintro ⟨L, hL, hp, ht⟩
    let U : V ι × V ι → V ι := fun t => L t - (t.1 + t.2)
    have hc : Continuous U := hL.sub (continuous_fst.add continuous_snd)
    have hh (x y : V ι) (a b : Z ι) : U (x + inc a, y + inc b) = U (x,y) := by
      simp only [U, ht, one_mulVec, inc_add]
      rw [add_add_add_comm x, add_sub_add_right_eq_sub]
    obtain ⟨u, hu, he⟩ := descend_periodic hc hh
    refine ⟨u, hu, fun x y => ?_⟩
    obtain ⟨x, rfl⟩ := proj_surjective x
    obtain ⟨y, rfl⟩ := proj_surjective y
    simp only [he, U, proj_sub, hp, proj_add]
  · rintro ⟨u, hu, he⟩
    refine ⟨fun t => t.1 + t.2 + u (proj t.1, proj t.2),
      (continuous_fst.add continuous_snd).add (hu.comp (proj_continuous.prodMap proj_continuous)),
      fun x y => ?_, fun x y a b => ?_⟩
    · simp only [proj_add, he, add_sub_cancel]
    · simp only [proj_add, proj_inc, add_zero, one_mulVec, inc_add]
      rw [add_add_add_comm x, add_right_comm]

def torusAddition : C(Tor ι × Tor ι, Tor ι) := ⟨fun t => t.1 + t.2, continuous_fst.add continuous_snd⟩

/-- Characterization in terms of ordinary continuous homotopy to torus addition. -/
theorem profile_iff_homotopic (hF : Continuous (uncurry F)) :
    Profile F 1 1 ↔ ContinuousMap.Homotopic ⟨uncurry F, hF⟩ torusAddition := by
  rw [profile_iff_displacement]
  constructor
  · rintro ⟨u, hu, he⟩
    apply ContinuousMap.Homotopic.symm
    refine ⟨⟨⟨fun t => t.2.1 + t.2.2 + proj ((t.1.val : ℝ) • u t.2), ?_⟩, ?_, ?_⟩⟩
    · exact ((continuous_fst.comp continuous_snd).add (continuous_snd.comp continuous_snd)).add
        (proj_continuous.comp ((continuous_subtype_val.comp continuous_fst).smul
          (hu.comp continuous_snd)))
    · rintro ⟨x,y⟩
      change x + y + proj ((0 : ℝ) • u (x,y)) = x + y
      simp
    · rintro ⟨x,y⟩
      change x + y + proj ((1 : ℝ) • u (x,y)) = F x y
      rw [one_smul, he, add_sub_cancel]
  · intro h
    obtain ⟨H⟩ := h.symm
    have aux (i : ι) : ∃ f : Tor ι × Tor ι → ℝ, Continuous f ∧
        ∀ x y, (↑(f (x,y)) : AddCircle (1 : ℝ)) = (F x y - (x+y)) i := by
      let D : C(unitInterval × (Tor ι × Tor ι), AddCircle (1 : ℝ)) :=
        ⟨fun t => (H t - torusAddition t.2) i, (continuous_apply i).comp
          (H.continuous.sub (torusAddition.continuous.comp continuous_snd))⟩
      let z : C(Tor ι × Tor ι, ℝ) := ⟨fun _ => 0, continuous_const⟩
      have h0 (a : Tor ι × Tor ι) : D (0,a) = ↑(z a) := by
        change (H (0,a) - torusAddition a) i = (↑(0 : ℝ) : AddCircle (1 : ℝ))
        rw [H.apply_zero, sub_self, AddCircle.coe_zero]
        rfl
      let l := unitCircle_covering.liftHomotopy D z h0
      refine ⟨fun t => l (1,t), l.continuous.comp (continuous_const.prodMk continuous_id),
        fun x y => ?_⟩
      have h1 : (↑(l (1,(x,y))) : AddCircle (1 : ℝ)) = (H (1,(x,y)) - torusAddition (x,y)) i :=
        congrFun (unitCircle_covering.liftHomotopy_lifts D z h0) (1,(x,y))
      rw [H.apply_one] at h1
      exact h1
    choose u hu he using aux
    exact ⟨fun t i => u i t, continuous_pi hu, fun x y => funext fun i => he i x y⟩

omit [DecidableEq ι] in
theorem profile_const (c : Tor ι) : Profile (fun _ _ => c) 0 0 := by
  obtain ⟨v, hv⟩ := proj_surjective c
  exact ⟨fun _ => v, continuous_const, fun _ _ => hv, fun _ _ _ _ => by simp⟩

/-- A two-sided identity, at any point of the torus, fixes both winding matrices. -/
theorem profile_of_identity (hF : Continuous (uncurry F)) (e : Tor ι)
    (hl : ∀ y, F e y = y) (hr : ∀ x, F x e = x) : Profile F 1 1 := by
  obtain ⟨A, B, h⟩ := profile_exists hF
  have hA := h.comp profile_fst (profile_const e)
  have hB := h.comp (profile_const e) profile_snd
  simp only [hr, mul_one, mul_zero, add_zero] at hA
  simp only [hl, mul_one, mul_zero, zero_add] at hB
  have he := (hA.unique profile_fst).1
  have he' := (hB.unique profile_snd).2
  rwa [he, he'] at h

variable {m : ℕ} [Nonempty ι]

/-- The sharp degree threshold and its converse. -/
theorem threshold_iff_homotopic (hF : Continuous (uncurry F))
    (hm : 2 ≤ m) (hp : ∀ x, F ((F x)^[m-1] x) = (F x)^[m]) :
    (m : ℤ) ^ (Fintype.card ι - 1) < degree (diagonal m F) (diagonal_continuous hF m) ↔
      ContinuousMap.Homotopic ⟨uncurry F, hF⟩ torusAddition := by
  rw [← profile_iff_homotopic]
  refine ⟨maximal_degree_profile hF hm hp, fun h => ?_⟩
  rw [maximal_degree_of_profile hF hm h]
  have hcard := Fintype.card_pos (α := ι)
  exact pow_lt_pow_right₀ (by omega) (by omega)

theorem maximal_iff_homotopic (hF : Continuous (uncurry F))
    (hm : 2 ≤ m) (hp : ∀ x, F ((F x)^[m-1] x) = (F x)^[m]) :
    degree (diagonal m F) (diagonal_continuous hF m) = (m : ℤ) ^ Fintype.card ι ↔
      ContinuousMap.Homotopic ⟨uncurry F, hF⟩ torusAddition := by
  constructor
  · intro he
    apply (threshold_iff_homotopic hF hm hp).mp
    rw [he]
    have hcard := Fintype.card_pos (α := ι)
    exact pow_lt_pow_right₀ (by omega) (by omega)
  · exact fun h => maximal_degree_of_profile hF hm ((profile_iff_homotopic hF).mpr h)

end TorusProof.Winding
