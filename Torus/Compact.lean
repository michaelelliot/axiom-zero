import Torus.Periodic
import Torus.Digits
import Torus.DenseOrbit
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# From sparse powers to a single row with compact powers and bounded drift

For every finite-dimensional torus the general prime-power lemma gives a fixed
compact family of products containing all iterates of suitable periodic rows.
A subsequence converges to a row whose rotation vector has dense m-power orbit.
-/
noncomputable section
open Function Filter Topology Set

namespace TorusProof.Winding
variable {ι : Type} [Fintype ι]

omit [Fintype ι] in
/-- Approximate a real vector by grid points of mesh 1/p^k. -/
private theorem grid {p : ℕ} (hp : 1 < p) (α : V ι) :
    ∃ β : ℕ → V ι, Tendsto β atTop (𝓝 α) ∧
      ∀ k : ℕ, ∃ z : Z ι, (p^k : ℕ) • β k = inc z := by
  let r := fun k : ℕ => (p : ℝ)^k
  have hp' : 1 < (p : ℝ) := by exact_mod_cast hp
  have hr (k : ℕ) : 0 < r k := pow_pos (zero_lt_one.trans hp') k
  let β : ℕ → V ι := fun k i => (⌊α i * r k⌋ : ℝ) / r k
  refine ⟨β,tendsto_pi_nhds.mpr fun i => ?_,fun k => ⟨fun i => ⌊α i * r k⌋, ?_⟩⟩
  · have hpow : Tendsto (fun k => (r k)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt hp')
    have hsub : Tendsto (fun k => α i - (r k)⁻¹) atTop (𝓝 (α i)) := by
      simpa using (tendsto_const_nhds (x := α i)).sub hpow
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hsub tendsto_const_nhds ?_ ?_
    · intro k
      apply (le_div_iff₀ (hr k)).mpr
      rw [sub_mul, inv_mul_cancel₀ (hr k).ne']
      exact (sub_le_iff_le_add).mpr (Int.lt_floor_add_one _).le
    · intro k
      exact (div_le_iff₀ (hr k)).mpr (Int.floor_le _)
  · funext i
    change (p^k : ℕ) • (β k i) = _
    rw [nsmul_eq_mul, Nat.cast_pow]
    exact mul_div_cancel₀ _ (hr k).ne'

/-- Accumulate an error estimate along an orbit. -/
private theorem iterate_error {f : V ι → V ι} {w : V ι} {B : ℝ}
    (h : ∀ v, ‖f v - v - w‖ ≤ B) (k : ℕ) (v : V ι) :
    ‖f^[k] v - v - k • w‖ ≤ (k : ℝ) * B := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply', succ_nsmul, Nat.cast_succ, add_mul, one_mul]
    have he : f (f^[k] v) - v - (k • w + w) =
        (f^[k] v - v - k • w) + (f (f^[k] v) - f^[k] v - w) := by abel
    rw [he]
    exact (norm_add_le _ _).trans (add_le_add ih (h _))

private theorem average_error {f : V ι → V ι} {w β : V ι} {B : ℝ} {q : ℕ}
    (hq : 0 < q) (h : ∀ v, ‖f v - v - w‖ ≤ B)
    (he : ∀ v, f^[q] v = v + q • β) : ‖β - w‖ ≤ B := by
  have hh := iterate_error h q 0
  rw [he,zero_add,sub_zero,← smul_sub,← Nat.cast_smul_eq_nsmul ℝ,
      norm_smul, Real.norm_natCast] at hh
  exact (mul_le_mul_iff_right₀ (show 0 < (q : ℝ) by exact_mod_cast hq)).mp hh

omit [Fintype ι] in
private theorem repeat_translation {f : V ι → V ι} {β : V ι} {q : ℕ}
    (he : ∀ v, f^[q] v = v + q • β) (r : ℕ) (v : V ι) :
    (f^[r])^[q] v = v + q • (r • β) := by
  rw [← iterate_mul, Nat.mul_comm, iterate_mul, smul_comm q r]
  induction r with
  | zero => simp
  | succ r ih => rw [iterate_succ_apply', he, ih, succ_nsmul, add_assoc]

omit [Fintype ι] in
private theorem periodic_error {f : V ι → V ι} {β : V ι} {q r t : ℕ}
    (he : ∀ v, f^[q] v = v + q • β) (hr : r ≡ t [MOD q]) (v : V ι) :
    f^[r] v - r • β = f^[t] v - t • β := by
  have aux (k : ℕ) : f^[k] v - k • β = f^[k%q] v - (k%q) • β := by
    conv_lhs => rw [← Nat.div_add_mod k q, iterate_add_apply, Nat.mul_comm q,iterate_mul,
      repeat_translation he, add_smul, mul_smul, smul_comm (k/q) q]
    abel
  rw [aux r, aux t, show r % q = t % q from hr]

namespace Family
variable {L : Family ι} {F : Tor ι → Tor ι → Tor ι} {p m ℓ : ℕ}

private theorem drift_estimate {C : ℝ}
    (hb : ∀ x y, ‖L.row x y - y - x‖ ≤ C)
    (hD : ∀ u, L.row (TorusProof.diagonal L.row m u) = (L.row u)^[m])
    (hm : 2 ≤ m) (hp : Nat.Prime p) (ho : Odd p) (hc : ¬p ∣ m)
    (hl : padicValNat p (m^(p-1)-1) ≤ ℓ)
    {u β : V ι} (he : ∀ v, (L.row u)^[p^ℓ] v = v + (p^ℓ : ℕ) • β)
    (r : ℕ) (v : V ι) :
    ‖(L.row u)^[r] v - v - r • β‖ ≤ 2 * ((p^padicValNat p (m^(p-1)-1) : ℕ) : ℝ) * C := by
  obtain ⟨t,j,ht,hr⟩ := digits hm hp ho hc hl r
  let a := (TorusProof.diagonal L.row m)^[j] u
  let w := t • u + a
  let k := t + m^j
  let P := p^padicValNat p (m^(p-1)-1)
  have hc0 := (norm_nonneg _).trans (hb u v)
  have haux (x : V ι) : ‖(L.row u)^[k] x - x - w‖ ≤ (P:ℝ)*C := by
    unfold k w
    rw [iterate_add_apply, ← sparseRows hD]
    have hh : (L.row u)^[t] (L.row a x) - x - (t • u + a) =
        ((L.row u)^[t] (L.row a x) - L.row a x - t • u) + (L.row a x - x - a) := by abel
    rw [hh]
    refine (norm_add_le _ _).trans ((add_le_add (iterate_error (hb u) t _) (hb a x)).trans ?_)
    rw [← one_mul C, ← mul_assoc, mul_one, ← add_mul]
    have hhx : (t : ℝ) + 1 ≤ P := by exact_mod_cast (show t+1 ≤ P from ht)
    rw [one_mul]
    exact mul_le_mul_of_nonneg_right hhx hc0
  have hav := average_error (pow_pos hp.pos ℓ) haux (repeat_translation he k)
  rw [sub_right_comm, periodic_error he hr, sub_right_comm]
  have hsplit : (L.row u)^[k] v - v - k • β =
      ((L.row u)^[k] v - v - w) - (k • β - w) := by abel
  rw [hsplit, mul_assoc, two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (haux v) hav)

omit [Fintype ι] in
private theorem projected_period (hL : L.Projects F) {u : V ι} {z : Z ι} {q : ℕ}
    (he : ∀ v, (L.row u)^[q] v = v + inc z) :
    (F (proj u))^[q] = id := by
  funext x
  choose w hw using fun i => (show Surjective (fun t : ℝ => (t : UnitAddCircle)) from
    QuotientAddGroup.mk_surjective) (x i)
  have hp : proj w = x := funext hw
  rw [← hp, ← hL.iter, he, proj_add, proj_inc, add_zero, id_eq]

end Family

section CompactProducts
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    {F : X → X → X}

omit [T2Space X] [CompactSpace X] in
private theorem row_cont (hF : Continuous (uncurry F)) (t : ℕ) :
    Continuous (fun z : X × X => (F z.1)^[t] z.2) := by
  induction t with
  | zero => exact continuous_snd
  | succ t ih =>
    simp only [iterate_succ_apply']
    exact hF.comp (continuous_fst.prodMk ih)

omit [T2Space X] in
/-- A compact family of products of at most P rows. Only one of the factors
needs a separate parameter, since all the others are equal. -/
private theorem compact_products (hF : Continuous (uncurry F))
    (hbij : ∀ a, Bijective (F a)) (P : ℕ) :
    ∃ K : Set C(X,X), IsCompact K ∧ (∀ g ∈ K, Bijective g) ∧
      ∀ t : ℕ, t < P → ∀ a b : X, ∃ g ∈ K, ⇑g = (F a)^[t] ∘ F b := by
  let p : ℕ → (X × X) × X → X := fun t z => (F z.1.1)^[t] (F z.1.2 z.2)
  have hc (t : ℕ) : Continuous (p t) :=
    (row_cont hF t).comp ((continuous_fst.fst).prodMk
      (hF.comp (continuous_fst.snd.prodMk continuous_snd)))
  let G (t : Fin P) := (⟨p t.val, hc t.val⟩ : C((X × X) × X,X)).curry
  refine ⟨⋃ t, range (G t), isCompact_iUnion (fun t => isCompact_range (G t).continuous),
    ?_, fun t ht a b => ⟨G ⟨t,ht⟩ (a,b),mem_iUnion.mpr ⟨⟨t,ht⟩,⟨(a,b),rfl⟩⟩,rfl⟩⟩
  intro g hg
  obtain ⟨t, ⟨a,b⟩, rfl⟩ := mem_iUnion.mp hg
  exact ((hbij a).iterate t.val).comp (hbij b)

/-- The set of parameters having a continuous right inverse in the chosen compact
family is closed. This argument avoids any separate continuity theorem for inversion. -/
private theorem inverse_closed (hF : Continuous (uncurry F)) {K : Set C(X,X)}
    (hK : IsCompact K) (r : ℕ) :
    IsClosed {a : X | ∃ g ∈ K, ∀ y, (F a)^[r] (g y) = y} := by
  let S := {z : X × C(X,X) | ∀ y, (F z.1)^[r] (z.2 y) = y}
  have hS : IsClosed S := by
    unfold S
    rw [Set.ofPred_forall]
    apply isClosed_iInter
    intro y
    exact isClosed_eq ((row_cont hF r).comp
      (continuous_fst.prodMk ((continuous_eval_const y).comp continuous_snd))) continuous_const
  have h := (((isCompact_univ.prod hK).inter_right hS).image continuous_fst).isClosed
  convert h using 1
  ext a
  simp [S]


omit [CompactSpace X] in
private theorem power_closed (hF : Continuous (uncurry F)) {K : Set C(X,X)}
    (hK : IsCompact K) (r : ℕ) :
    IsClosed {a : X | ∃ g ∈ K, ⇑g = (F a)^[r]} := by
  let M : X → C(X,X) := (⟨_, row_cont hF r⟩ : C(X × X,X)).curry
  have hM : Continuous M := ContinuousMap.continuous _
  have he : {a : X | ∃ g ∈ K, ⇑g = (F a)^[r]} = M ⁻¹' K := by
    ext a
    constructor
    · rintro ⟨g,hg,he⟩
      have h : g = M a := DFunLike.ext' he
      change M a ∈ K
      rwa [← h]
    · exact fun h => ⟨M a,h,rfl⟩
  rw [he]
  exact hK.isClosed.preimage hM

/-- Powers of a limit of periodic rows and their inverses all lie in the same
compact family of homeomorphisms, viewed in the compact-open function space. -/
theorem compact_powers_of_periods {p m : ℕ}
    (hF : Continuous (uncurry F)) (hbij : ∀ a, Bijective (F a))
    (hD : ∀ x, F (TorusProof.diagonal F m x) = (F x)^[m])
    (hm : 2 ≤ m) (hp : Nat.Prime p) (ho : Odd p) (hc : ¬p ∣ m)
    {x : ℕ → X} {a : X} {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (hl : Tendsto x atTop (𝓝 a)) (he : ∀ k, (F (x k))^[p^(φ k)] = id) :
    ∃ K : Set C(X,X), IsCompact K ∧ (∀ g ∈ K, Bijective g) ∧
      ∀ r : ℕ, (∃ g ∈ K, ⇑g = (F a)^[r]) ∧
        (∃ g ∈ K, ∀ y, (F a)^[r] (g y) = y) := by
  let s := padicValNat p (m^(p-1)-1)
  obtain ⟨K,hK,hhome,hcomp⟩ := compact_products hF hbij (p^s)
  have hpos (k r : ℕ) (hk : s ≤ φ k) : ∃ g ∈ K, ⇑g = (F (x k))^[r] := by
    obtain ⟨t,j,ht,hj⟩ := digits_iterate hm hp ho hc hk (he k) r
    rw [hj, ← sparseRows hD]
    exact hcomp t ht _ _
  refine ⟨K,hK,hhome,fun r => ⟨(power_closed hF hK r).mem_of_tendsto hl ?_,
    (inverse_closed hF hK r).mem_of_tendsto hl ?_⟩⟩
  · exact (hφ.eventually (eventually_ge_atTop s)).mono fun k hk => hpos k r hk
  · filter_upwards [hφ.eventually (eventually_ge_atTop s)] with k hk
    let q := p^(φ k)
    obtain ⟨g,hg,hg'⟩ := hpos k (r * (q-1)) hk
    refine ⟨g,hg,fun y => ?_⟩
    have hq : 0 < q := pow_pos hp.pos _
    have hsum : r + r * (q-1) = q*r := by
      rw [add_comm, ← Nat.mul_succ, show (q-1).succ = q by omega, mul_comm]
    rw [hg', ← iterate_add_apply, hsum, iterate_mul, show (F (x k))^[q] = id from he k]
    exact iterate_fixed rfl _

end CompactProducts

namespace Family
variable {L : Family ι} {F : Tor ι → Tor ι → Tor ι} {m : ℕ}

theorem torus_row_bijective (hB : BallFixedPoint ι) (hL : L.Projects F)
    (hF : Continuous (uncurry F)) (hm : 2 ≤ m)
    (hD : ∀ x, F (TorusProof.diagonal F m x) = (F x)^[m]) (a : Tor ι) :
    Bijective (F a) := by
  have hs : Surjective (proj (ι := ι)) := by
    intro x
    choose w hw using fun i => (show Surjective (fun t : ℝ => (t : UnitAddCircle)) from
      QuotientAddGroup.mk_surjective) (x i)
    exact ⟨w,funext hw⟩
  have hsur : Surjective (F a) := by
    intro y
    obtain ⟨u,rfl⟩ := hs a
    obtain ⟨v,rfl⟩ := hs y
    obtain ⟨w,rfl⟩ := L.row_onto hB u v
    exact ⟨proj w,(hL u w).symm⟩
  exact ⟨rowInjective hF hm hD a hsur,hsur⟩

private theorem lift_bijective (hB : BallFixedPoint ι) (hL : L.Projects F)
    (hbij : ∀ a, Bijective (F a)) (u : V ι) : Bijective (L.row u) := by
  refine ⟨?_,L.row_onto hB u⟩
  intro x y he
  have hproj : proj x = proj y :=
    (hbij (proj u)).1 (by rw [← hL, ← hL, he])
  obtain ⟨a,ha⟩ := ker_proj (x := x-y) (by rw [proj_sub,hproj,sub_self])
  have hxy : x = y + inc a := sub_eq_iff_eq_add'.mp ha.symm
  have hshift : L.row u x = L.row u y + inc a := by
    rw [hxy]
    exact L.iter_deck u y a 1
  rw [he] at hshift
  have hz : inc a = 0 := add_left_cancel (hshift.symm.trans (add_zero _).symm)
  rwa [hz,add_zero] at hxy

/-- A full approximation lemma with positive and negative powers expressed separately.
The two external topological inputs enter through section 3 only. -/
theorem compact_drift (hB : BallFixedPoint ι) (hN : BoundedPeriodicity ι)
    (hL : L.Projects F) (hF : Continuous (uncurry F)) (hm : 2 ≤ m)
    (hD : ∀ x, F (TorusProof.diagonal F m x) = (F x)^[m]) :
    ∃ (u α : V ι) (f : V ι ≃ V ι) (B : ℝ) (K : Set C(Tor ι,Tor ι)),
      ⇑f = L.row u ∧ DenseRange (fun j : ℕ => proj ((m^j : ℕ) • α)) ∧
      IsCompact K ∧ (∀ g ∈ K, Bijective g) ∧
      (∀ r : ℕ, (∃ g ∈ K, ⇑g = (F (proj u))^[r]) ∧
        (∃ g ∈ K, ∀ y, (F (proj u))^[r] (g y) = y)) ∧
      (∀ (r : ℕ) (v : V ι), ‖(L.row u)^[r] v - v - r • α‖ ≤ B) ∧
      (∀ (r : ℕ) (v : V ι), ‖(f.symm)^[r] v - v + r • α‖ ≤ B) := by
  obtain ⟨α,hd⟩ := torus_dense_exp (ι := ι) m hm
  have hdense : DenseRange (fun j : ℕ => proj ((m^j : ℕ) • α)) := by
    change DenseRange (fun j : ℕ => fun i : ι => (↑((m^j : ℕ) • α i) : AddCircle (1:ℝ)))
    simpa only [nsmul_eq_mul] using hd
  obtain ⟨p,hp,ho,hc⟩ := digits_prime hm
  obtain ⟨β,hβ,hi⟩ := grid hp.one_lt α
  choose z hz using hi
  have hop (k : ℕ) : Nat.Coprime m (p^k) :=
    (hp.coprime_iff_not_dvd.mpr hc).symm.pow_right k
  choose x hx using fun k => L.periodic_drift hB hN hm hL hD (p^k) (pow_pos hp.pos _) (hop k) (z k)
  have hx' (k : ℕ) (v : V ι) :
      (L.row (x k))^[p^k] v = v + (p^k : ℕ) • β k := by rw [hz,hx]
  obtain ⟨B,hB'⟩ := L.displacement_bound
  have hb (u v : V ι) : ‖L.row u v - v - u‖ ≤ B := by
    rw [sub_sub, add_comm v]
    exact hB' _ _
  have hu : ∀ᶠ k in atTop, x k ∈ Metric.closedBall α (B+1) := by
    filter_upwards [Metric.tendsto_nhds.mp hβ 1 zero_lt_one] with k hk
    have h := average_error (pow_pos hp.pos k) (hb (x k)) (hx' k)
    apply Metric.mem_closedBall.mpr
    refine (dist_triangle _ (β k) _).trans (add_le_add ?_ hk.le)
    rwa [dist_comm,dist_eq_norm]
  obtain ⟨u,_,φ,hφ,hu⟩ := (isCompact_closedBall α (B+1)).tendsto_subseq' hu.frequently
  have hproj := (proj_continuous.tendsto u).comp hu
  have hbij := torus_row_bijective hB hL hF hm hD
  obtain ⟨K,hK,hhome,hpow⟩ := compact_powers_of_periods hF hbij hD hm hp ho hc
    hφ.tendsto_atTop hproj (fun k => projected_period hL (hx (φ k)))
  let C := 2 * ((p^padicValNat p (m^(p-1)-1) : ℕ) : ℝ) * B
  have hdv (r : ℕ) (v : V ι) : ‖(L.row u)^[r] v - v - r • α‖ ≤ C := by
    have ht : Tendsto (fun k => (L.row (x (φ k)))^[r] v) atTop (𝓝 ((L.row u)^[r] v)) :=
      ((L.iter_cont r).tendsto (u,v)).comp (hu.prodMk_nhds tendsto_const_nhds)
    have htβ := (hβ.comp hφ.tendsto_atTop).nsmul r
    refine le_of_tendsto (((ht.sub (tendsto_const_nhds (x := v))).sub htβ).norm) ?_
    filter_upwards [hφ.tendsto_atTop.eventually
      (eventually_ge_atTop (padicValNat p (m^(p-1)-1)))] with k hk
    exact drift_estimate hb (L.exact_power hB hm hL hD) hm hp ho hc hk (hx' (φ k)) r v
  let f := Equiv.ofBijective (L.row u) (lift_bijective hB hL hbij u)
  refine ⟨u,α,f,C,K,rfl,hdense,hK,hhome,hpow,hdv,fun r v => ?_⟩
  have hinv : LeftInverse f f.symm := f.apply_symm_apply
  have h := hdv r (f.symm^[r] v)
  have hi' : (L.row u)^[r] (f.symm^[r] v) = v := hinv.iterate r v
  rw [hi', ← norm_neg] at h
  convert h using 2
  abel

end Family
end TorusProof.Winding
