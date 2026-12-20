import Torus.Lift

/-!
# Detecting the winding numbers of a circle operation

Two independent tests force winding number one in both arguments. One test uses
the axes and inversion, the other uses the power law and the diagonal degree.
-/
noncomputable section
open Function
namespace TorusProof

local notation "T" => AddCircle (1 : ℝ)

/-- Shearing the inputs turns a right identity and designated right inverses
into two genuine identity relations for a new operation. -/
theorem circle_winding_of_inverse {F : T → T → T} (hF : Continuous (Function.uncurry F))
    (hzeror : ∀ x, F x 0 = x) (hinv : ∀ x, F x (-x) = 0) :
    ∃ L : ℝ → ℝ → ℝ, Continuous (Function.uncurry L) ∧
      (∀ u v : ℝ, (↑(L u v) : T) = F ↑u ↑v) ∧
      (∀ u v : ℝ, L (u+1) v = L u v + 1) ∧
      (∀ u v : ℝ, L u (v+1) = L u v + 1) := by
  let G : T → T → T := fun x y => F (x-y) y + y
  have hG : Continuous (uncurry G) :=
    (hF.comp ((continuous_fst.sub continuous_snd).prodMk continuous_snd)).add continuous_snd
  have hGl (y) : G 0 y = y := by
    have h := hinv (-y)
    rw [neg_neg] at h
    simp [G, h]
  have hGr (x) : G x 0 = x := by simp [G, hzeror]
  obtain ⟨M, hM, hproj, hp1, hp2, _⟩ := circle_winding_of_identity hG hGl hGr
  refine ⟨fun u v => M (u+v) v - v,
    (hM.comp ((continuous_fst.add continuous_snd).prodMk continuous_snd)).sub continuous_snd,
    ?_, ?_, ?_⟩
  · intro u v
    rw [AddCircle.coe_sub, hproj, AddCircle.coe_add]
    simp [G]
  · intro u v
    dsimp only
    rw [show u + 1 + v = u + v + 1 by linarith, hp1]
    linarith
  · intro u v
    dsimp only
    rw [← add_assoc, hp1, hp2]
    linarith

/-- Two lifts on a connected space differ by a constant integer. -/
theorem lifts_differ {X : Type} [TopologicalSpace X] [PreconnectedSpace X]
    {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g)
    (he : ∀ z, (f z : T) = (g z : T)) (x : X) :
    ∃ a : ℤ, ∀ z, f z = g z + a := by
  have h : ((f x - g x : ℝ) : T) = 0 := by rw [AddCircle.coe_sub, he, sub_self]
  obtain ⟨a, ha⟩ := (AddCircle.coe_eq_zero_iff 1).mp h
  rw [zsmul_eq_mul, mul_one] at ha
  have hz : ((a : ℝ) : T) = 0 := by rw [ha, h]
  refine ⟨a, congrFun (unitCircle_covering.eq_of_comp_eq hf
    (hg.add (continuous_const (y := (a : ℝ)))) ?_ x ?_)⟩
  · funext z
    change (f z : T) = ((g z + (a : ℝ) : ℝ) : T)
    rw [AddCircle.coe_add, hz, add_zero, he]
  · exact (sub_eq_iff_eq_add'.mp ha.symm)

/-- Arbitrary binary operations on the circle have integer winding numbers. -/
theorem circle_winding {F : T → T → T} (hF : Continuous (uncurry F)) :
    ∃ (L : ℝ → ℝ → ℝ) (a b : ℤ), Continuous (uncurry L) ∧
      (∀ u v : ℝ, (↑(L u v) : T) = F ↑u ↑v) ∧
      (∀ u v : ℝ, L (u+1) v = L u v + a) ∧
      (∀ u v : ℝ, L u (v+1) = L u v + b) := by
  let p : ℝ → T := (↑)
  have hp : Continuous p := AddCircle.continuous_mk' (1 : ℝ)
  let f : C(ℝ × ℝ, T) :=
    ⟨fun t => F (p t.1) (p t.2), hF.comp ((hp.comp continuous_fst).prodMk (hp.comp continuous_snd))⟩
  obtain ⟨r, _, hr⟩ := AddCircle.eq_coe_Ico (f (0,0))
  obtain ⟨l, ⟨_, he⟩, _⟩ := unitCircle_covering.existsUnique_continuousMap_lifts f (0,0) r hr
  have hproj (u v : ℝ) : p (l (u,v)) = F (p u) (p v) := congrFun he (u,v)
  have hp1 (u : ℝ) : p (u+1) = p u := AddCircle.coe_add_period _ _
  obtain ⟨a, ha⟩ := lifts_differ (f := fun t : ℝ × ℝ => l (t.1+1,t.2))
    (l.continuous.comp ((continuous_fst.add continuous_const).prodMk continuous_snd))
    l.continuous (by
      intro t
      change p (l (t.1+1,t.2)) = p (l (t.1,t.2))
      rw [hproj, hp1, hproj]) (0,0)
  obtain ⟨b, hb⟩ := lifts_differ (f := fun t : ℝ × ℝ => l (t.1,t.2+1))
    (l.continuous.comp (continuous_fst.prodMk (continuous_snd.add continuous_const)))
    l.continuous (by
      intro t
      change p (l (t.1,t.2+1)) = p (l (t.1,t.2))
      rw [hproj, hp1, hproj]) (0,0)
  exact ⟨fun u v => l (u,v), a, b, l.continuous, hproj,
    fun u v => ha (u,v), fun u v => hb (u,v)⟩

theorem shift_int {f : ℝ → ℝ} {a : ℤ} (h : ∀ x, f (x+1) = f x + a)
    (x : ℝ) (n : ℤ) : f (x+n) = f x + ↑(a*n) := by
  have hp : Periodic (fun t => f t - a*t) (1 : ℝ) := by
    intro t
    dsimp only
    rw [h]
    ring
  have he := hp.zsmul n x
  rw [zsmul_eq_mul, mul_one] at he
  push_cast
  linarith

theorem same_degree {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (he : ∀ z, (f z : T) = (g z : T)) {a b : ℤ}
    (ha : f 1 = f 0 + a) (hb : g 1 = g 0 + b) : a = b := by
  obtain ⟨c, hc⟩ := lifts_differ hf hg he 0
  have h : (a : ℝ) = b := by linarith [hc 1, hc 0]
  exact_mod_cast h

def diagDeg (a b : ℤ) : ℕ → ℤ
  | 0 => 1
  | n+1 => a + b * diagDeg a b n

private theorem diagDeg_telescopes (a b : ℤ) (k : ℕ) :
    (b-1) * (diagDeg a b k - 1) = (b^k - 1) * (a+b-1) := by
  induction k with
  | zero => simp [diagDeg]
  | succ k ih =>
    rw [diagDeg, pow_succ]
    calc
      _ = (b-1)*(a+b-1) + b*((b-1)*(diagDeg a b k - 1)) := by ring
      _ = _ := by rw [ih]; ring

private theorem diagDeg_unit (k : ℕ) : diagDeg 1 1 k = ↑(k+1 : ℕ) := by
  induction k with
  | zero => simp [diagDeg]
  | succ k ih =>
    rw [diagDeg, ih]
    push_cast
    ring

private theorem degree_rigid {a b : ℤ} {k : ℕ} (hk : 0 < k)
    (hpow : b^(k+1) = b) (hcomm : a * diagDeg a b k + b = a + b * diagDeg a b k)
    (hn : diagDeg a b k ≠ 0) (hu : diagDeg a b k ≠ 1) : a = 1 ∧ b = 1 := by
  have hab : a = b := by
    have h : (a-b) * (diagDeg a b k - 1) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hu))
  subst a
  have hb : b ≠ 0 := by
    intro hz
    subst b
    cases k with
    | zero => exact (lt_irrefl 0 hk)
    | succ n => simp [diagDeg] at hn
  have hp : b^k = 1 := mul_right_cancel₀ hb (by rw [← pow_succ, hpow, one_mul])
  have h := diagDeg_telescopes b b k
  rw [hp, sub_self, zero_mul] at h
  have he := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hu))
  exact ⟨he, he⟩

section Lifts
variable {F : T → T → T} {L : ℝ → ℝ → ℝ} {a b : ℤ}

theorem iter_proj (hproj : ∀ u v : ℝ, (↑(L u v) : T) = F ↑u ↑v)
    (u v : ℝ) (k : ℕ) : (↑((L u)^[k] v) : T) = (F ↑u)^[k] ↑v := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply', iterate_succ_apply', hproj, ih]

private theorem iter_shift (hb : ∀ u v : ℝ, L u (v+1) = L u v + b)
    (u v : ℝ) (k : ℕ) : (L u)^[k] (v+1) = (L u)^[k] v + ↑(b^k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply', iterate_succ_apply', ih, shift_int (hb u), pow_succ']

private theorem diag_shift (ha : ∀ u v : ℝ, L (u+1) v = L u v + a)
    (hb : ∀ u v : ℝ, L u (v+1) = L u v + b) (u : ℝ) (k : ℕ) :
    (L (u+1))^[k] (u+1) = (L u)^[k] u + ↑(diagDeg a b k) := by
  induction k with
  | zero => simp [diagDeg]
  | succ k ih =>
    rw [iterate_succ_apply', iterate_succ_apply', ih, ha, shift_int (hb u), diagDeg]
    push_cast
    ring

theorem diag_cont (hL : Continuous (uncurry L)) (k : ℕ) :
    Continuous (fun u : ℝ => (L u)^[k] u) := by
  induction k with
  | zero => exact continuous_id
  | succ k ih =>
    simp only [iterate_succ_apply']
    exact hL.comp (continuous_id.prodMk ih)

theorem winding_relations {k : ℕ}
    (hp : ∀ x y, F ((F x)^[k] x) y = (F x)^[k+1] y)
    (hL : Continuous (uncurry L)) (hproj : ∀ u v : ℝ, (↑(L u v) : T) = F ↑u ↑v)
    (ha : ∀ u v : ℝ, L (u+1) v = L u v + a)
    (hb : ∀ u v : ℝ, L u (v+1) = L u v + b) :
    b^(k+1) = b ∧ a * diagDeg a b k + b = a + b * diagDeg a b k := by
  let d := fun u : ℝ => (L u)^[k] u
  have hd : Continuous d := diag_cont hL k
  have ht : d 1 = d 0 + ↑(diagDeg a b k) := by simpa [d] using diag_shift ha hb 0 k
  have hu (u : ℝ) : Continuous (L u) := hL.comp (continuous_const.prodMk continuous_id)
  constructor
  · refine same_degree ((hu 0).iterate (k+1)) (hu (d 0)) ?_ ?_ ?_
    · intro z
      dsimp only [d]
      rw [hproj, iter_proj hproj, iter_proj hproj, hp]
    · simpa using iter_shift hb 0 0 (k+1)
    · simpa using hb (d 0) 0
  · refine same_degree (f := fun u => L (d u) u) (g := fun u => L u (d u))
      (hL.comp (hd.prodMk continuous_id)) (hL.comp (continuous_id.prodMk hd)) ?_ ?_ ?_
    · intro u
      dsimp only [d]
      rw [hproj, hproj, iter_proj hproj, hp, iterate_succ_apply']
    · rw [ht, shift_int (f := fun w => L w 1) (fun w => ha w 1)]
      have h0 : L (d 0) 1 = L (d 0) 0 + b := by simpa using hb (d 0) 0
      rw [h0]
      push_cast
      ring
    · rw [ht, shift_int (hb 1)]
      have h0 : L 1 (d 0) = L 0 (d 0) + a := by simpa using ha 0 (d 0)
      rw [h0]
      push_cast
      ring
end Lifts

/-- The iterated diagonal always admits a lift with a well-defined integral degree. -/
theorem circle_diagonal_lift {F : T → T → T} (hF : Continuous (uncurry F)) (k : ℕ) :
    ∃ (d : ℝ → ℝ) (e : ℤ), Continuous d ∧
      (∀ u : ℝ, (↑(d u) : T) = (F ↑u)^[k] ↑u) ∧ (∀ u, d (u+1) = d u + e) := by
  obtain ⟨L, a, b, hL, hproj, ha, hb⟩ := circle_winding hF
  exact ⟨fun u => (L u)^[k] u, diagDeg a b k, diag_cont hL k,
    fun u => iter_proj hproj u u k, fun u => diag_shift ha hb u k⟩

/-- The only possible circle diagonal degrees are 0, 1, and k+1.
The third case forces both input windings to be one. -/
theorem circle_degree_classification {F : T → T → T} {k : ℕ} (hk : 0 < k)
    (hF : Continuous (Function.uncurry F)) (hp : ∀ x y, F ((F x)^[k] x) y = (F x)^[k+1] y)
    {d : ℝ → ℝ} {e : ℤ} (hd : Continuous d)
    (hdproj : ∀ u : ℝ, (↑(d u) : T) = (F ↑u)^[k] ↑u)
    (hdshift : ∀ u, d (u+1) = d u + e) :
    e = 0 ∨ e = 1 ∨ (e = ↑(k+1 : ℕ) ∧
      ∃ L : ℝ → ℝ → ℝ, Continuous (Function.uncurry L) ∧
        (∀ u v : ℝ, (↑(L u v) : T) = F ↑u ↑v) ∧
        (∀ u v : ℝ, L (u+1) v = L u v + 1) ∧
        (∀ u v : ℝ, L u (v+1) = L u v + 1)) := by
  obtain ⟨L, a, b, hL, hproj, ha, hb⟩ := circle_winding hF
  have he : e = diagDeg a b k := by
    refine same_degree hd (diag_cont hL k) ?_ ?_ ?_
    · intro u
      exact (hdproj u).trans (iter_proj hproj u u k).symm
    · simpa using hdshift 0
    · simpa using diag_shift ha hb 0 k
  subst e
  by_cases hz : diagDeg a b k = 0
  · exact Or.inl hz
  by_cases hu : diagDeg a b k = 1
  · exact Or.inr (Or.inl hu)
  obtain ⟨hpow, hcomm⟩ := winding_relations hp hL hproj ha hb
  obtain ⟨rfl, rfl⟩ := degree_rigid hk hpow hcomm hz hu
  exact Or.inr (Or.inr ⟨diagDeg_unit k, L, hL, hproj, by simpa using ha, by simpa using hb⟩)

/-- Maximal diagonal degree, stated without a choice of lift for the binary operation. -/
theorem circle_winding_of_diagonal {F : T → T → T} {k : ℕ} (hk : 0 < k)
    (hF : Continuous (Function.uncurry F)) (hp : ∀ x y, F ((F x)^[k] x) y = (F x)^[k+1] y)
    {d : ℝ → ℝ} (hd : Continuous d) (hdproj : ∀ u : ℝ, (↑(d u) : T) = (F ↑u)^[k] ↑u)
    (hdshift : ∀ u, d (u+1) = d u + ↑(k+1 : ℕ)) :
    ∃ L : ℝ → ℝ → ℝ, Continuous (Function.uncurry L) ∧
      (∀ u v : ℝ, (↑(L u v) : T) = F ↑u ↑v) ∧
      (∀ u v : ℝ, L (u+1) v = L u v + 1) ∧
      (∀ u v : ℝ, L u (v+1) = L u v + 1) := by
  have hs : ∀ u, d (u+1) = d u + (↑(k+1 : ℕ) : ℤ) := by
    intro u
    rw [hdshift]
    push_cast
    rfl
  rcases circle_degree_classification hk hF hp hd hdproj hs with hz | hu | ⟨_, h⟩
  · omega
  · omega
  · exact h

end TorusProof
end
