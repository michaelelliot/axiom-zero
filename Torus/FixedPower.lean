import Torus.FixedPoint

/-!
# The exceptional row family for arbitrary exponents

Suppose a circle operation obeys the power law with exponent k+1. If one
row has no fixed point, either the input windings are both one or every
row has kth iterate equal to the identity. These cases are distinguished
by a single pair of points. Constant families of rotations show why
the distinction is necessary for k > 1.
-/
noncomputable section
open Function Filter Set Topology
namespace TorusProof
local notation "T" => AddCircle (1 : ℝ)

/-- A compact periodic family of increasing real maps containing its own
sparse powers must consist of identities. In fact, the orbit of v converges
by monotonicity and boundedness. The orbit of N u v converges to the same
point. A subsequential limit of the sparse powers is still injective. -/
private theorem periodic_family_identity {N : ℝ → ℝ → ℝ} {D : ℝ → ℝ} {m : ℕ}
    (hm : 2 ≤ m) (hN : Continuous (uncurry N)) (hi : ∀ u, StrictMono (N u))
    (hper : ∀ s t, N (s+1) t = N s t) (hp : ∀ s, N (D s) = (N s)^[m]) (u v : ℝ) :
    N u v = v := by
  let d := fun n : ℕ => D^[n] u - ⌊D^[n] u⌋
  have hmem (n : ℕ) : d n ∈ Icc (0 : ℝ) 1 := by
    dsimp only [d]
    exact ⟨by linarith [Int.floor_le (D^[n] u)], by linarith [Int.lt_floor_add_one (D^[n] u)]⟩
  have raw (n : ℕ) : N (D^[n] u) = (N u)^[m^n] := by
    induction n with
    | zero => simp
    | succ n ih => rw [iterate_succ_apply', hp, ih, pow_succ, iterate_mul]
  have sparse (w : ℝ) (n : ℕ) : N (d n) w = (N u)^[m^n] w := by
    have hp' : Periodic (fun s => N s w) (1 : ℝ) := fun s => hper s w
    have he := hp'.zsmul (-⌊D^[n] u⌋) (D^[n] u)
    rw [zsmul_eq_mul, mul_one, Int.cast_neg, ← sub_eq_add_neg] at he
    rw [← raw]
    exact he
  let t := fun n : ℕ => (N u)^[n] v
  have hc (w : ℝ) : Continuous (fun s => N s w) := hN.comp (continuous_id.prodMk continuous_const)
  have hcpt : IsCompact ((fun s => N s v) '' Icc (0 : ℝ) 1) := isCompact_Icc.image (hc v)
  have hmemb (n : ℕ) : t (m^n) ∈ (fun s => N s v) '' Icc (0 : ℝ) 1 :=
    ⟨d n, hmem n, sparse v n⟩
  have nle (n : ℕ) : n ≤ m^n := (Nat.lt_pow_self hm).le
  have hlim : ∃ z, Tendsto t atTop (𝓝 z) := by
    rcases le_total v (N u v) with hv | hv
    · have hmono : Monotone t := monotone_nat_of_le_succ (fun n => by
        dsimp only [t]
        rw [iterate_succ_apply (N u) n v]
        exact ((hi u).monotone.iterate n) hv)
      obtain ⟨r, hr⟩ := hcpt.bddAbove
      have bd : BddAbove (range t) := by
        refine ⟨r, ?_⟩
        rintro _ ⟨n, rfl⟩
        exact (hmono (nle n)).trans (hr (hmemb n))
      exact ⟨_, tendsto_atTop_ciSup hmono bd⟩
    · have hanti : Antitone t := antitone_nat_of_succ_le (fun n => by
        dsimp only [t]
        rw [iterate_succ_apply (N u) n v]
        exact ((hi u).monotone.iterate n) hv)
      obtain ⟨r, hr⟩ := hcpt.bddBelow
      have bd : BddBelow (range t) := by
        refine ⟨r, ?_⟩
        rintro _ ⟨n, rfl⟩
        exact (hr (hmemb n)).trans (hanti (nle n))
      exact ⟨_, tendsto_atTop_ciInf hanti bd⟩
  obtain ⟨z, ht⟩ := hlim
  obtain ⟨r, _, φ, hφ, htφ⟩ := isCompact_Icc.tendsto_subseq hmem
  have eq (w : ℝ) (hw : Tendsto (fun n : ℕ => (N u)^[n] w) atTop (𝓝 z)) : N r w = z := by
    have hu := ((hc w).tendsto r).comp htφ
    have ht' := hw.comp ((tendsto_pow_atTop_atTop_of_one_lt (show 1 < m by omega)).comp
      hφ.tendsto_atTop)
    simp only [comp_def, sparse] at hu ht'
    exact tendsto_nhds_unique hu ht'
  apply (hi r).injective
  refine (eq (N u v) ?_).trans (eq v ht).symm
  have ht' := ht.comp (tendsto_add_atTop_nat 1)
  simpa only [t, comp_def, iterate_succ_apply] using ht'

private theorem iterate_add_one {f : ℝ → ℝ} (h : ∀ x, f (x+1) = f x + 1) (k : ℕ) :
    ∀ x, f^[k] (x+1) = f^[k] x + 1 := by
  intro x
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply', iterate_succ_apply', ih, h]

private theorem shifted_iterate {f g : ℝ → ℝ} {c : ℤ}
    (hf : ∀ x, f (x+1) = f x + 1) (hg : ∀ x, g x = f x + c) (k : ℕ) (v : ℝ) :
    g^[k] v = f^[k] v + ↑((k : ℤ)*c) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : ∀ x, f (x+1) = f x + (↑(1 : ℤ) : ℝ) := by simpa using hf
    rw [iterate_succ_apply', iterate_succ_apply', hg, ih, shift_int h, one_mul]
    push_cast
    ring

private theorem iter_joint {L : ℝ → ℝ → ℝ} (hL : Continuous (uncurry L)) (k : ℕ) :
    Continuous (fun p : ℝ × ℝ => (L p.1)^[k] p.2) := by
  induction k with
  | zero => exact continuous_snd
  | succ k ih =>
    simp only [iterate_succ_apply']
    exact hL.comp (continuous_fst.prodMk ih)

/-- The correction must be applied to the kth iterate. Correcting the original
lift would require dividing an integer by k, which need not be integral. -/
private theorem finite_of_periodic_lift {k : ℕ} (hk : 0 < k)
    {F : T → T → T} (hp : ∀ x y, F ((F x)^[k] x) y = (F x)^[k+1] y)
    {L : ℝ → ℝ → ℝ} (hL : Continuous (uncurry L))
    (hproj : ∀ u v : ℝ, (↑(L u v) : T) = F ↑u ↑v)
    (ha : ∀ u v : ℝ, L (u+1) v = L u v)
    (hb : ∀ u v : ℝ, L u (v+1) = L u v + 1)
    (hi : ∀ u, StrictMono (L u)) : ∀ x y, (F x)^[k] y = y := by
  let D := fun s : ℝ => (L s)^[k] s
  obtain ⟨c, hc⟩ := lifts_differ (f := fun z : ℝ × ℝ => L (D z.1) z.2)
    (g := fun z => (L z.1)^[k+1] z.2)
    (hL.comp (((diag_cont hL k).comp continuous_fst).prodMk continuous_snd))
    (iter_joint hL (k+1)) (by
      intro z
      dsimp only [D]
      rw [hproj, iter_proj hproj, iter_proj hproj, hp]) (0,0)
  have he (s t : ℝ) : L (D s) t = (L s)^[k+1] t + c := hc (s,t)
  let N : ℝ → ℝ → ℝ := fun s t => (L s)^[k] t + c
  have hN : Continuous (uncurry N) := (iter_joint hL k).add continuous_const
  have hiN (s : ℝ) : StrictMono (N s) := by
    intro x y hxy
    exact add_lt_add_left ((hi s).iterate k hxy) _
  have hper (s t : ℝ) : N (s+1) t = N s t := by
    have hs : L (s+1) = L s := funext (ha s)
    dsimp [N]
    rw [hs]
  have hpN (s : ℝ) : N (D s) = (N s)^[k+1] := by
    funext t
    have h1 := shifted_iterate (iterate_add_one (hb s) (k+1)) (he s) k t
    have h2 := shifted_iterate (g := N s) (c := c) (iterate_add_one (hb s) k)
      (fun _ => rfl) (k+1) t
    rw [h2]
    change (L (D s))^[k] t + c = _
    rw [h1, ← iterate_mul, ← iterate_mul, Nat.mul_comm k (k+1)]
    push_cast
    ring
  intro x y
  obtain ⟨u, _, rfl⟩ := AddCircle.eq_coe_Ico x
  obtain ⟨v, _, rfl⟩ := AddCircle.eq_coe_Ico y
  have heq := periodic_family_identity (show 2 ≤ k+1 by omega) hN hiN hper hpN u v
  have hzero : ((c : ℝ) : T) = 0 :=
    (AddCircle.coe_eq_zero_iff 1).mpr ⟨c, by rw [zsmul_eq_mul, mul_one]⟩
  have ht := congrArg ((↑) : ℝ → T) heq
  change (((L u)^[k] v + c : ℝ) : T) = (v : T) at ht
  rwa [AddCircle.coe_add, hzero, add_zero, iter_proj hproj] at ht

private theorem diagDeg_eq (a : ℤ) (k : ℕ) : diagDeg a 1 k = k*a + 1 := by
  induction k with
  | zero => simp [diagDeg]
  | succ k ih =>
    rw [diagDeg, ih]
    push_cast
    ring

/-- A single fixed-point-free row forces a dichotomy for all exponents.
The first alternative is excluded when k = 1. -/
theorem circle_winding_or_finite_order {F : T → T → T} {k : ℕ} (hk : 0 < k)
    (hF : Continuous (uncurry F)) (hp : ∀ x y, F ((F x)^[k] x) y = (F x)^[k+1] y)
    {x : T} (hfree : ∀ y, F x y ≠ y) :
    (∀ s t, (F s)^[k] t = t) ∨
    ∃ L : ℝ → ℝ → ℝ, Continuous (uncurry L) ∧
      (∀ u v : ℝ, (↑(L u v) : T) = F ↑u ↑v) ∧
      (∀ u v : ℝ, L (u+1) v = L u v + 1) ∧
      (∀ u v : ℝ, L u (v+1) = L u v + 1) := by
  obtain ⟨L, a, b, hL, hproj, ha, hb⟩ := circle_winding hF
  obtain ⟨u, _, rfl⟩ := AddCircle.eq_coe_Ico x
  have hu : Continuous (L u) := hL.comp (continuous_const.prodMk continuous_id)
  have hb1 : b = 1 := by
    refine second_winding_one hu (by simpa using hb u 0) ?_
    intro v
    rw [hproj]
    exact hfree ↑v
  subst b
  have hb' : ∀ s t, L s (t+1) = L s t + 1 := by simpa using hb
  by_cases hz : a = 0
  · have hs := circleRows_surjective_of_winding hL hproj hb'
    have hi (s : T) : Injective (F s) :=
      rowInjective hF (show 2 ≤ k+1 by omega) (fun z => funext (hp z)) s (hs s)
    exact Or.inl (finite_of_periodic_lift hk hp hL hproj (by simpa [hz] using ha) hb'
      (circleRows_strictMono hL hproj hb' hi))
  · have he := (winding_relations hp hL hproj ha hb).2
    rw [diagDeg_eq] at he
    have hprod : (↑k : ℤ) * a * (a-1) = 0 := by linarith
    have hn : (↑k : ℤ) ≠ 0 := by omega
    have ho : a = 1 := sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left (mul_ne_zero hn hz))
    exact Or.inr ⟨L, hL, hproj, by simpa [ho] using ha, hb'⟩

/-- A fixed-point-free kth iterate is sufficient for the maximal winding case. -/
theorem circle_winding_of_fixed_power_free {F : T → T → T} {k : ℕ} (hk : 0 < k)
    (hF : Continuous (uncurry F)) (hp : ∀ x y, F ((F x)^[k] x) y = (F x)^[k+1] y)
    {x : T} (hfree : ∀ y, (F x)^[k] y ≠ y) :
    ∃ L : ℝ → ℝ → ℝ, Continuous (uncurry L) ∧
      (∀ u v : ℝ, (↑(L u v) : T) = F ↑u ↑v) ∧
      (∀ u v : ℝ, L (u+1) v = L u v + 1) ∧
      (∀ u v : ℝ, L u (v+1) = L u v + 1) := by
  have h (y : T) : F x y ≠ y := by
    intro hy
    apply hfree y
    exact Function.IsFixedPt.iterate hy k
  exact (circle_winding_or_finite_order hk hF hp h).resolve_left (fun he => hfree 0 (he x 0))

/-- For every k > 1 the constant family of rotations by 1/k satisfies the
power law and all rows are fixed-point-free, yet it is not associative. -/
theorem fixed_point_free_counterexample {k : ℕ} (hk : 1 < k) :
    ∃ F : T → T → T, Continuous (uncurry F) ∧
      (∀ x y, F ((F x)^[k] x) y = (F x)^[k+1] y) ∧
      (∀ x y, F x y ≠ y) ∧ (∀ x y, (F x)^[k] y = y) ∧
      ¬ (∀ x y z, F (F x y) z = F x (F y z)) := by
  let r := (1 : ℝ) / k
  let a : T := ↑r
  let F : T → T → T := fun _ y => y + a
  have hr : (1 : ℝ) < k := by exact_mod_cast hk
  have hr0 : 0 < (k : ℝ) := by linarith
  have hp : 0 < r := one_div_pos.mpr hr0
  have hlt : r < 1 := (div_lt_one hr0).mpr hr
  have ha : a ≠ 0 := by
    intro hz
    have hm : r ∈ Ico (0 : ℝ) 1 := ⟨hp.le, hlt⟩
    exact hp.ne' ((AddCircle.coe_eq_zero_iff_of_mem_Ico hm).mp hz)
  have hfree (x y : T) : F x y ≠ y :=
    fun h => ha (add_left_cancel (h.trans (add_zero y).symm))
  have hiter (x y : T) (n : ℕ) : (F x)^[n] y = y + n • a := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [iterate_succ_apply', ih, succ_nsmul]
      exact add_assoc _ _ _
  have hk0 : k • a = 0 := by
    change k • (r : T) = 0
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul]
    have ht : (k : ℝ) * r = 1 := by
      dsimp [r]
      rw [mul_div_cancel₀ _ hr0.ne']
    rw [ht, AddCircle.coe_period]
  have he (x y : T) : (F x)^[k] y = y := by rw [hiter x y k, hk0, add_zero]
  refine ⟨F, continuous_snd.add continuous_const, ?_, hfree, he, ?_⟩
  · intro x y
    rw [iterate_succ_apply', he x y]
  · intro h
    exact hfree 0 (F 0 0) (h 0 0 0).symm

end TorusProof
end
