import Torus.Winding
import Torus.Iteration

/-!
# A fixed-point-free row forces both windings to be one

The first winding cannot vanish. If it did, a constant integer correction
to the lift would make the left alternative law hold exactly on the line.
Every row would have a bounded subsequence of iterates and hence a fixed point.
-/

noncomputable section
open Function Filter Set Topology
namespace TorusProof
local notation "T" => AddCircle (1 : ℝ)

/-- A real map with a bounded dyadic subsequence of an orbit has a fixed point.
Without a fixed point its full orbit would be monotone, hence convergent. -/
private theorem fixedPoint_of_bounded {f : ℝ → ℝ} (hf : Continuous f)
    {s : Set ℝ} (hs : IsCompact s) (hb : ∀ n : ℕ, f^[2^n] 0 ∈ s) :
    ∃ y, f y = y := by
  let t := fun n : ℕ => f^[n] 0
  have step (n) : t (n+1) = f (t n) := iterate_succ_apply' _ _ _
  have fixed {y : ℝ} (ht : Tendsto t atTop (𝓝 y)) : f y = y := by
    have ht' := ht.comp (tendsto_add_atTop_nat 1)
    have hu : Tendsto (fun n => f (t n)) atTop (𝓝 y) := by
      simpa only [Function.comp_def, step] using ht'
    exact tendsto_nhds_unique ((hf.tendsto y).comp ht) hu
  by_cases hup : ∀ z, z ≤ f z
  · have hm : Monotone t := monotone_nat_of_le_succ fun n => by rw [step]; exact hup _
    obtain ⟨r, hr⟩ := hs.bddAbove
    have bd : BddAbove (range t) := by
      refine ⟨r, ?_⟩
      rintro _ ⟨n, rfl⟩
      exact (hm (Nat.lt_two_pow_self (n := n)).le).trans (hr (hb n))
    exact ⟨_, fixed (tendsto_atTop_ciSup hm bd)⟩
  by_cases hdown : ∀ z, f z ≤ z
  · have hm : Antitone t := antitone_nat_of_succ_le fun n => by rw [step]; exact hdown _
    obtain ⟨r, hr⟩ := hs.bddBelow
    have bd : BddBelow (range t) := by
      refine ⟨r, ?_⟩
      rintro _ ⟨n, rfl⟩
      exact (hr (hb n)).trans (hm (Nat.lt_two_pow_self (n := n)).le)
    exact ⟨_, fixed (tendsto_atTop_ciInf hm bd)⟩
  push Not at hup hdown
  obtain ⟨x, hx⟩ := hup
  obtain ⟨y, hy⟩ := hdown
  exact intermediate_value_univ₂ hf continuous_id hx.le hy.le

theorem second_winding_one {f : ℝ → ℝ} {b : ℤ} (hf : Continuous f)
    (hb : f 1 = f 0 + b) (hfree : ∀ y : ℝ, (f y : T) ≠ (y : T)) : b = 1 := by
  let g : ℝ → ℝ := fun y => f y - y
  have hg : Continuous g := hf.sub continuous_id
  have h1 : g 1 = g 0 + b - 1 := by simp [g, hb]
  have hn (n : ℤ) : (n : ℝ) ∉ range g := by
    rintro ⟨y, hy⟩
    apply hfree y
    have hz : ((f y - y : ℝ) : T) = 0 := by
      exact (AddCircle.coe_eq_zero_iff 1).mpr ⟨n, by rw [zsmul_eq_mul, mul_one]; exact hy.symm⟩
    rw [AddCircle.coe_sub] at hz
    exact sub_eq_zero.mp hz
  have hlo := Int.floor_le (g 0)
  have hhi := Int.lt_floor_add_one (g 0)
  rcases lt_trichotomy b 1 with hb' | hb' | hb'
  · have hbr : (b : ℝ) ≤ 0 := by exact_mod_cast (show b ≤ 0 by omega)
    exact False.elim (hn ⌊g 0⌋ (intermediate_value_univ 1 0 hg ⟨by linarith, hlo⟩))
  · exact hb'
  · have hbr : (2 : ℝ) ≤ b := by exact_mod_cast (show 2 ≤ b by omega)
    apply False.elim (hn (⌊g 0⌋ + 1) ?_)
    apply intermediate_value_univ 0 1 hg
    push_cast
    exact ⟨hhi.le, by linarith⟩

private theorem periodic_first_fixed {N : ℝ → ℝ → ℝ} (hN : Continuous (uncurry N))
    (hp : ∀ u v, N (N u u) v = N u (N u v)) (hn : ∀ u v, N (u + 1) v = N u v)
    (u : ℝ) : ∃ v, N u v = v := by
  let f : ℝ → ℝ := fun w => N w 0
  have hf : Continuous f := hN.comp (continuous_id.prodMk continuous_const)
  have hc : IsCompact (f '' Icc (0 : ℝ) 1) := isCompact_Icc.image hf
  have hr (w : ℝ) : N w 0 ∈ f '' Icc (0 : ℝ) 1 := by
    refine ⟨w - ⌊w⌋, ⟨by linarith [Int.floor_le w], by linarith [Int.lt_floor_add_one w]⟩, ?_⟩
    have he : Periodic f (1 : ℝ) := fun z => hn z 0
    have he' := he.zsmul (-⌊w⌋) w
    rw [zsmul_eq_mul, mul_one, Int.cast_neg, ← sub_eq_add_neg] at he'
    exact he'
  have hd : ∀ w, N (diagonal N 2 w) = (N w)^[2] := fun w => funext (hp w)
  apply fixedPoint_of_bounded (f := N u) (hN.comp (continuous_const.prodMk continuous_id)) hc
  intro n
  rw [← sparseRows hd]
  exact hr _

private theorem first_winding_idempotent {L : ℝ → ℝ → ℝ} {a c : ℤ}
    (ha : ∀ u v, L (u+1) v = L u v + a) (hb : ∀ u v, L u (v+1) = L u v + 1)
    (hc : ∀ u v, L (L u u) v = L u (L u v) + c) : a = 0 ∨ a = 1 := by
  have hd : L 1 1 = L 0 0 + (↑(a+1 : ℤ) : ℝ) := by
    have h1 : L 1 1 = L 0 1 + a := by simpa using ha 0 1
    have h2 : L 0 1 = L 0 0 + 1 := by simpa using hb 0 0
    push_cast
    linarith
  have hl : L (L 1 1) 0 = L (L 0 0) 0 + ↑(a*(a+1)) := by
    rw [hd]
    exact shift_int (f := fun z => L z 0) (fun z => ha z 0) (L 0 0) (a+1)
  have hr : L 1 (L 1 0) = L 0 (L 0 0) + a + a := by
    have h1 : L 1 0 = L 0 0 + a := by simpa using ha 0 0
    have h2 : L 1 (L 0 0) = L 0 (L 0 0) + a := by simpa using ha 0 (L 0 0)
    have he : ∀ v, L 1 (v+1) = L 1 v + (↑(1 : ℤ) : ℝ) := by simpa using hb 1
    rw [h1, shift_int he, h2, one_mul]
  have he : (a : ℝ) * (a - 1) = 0 := by
    push_cast at hl
    linarith [hc 1 0, hc 0 0]
  have he' : a * (a-1) = 0 := by exact_mod_cast he
  exact (mul_eq_zero.mp he').imp_right sub_eq_zero.mp

/-- One row free of fixed points suffices. No identity element is assumed. -/
theorem circle_winding_of_fixed_point_free {F : T → T → T} (hF : Continuous (Function.uncurry F))
    (hp : ∀ x y, F (F x x) y = F x (F x y)) {x : T} (hfree : ∀ y, F x y ≠ y) :
    ∃ L : ℝ → ℝ → ℝ, Continuous (Function.uncurry L) ∧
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
  obtain ⟨c, hc⟩ := lifts_differ (f := fun z : ℝ × ℝ => L (L z.1 z.1) z.2)
    (g := fun z => L z.1 (L z.1 z.2))
    (hL.comp ((hL.comp (continuous_fst.prodMk continuous_fst)).prodMk continuous_snd))
    (hL.comp (continuous_fst.prodMk hL)) (by
      intro z
      rw [hproj, hproj, hproj, hproj, hp]) (0,0)
  have he (s t : ℝ) : L (L s s) t = L s (L s t) + c := hc (s,t)
  refine ⟨L, hL, hproj, ?_, hb'⟩
  rcases first_winding_idempotent ha hb' he with hz | ho
  · subst a
    let N : ℝ → ℝ → ℝ := fun s t => L s t + c
    have hN : Continuous (uncurry N) := hL.add continuous_const
    have hpow (s t : ℝ) : N (N s s) t = N s (N s t) := by
      dsimp only [N]
      have hsi : L (L s s + c) t = L (L s s) t + ↑((0 : ℤ)*c) :=
        shift_int (f := fun z => L z t) (fun z => ha z t) (L s s) c
      rw [hsi, zero_mul, Int.cast_zero, add_zero, he, shift_int (hb s), one_mul]
    have hs (s t : ℝ) : N (s+1) t = N s t := by simp [N, ha]
    obtain ⟨v, hv⟩ := periodic_first_fixed hN hpow hs u
    have hzero : ((c : ℝ) : T) = 0 :=
      (AddCircle.coe_eq_zero_iff 1).mpr ⟨c, by rw [zsmul_eq_mul, mul_one]⟩
    have ht := congrArg ((↑) : ℝ → T) hv
    change ((L u v + c : ℝ) : T) = (v : T) at ht
    rw [AddCircle.coe_add, hzero, add_zero, hproj] at ht
    exact False.elim (hfree ↑v ht)
  · simpa [ho] using ha

end TorusProof
end
