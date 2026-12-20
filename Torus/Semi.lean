import Torus.Periodic
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.ContinuousMap.Compact

/-!
# A semiconjugacy from bounded deviations and equicontinuity

Take the limsup in each coordinate of the iterates with their linear
drift subtracted. A shift in the sequence index does not affect the limsup.
The common modulus of continuity passes to the limsup by comparison.
-/

noncomputable section
open Function Filter Set Topology
namespace TorusProof.Winding
variable {ι : Type} [Fintype ι]

/-- Equicontinuity of all nonnegative iterates in the covering space. -/
def EquicontinuousIterates (f : V ι → V ι) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ (n : ℕ) (v w : V ι),
    dist v w < δ → dist (f^[n] v) (f^[n] w) < ε

/-- A bounded-deviation map with equicontinuous powers admits an
integer-equivariant semiconjugacy to addition by its drift vector.
Equicontinuity includes continuity of f by taking n = 1. -/
theorem semiconj_of_bounded_drift {f : V ι → V ι} {α : V ι} {B : ℝ}
    (hs : ∀ v a, f (v + inc a) = f v + inc a)
    (he : EquicontinuousIterates f)
    (hb : ∀ (n : ℕ) (v : V ι), ‖f^[n] v - v - n • α‖ ≤ B) :
    ∃ H : V ι → V ι, Continuous H ∧ (∀ v a, H (v + inc a) = H v + inc a) ∧
      (∀ v, H (f v) = H v + α) := by
  let q : V ι → ι → ℕ → ℝ := fun v i n => (f^[n] v - n • α) i
  let H : V ι → V ι := fun v i => limsup (q v i) atTop
  have hbd (v : V ι) (i : ι) (n : ℕ) :
      v i - B ≤ q v i n ∧ q v i n ≤ v i + B := by
    have h := (norm_le_pi_norm _ i).trans (hb n v)
    rw [Real.norm_eq_abs, abs_le] at h
    simp only [q, Pi.sub_apply] at h ⊢
    constructor <;> linarith
  have hu (v : V ι) (i : ι) : atTop.IsBoundedUnder (· ≤ ·) (q v i) :=
    ⟨v i + B, eventually_map.mpr (Eventually.of_forall (fun n => (hbd v i n).2))⟩
  have hl (v : V ι) (i : ι) : atTop.IsCoboundedUnder (· ≤ ·) (q v i) :=
    isCoboundedUnder_le_of_le _ (fun n => (hbd v i n).1)
  have hadd (v : V ι) (i : ι) (r : ℝ) :
      limsup (fun n => q v i n + r) atTop = H v i + r :=
    limsup_add_const atTop (q v i) r (hu v i) (hl v i)
  have hcmp (v w : V ι) (i : ι) (r : ℝ)
      (h : ∀ n : ℕ, dist (f^[n] v) (f^[n] w) < r) : H v i ≤ H w i + r := by
    rw [← hadd]
    refine limsup_le_limsup ?_ (hl v i) ?_
    · apply Eventually.of_forall
      intro n
      have h' := (dist_le_pi_dist _ _ i).trans (h n).le
      rw [Real.dist_eq, abs_le] at h'
      simp only [q, Pi.sub_apply]
      linarith
    · exact ⟨w i + B + r, eventually_map.mpr (Eventually.of_forall (fun n => add_le_add_left (hbd w i n).2 r))⟩
  refine ⟨H, ?_, ?_, ?_⟩
  · apply UniformContinuous.continuous
    apply Metric.uniformContinuous_iff.mpr
    intro ε hε
    obtain ⟨δ, hδ, h⟩ := he (ε / 2) (half_pos hε)
    refine ⟨δ, hδ, fun v w hvw => lt_of_le_of_lt ?_ (half_lt_self hε)⟩
    apply (dist_pi_le_iff (half_pos hε).le).mpr
    intro i
    have h1 := hcmp v w i _ (fun n => h n v w hvw)
    have h2 := hcmp w v i _ (fun n => h n w v (by rwa [dist_comm]))
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith
  · intro v a
    funext i
    have hiter (n : ℕ) : f^[n] (v + inc a) = f^[n] v + inc a := by
      induction n with
      | zero => rfl
      | succ n ih => rw [iterate_succ_apply', iterate_succ_apply', ih, hs]
    have heq : q (v + inc a) i = fun n => q v i n + inc a i := by
      funext n
      simp only [q, hiter, Pi.sub_apply, Pi.add_apply]
      linarith
    change limsup (q (v + inc a) i) atTop = H v i + inc a i
    rw [heq, hadd]
  · intro v
    funext i
    have heq : q (f v) i = fun n => q v i (n+1) + α i := by
      funext n
      simp only [q, iterate_succ_apply, succ_nsmul, Pi.sub_apply, Pi.add_apply]
      linarith
    change limsup (q (f v) i) atTop = H v i + α i
    rw [heq]
    exact (limsup_nat_add (fun n => q v i n + α i) 1).trans (hadd v i (α i))

/-- The projection is an isometry at distances at most half a period. -/
theorem dist_proj_of_small {u v : V ι} (h : dist u v ≤ 1/2) :
    dist (proj u) (proj v) = dist u v := by
  have he (i : ι) : dist (proj u i) (proj v i) = dist (u i) (v i) := by
    have hi := (dist_le_pi_dist u v i).trans h
    rw [Real.dist_eq] at hi
    change dist ((u i : ℝ) : AddCircle (1 : ℝ)) (v i : AddCircle (1 : ℝ)) = _
    rw [dist_eq_norm, Real.dist_eq, ← AddCircle.coe_sub]
    exact (AddCircle.norm_coe_eq_abs_iff _ one_ne_zero).mpr (by simpa using hi)
  apply le_antisymm
  · refine (dist_pi_le_iff dist_nonneg).mpr (fun i => ?_)
    rw [he]
    exact dist_le_pi_dist _ _ i
  · refine (dist_pi_le_iff dist_nonneg).mpr (fun i => ?_)
    rw [← he]
    exact dist_le_pi_dist _ _ i

/-- Compact containment of the iterates downstairs gives a common modulus of
continuity upstairs. If any lifted pair crossed a small radius, connectedness
of the input ball would give a pair exactly at that radius. -/
theorem equicontinuous_of_compact_lifts {f : V ι → V ι} (hf : Continuous f)
    {K : Set C(Tor ι, Tor ι)} (hK : IsCompact K)
    (hpow : ∀ n : ℕ, ∃ g ∈ K, ∀ u, g (proj u) = proj (f^[n] u)) :
    EquicontinuousIterates f := by
  intro ε hε
  let r := min ε (1 / 2)
  have hr : 0 < r := lt_min hε (half_pos zero_lt_one)
  let eval : C(Tor ι, Tor ι) × Tor ι → Tor ι := fun z => z.1 z.2
  have hc : Continuous eval := continuous_eval
  have huc := (hK.prod (isCompact_univ (X := Tor ι))).uniformContinuousOn_of_continuous
    hc.continuousOn
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.mp huc r hr
  let d := min δ (1 / 2)
  have hd : 0 < d := lt_min hδ (half_pos zero_lt_one)
  refine ⟨d, hd, ?_⟩
  intro n u v huv
  obtain ⟨g, hg, hproj⟩ := hpow n
  by_contra! hn
  let p : V ι → ℝ := fun w => dist (f^[n] u) (f^[n] w)
  have hp : Continuous p := continuous_const.dist (hf.iterate n)
  have hv : v ∈ Metric.ball u d := Metric.mem_ball.mpr (by rwa [dist_comm])
  have hm : r ∈ Icc (p u) (p v) :=
    ⟨by simpa [p] using hr.le, (min_le_left _ _).trans hn⟩
  obtain ⟨w, hw, hwr⟩ := (convex_ball u d).isPreconnected.intermediate_value
    (Metric.mem_ball_self hd) hv hp.continuousOn hm
  have huw : dist u w < d := by rw [dist_comm]; exact Metric.mem_ball.mp hw
  have ht : dist (g (proj u)) (g (proj w)) < r := by
    refine h (g, proj u) ⟨hg, mem_univ _⟩ (g, proj w) ⟨hg, mem_univ _⟩ ?_
    rw [Prod.dist_eq]
    change max (dist g g) (dist (proj u) (proj w)) < δ
    rw [dist_self, dist_proj_of_small (huw.le.trans (min_le_right _ _))]
    exact max_lt hδ (huw.trans_le (min_le_left _ _))
  change dist (f^[n] u) (f^[n] w) = r at hwr
  rw [hproj, hproj, dist_proj_of_small (hwr.le.trans (min_le_right _ _)), hwr] at ht
  exact lt_irrefl _ ht

/-- A row with compactly contained powers downstairs and bounded drift
upstairs satisfies the hypotheses of the limsup construction. -/
theorem Family.semiconj_of_compact_drift {L : Family ι} {F : Tor ι → Tor ι → Tor ι}
    (hL : L.Projects F) {u α : V ι} {B : ℝ} {K : Set C(Tor ι, Tor ι)}
    (hK : IsCompact K)
    (hpow : ∀ n : ℕ, ∃ g ∈ K, ⇑g = (F (proj u))^[n])
    (hb : ∀ (n : ℕ) (v : V ι), ‖(L.row u)^[n] v - v - n • α‖ ≤ B) :
    ∃ H : V ι → V ι, Continuous H ∧ (∀ v a, H (v + inc a) = H v + inc a) ∧
      (∀ v, H (L.row u v) = H v + α) := by
  refine semiconj_of_bounded_drift (fun v a => L.iter_deck u v a 1) ?_ hb
  have hc : Continuous (L.row u) := L.cont.comp (continuous_const.prodMk continuous_id)
  refine equicontinuous_of_compact_lifts hc hK ?_
  intro n
  obtain ⟨g, hg, he⟩ := hpow n
  refine ⟨g, hg, fun v => ?_⟩
  rw [he, hL.iter]

end TorusProof.Winding
end
