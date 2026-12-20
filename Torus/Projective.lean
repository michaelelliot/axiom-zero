import Torus.Lift
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Projective identities in angle coordinates

The model is ℝ/ℤ, with infinity represented by one half. In this chart
negation is t ↦ -t and reciprocal is t ↦ 1/2 - t. Once a conjugacy to
addition is given, the three projective rules are equivalent to explicit
symmetries of that conjugacy.
-/
noncomputable section
open Function
namespace TorusProof

local notation "T" => AddCircle (1 : ℝ)

/-- The angle chart sends the point at infinity to a half-turn. -/
def halfTurn : T := ↑((1 : ℝ) / 2)

theorem halfTurn_ne_zero : halfTurn ≠ 0 := by
  unfold halfTurn
  rw [Ne, AddCircle.coe_eq_zero_iff_of_mem_Ico (by norm_num [Set.mem_Ico])]
  norm_num

theorem halfTurn_add_halfTurn : halfTurn + halfTurn = 0 := by
  unfold halfTurn
  rw [← AddCircle.coe_add, add_halves, AddCircle.coe_period]

theorem halfTurn_unique {x : T} (hx : x ≠ 0) (ht : x + x = 0) : x = halfTurn := by
  rw [← two_nsmul] at ht
  obtain ⟨m, hm, he⟩ := (AddCircle.nsmul_eq_zero_iff (by decide : 0 < 2)).mp ht
  rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
  · exfalso
    apply hx
    simpa using he.symm
  · simpa [halfTurn] using he.symm

/-- The three projective equations written in the angle chart. -/
def ProjectiveRules (F : T → T → T) : Prop :=
  (∀ x, F x 0 = x) ∧ (∀ x, F x (-x) = 0) ∧ (∀ x, F x (halfTurn - x) = halfTurn)

/-- The corresponding three normalization and symmetry conditions. -/
def AngleSymmetries (h : T ≃ₜ T) : Prop :=
  h 0 = 0 ∧ (∀ x, h (-x) = -h x) ∧ (∀ x, h (x + halfTurn) = h x + halfTurn)

theorem fixes_halfTurn {h : T ≃ₜ T} (h0 : h 0 = 0) (hodd : ∀ x, h (-x) = -h x) :
    h halfTurn = halfTurn := by
  apply halfTurn_unique
  · exact fun he => halfTurn_ne_zero (h.injective (he.trans h0.symm))
  · have ht : -halfTurn = halfTurn := (eq_neg_of_add_eq_zero_left halfTurn_add_halfTurn).symm
    calc
      h halfTurn + h halfTurn = h (-halfTurn) + h halfTurn := by rw [ht]
      _ = 0 := by rw [hodd, neg_add_cancel]

/-- This classification is relative to any fixed conjugacy to addition. -/
theorem projective_rules_iff {F : T → T → T} {h : T ≃ₜ T}
    (hc : ∀ x y, h (F x y) = h x + h y) : ProjectiveRules F ↔ AngleSymmetries h := by
  constructor
  · rintro ⟨hr, hn, hi⟩
    have h0 : h 0 = 0 := by
      have eq := hc 0 0
      rw [hr] at eq
      exact add_left_cancel (eq.symm.trans (add_zero _).symm)
    have hodd (x : T) : h (-x) = -h x := by
      apply eq_neg_of_add_eq_zero_right
      rw [← hc, hn, h0]
    refine ⟨h0, hodd, fun x => ?_⟩
    have eq := hc (-x) (halfTurn - -x)
    rw [hi, fixes_halfTurn h0 hodd, hodd, sub_neg_eq_add, add_comm halfTurn] at eq
    exact (eq_neg_add_iff_add_eq.mp eq).symm
  · rintro ⟨h0, hodd, hshift⟩
    refine ⟨fun x => h.injective ?_, fun x => h.injective ?_, fun x => h.injective ?_⟩
    · rw [hc, h0, add_zero]
    · rw [hc, hodd, add_neg_cancel, h0]
    · rw [hc, sub_eq_add_neg, add_comm halfTurn, hshift, hodd,
        ← add_assoc, add_neg_cancel, zero_add, fixes_halfTurn h0 hodd]

/-- Under existence of a conjugacy, the rules allow choosing one with the
three chart symmetries. In fact every conjugacy has those symmetries. -/
theorem projective_conjugacy {F : T → T → T}
    (hc : ∃ h : T ≃ₜ T, ∀ x y, h (F x y) = h x + h y) :
    ProjectiveRules F ↔ ∃ h : T ≃ₜ T, (∀ x y, h (F x y) = h x + h y) ∧ AngleSymmetries h := by
  constructor
  · intro hr
    obtain ⟨h, he⟩ := hc
    exact ⟨h, he, (projective_rules_iff he).mp hr⟩
  · rintro ⟨h, he, hs⟩
    exact (projective_rules_iff he).mpr hs

/-- A normalized conjugacy yields a continuous left-alternative operation
with the three projective rules, by pulling back addition. -/
theorem angle_symmetries_suffice {h : T ≃ₜ T} (hs : AngleSymmetries h) :
    ∃ F : T → T → T, (∀ x y, h (F x y) = h x + h y) ∧
      Continuous (uncurry F) ∧ (∀ x y, F (F x x) y = F x (F x y)) ∧ ProjectiveRules F := by
  let F : T → T → T := fun x y => h.symm (h x + h y)
  have hc (x y : T) : h (F x y) = h x + h y := h.apply_symm_apply _
  refine ⟨F, hc, h.symm.continuous.comp ((h.continuous.comp continuous_fst).add
    (h.continuous.comp continuous_snd)), ?_, (projective_rules_iff hc).mpr hs⟩
  intro x y
  apply h.injective
  rw [hc, hc, hc, hc, add_assoc]


/-- Descend an increasing degree-one lift to a homeomorphism of ℝ/ℤ. -/
private theorem descend_angle {f : ℝ → ℝ} (hc : Continuous f) (hm : StrictMono f)
    (hd : ∀ x, f (x + 1) = f x + 1) : ∃ h : T ≃ₜ T, ∀ x : ℝ, h ↑x = ↑(f x) := by
  let g : CircleDeg1Lift := ⟨⟨f, hm.monotone⟩, hd⟩
  have hp : Periodic (fun x : ℝ => (↑(f x) : T)) 1 := by
    intro x
    simp only [hd, AddCircle.coe_add_period]
  have hcont : Continuous (hp.lift : T → T) := by
    rw [(QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples (1 : ℝ))).continuous_iff]
    exact (AddCircle.continuous_mk' (1 : ℝ)).comp hc
  have hb : Bijective (hp.lift : T → T) := by
    constructor
    · intro x y
      obtain ⟨u, _, rfl⟩ := AddCircle.eq_coe_Ico x
      obtain ⟨v, _, rfl⟩ := AddCircle.eq_coe_Ico y
      intro h
      change (↑(f u) : T) = ↑(f v) at h
      rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff] at h
      obtain ⟨n, hn⟩ := h
      rw [zsmul_eq_mul, mul_one] at hn
      have he : u = v + n := hm.injective (by
        change f u = g (v + n)
        rw [g.map_add_int]
        change f u = f v + n
        linarith)
      rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
      exact ⟨n, by rw [zsmul_eq_mul, mul_one, he, add_sub_cancel_left]⟩
    · intro y
      obtain ⟨v, _, rfl⟩ := AddCircle.eq_coe_Ico y
      obtain ⟨u, hu⟩ := (g.continuous_iff_surjective.mp hc) v
      exact ⟨↑u, (hp.lift_coe u).trans (congrArg (fun z : ℝ => (↑z : T)) hu)⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective hp.lift hb) hcont, hp.lift_coe⟩

open Real

private theorem sine_difference_bound (u v : ℝ) : |sin u - sin v| ≤ |u-v| := by
  rw [sin_sub_sin, abs_mul, abs_mul]
  apply le_trans (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      (abs_cos_le_one _))
  apply le_trans (mul_le_mul_of_nonneg_left abs_sin_le_abs (abs_nonneg _))
  rw [abs_div, mul_div_cancel₀ _ (abs_ne_zero.mpr (two_ne_zero : (2:ℝ) ≠ 0))]

private theorem sine_scale_increasing {ε : ℝ} (hs : |ε| < 1 / (4 * π)) :
    StrictMono (fun t : ℝ => t + ε * sin (4 * π * t)) := by
  intro u v huv
  have hpi : 0 < 4 * π := mul_pos (by norm_num) pi_pos
  have hb : |ε * (sin (4 * π * u) - sin (4 * π * v))| < v - u := by
    rw [abs_mul]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (sine_difference_bound _ _) (abs_nonneg ε))
    rw [← mul_sub, abs_mul, abs_of_pos hpi, abs_sub_comm u v, abs_of_pos (sub_pos.mpr huv),
      ← mul_assoc]
    simpa only [one_mul] using mul_lt_mul_of_pos_right ((lt_div_iff₀ hpi).mp hs) (sub_pos.mpr huv)
  have ht := lt_of_abs_lt hb
  rw [mul_sub] at ht
  dsimp only
  linarith

/-- Every nonzero sufficiently small amplitude supplies a continuous law
obeying all three rules, with a different sum for two eighth-turns. -/
theorem nonlinear_projective_law {ε : ℝ} (hne : 0 < |ε|) (hs : |ε| < 1 / (4 * π)) :
    ∃ (h : T ≃ₜ T) (F : T → T → T),
      (∀ t : ℝ, h ↑t = ↑(t + ε * sin (4 * π * t))) ∧
      (∀ x y, h (F x y) = h x + h y) ∧
      Continuous (uncurry F) ∧ (∀ x y, F (F x x) y = F x (F x y)) ∧ ProjectiveRules F ∧
      F ↑((1 : ℝ) / 8) ↑((1 : ℝ) / 8) ≠ ↑((1 : ℝ) / 4) := by
  let f := fun t : ℝ => t + ε * sin (4 * π * t)
  have hf : Continuous f := continuous_id.add (continuous_const.mul
    (continuous_sin.comp (continuous_const.mul continuous_id)))
  have hm : StrictMono f := sine_scale_increasing hs
  have hd (t : ℝ) : f (t + 1/2) = f t + 1/2 := by
    unfold f
    rw [show 4 * π * (t + 1 / 2) = 4 * π * t + 2 * π by ring, sin_add_two_pi]
    ring
  have hp (t : ℝ) : f (t + 1) = f t + 1 := by
    rw [show t + 1 = t + 1 / 2 + 1 / 2 by ring, hd, hd]
    ring
  obtain ⟨h, he⟩ := descend_angle hf hm hp
  have hf0 : f 0 = 0 := by simp [f]
  have hsym : AngleSymmetries h := by
    refine ⟨?_, ?_, ?_⟩
    · simpa [hf0] using he 0
    · intro x
      obtain ⟨t, _, rfl⟩ := AddCircle.eq_coe_Ico x
      rw [← AddCircle.coe_neg, he, he, ← AddCircle.coe_neg]
      congr 1
      simp [f, add_comm]
    · intro x
      obtain ⟨t, _, rfl⟩ := AddCircle.eq_coe_Ico x
      unfold halfTurn
      rw [← AddCircle.coe_add, he, he, hd, AddCircle.coe_add]
  obtain ⟨F, hc, hcont, hla, hr⟩ := angle_symmetries_suffice hsym
  refine ⟨h, F, he, hc, hcont, hla, hr, ?_⟩
  have hq : f (1/4) = 1/4 := by
    unfold f
    rw [show 4 * π * (1 / 4) = π by ring, sin_pi, mul_zero, add_zero]
  have ho : f (1/8) = 1/8 + ε := by
    unfold f
    rw [show 4 * π * (1 / 8) = π / 2 by ring, sin_pi_div_two, mul_one]
  have hp0 := hm (show (0 : ℝ) < 1/8 by norm_num)
  have hp1 := hm (show (1 : ℝ)/8 < 1/4 by norm_num)
  have hmem : f (1/8) + f (1/8) ∈ Set.Ico 0 (0 + (1 : ℝ)) :=
    ⟨by linarith, by linarith⟩
  intro heq
  have ht := hc ↑((1 : ℝ) / 8) ↑((1 : ℝ) / 8)
  rw [heq, he, he, hq, ← AddCircle.coe_add] at ht
  have hreal := (AddCircle.coe_eq_coe_iff_of_mem_Ico (by norm_num [Set.mem_Ico]) hmem).mp ht
  exact (abs_pos.mp hne) (by linarith)

/-- The family above has admissible nonzero amplitudes. -/
theorem projective_nonuniqueness :
    ∃ F : T → T → T, Continuous (uncurry F) ∧
      (∀ x y, F (F x x) y = F x (F x y)) ∧ ProjectiveRules F ∧ F ≠ (· + ·) := by
  have hp : 0 < 1 / (4 * π) := one_div_pos.mpr (mul_pos (by norm_num) pi_pos)
  have hε := half_pos hp
  obtain ⟨_, F, _, _, hc, ha, hr, hd⟩ := nonlinear_projective_law
    (show 0 < |1 / (4 * π) / 2| by rwa [abs_of_pos hε])
    (by rw [abs_of_pos hε]; exact half_lt_self hp)
  refine ⟨F, hc, ha, hr, fun h => hd ?_⟩
  rw [h]
  change (↑((1 : ℝ) / 8) : T) + ↑((1 : ℝ) / 8) = ↑((1 : ℝ) / 4)
  rw [← AddCircle.coe_add]
  norm_num

end TorusProof
