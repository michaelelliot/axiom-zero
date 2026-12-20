import Torus.Rigidity
import Mathlib.Tactic.LinearCombination

/-!
# A homogeneous-coordinate model for the real projective line

Points are classes of nonzero real pairs under cross multiplication,
with the quotient topology. The map from the angle circle is proved to
be a homeomorphism. Its addition formula includes every point at infinity.
-/

noncomputable section
open Function Real
namespace TorusProof

local notation "T" => AddCircle (1 : ℝ)

/-- Continuity, left alternativity and the standard square determine the circle product. -/
theorem circle_square_standard {F : T → T → T} (hc : Continuous (uncurry F))
    (hl : ∀ x y, F (F x x) y = F x (F x y)) (hd : ∀ x, F x x = x + x) :
    F = (· + ·) := by
  have hp : ∀ x, F (diagonal F 2 x) = (F x)^[2] := fun x => funext (hl x)
  have hπ (u : ℝ) : ((u + u : ℝ) : T) = diagonal F 2 ↑u := by
    rw [AddCircle.coe_add]
    exact (hd _).symm
  have hs (u : ℝ) : u + 1 + (u + 1) = u + u + (↑(2 : ℤ) : ℝ) := by
    push_cast
    ring
  obtain ⟨_, g, hg, _⟩ := circle_rigidity (m := 2) le_rfl hc hp
    (d := fun u => u + u) (continuous_id.add continuous_id) hπ hs (by decide)
  exact circle_square_unique ⟨g, hg⟩ ⟨Homeomorph.refl T, fun _ _ => rfl⟩ hd

namespace Homogeneous

/-- A nonzero pair, ordered as numerator and denominator. -/
abbrev Rep := {p : ℝ × ℝ // p.1 ≠ 0 ∨ p.2 ≠ 0}

def same (x y : Rep) : Prop := x.val.1 * y.val.2 = x.val.2 * y.val.1

def raySetoid : Setoid Rep where
  r := same
  iseqv := by
    refine ⟨fun x => mul_comm _ _, ?_, ?_⟩
    · intro x y h
      unfold same at *
      rw [mul_comm, ← h, mul_comm]
    · rintro ⟨⟨a,b⟩,_⟩ ⟨⟨c,d⟩,h⟩ ⟨⟨e,f⟩,_⟩ h₁ h₂
      change a*d = b*c at h₁
      change c*f = d*e at h₂
      change a*f = b*e
      rcases h with hc | hd
      · apply mul_left_cancel₀ (show c ≠ 0 from hc)
        linear_combination a*h₂ + e*h₁
      · apply mul_left_cancel₀ (show d ≠ 0 from hd)
        linear_combination f*h₁ + b*h₂

abbrev Point := Quotient raySetoid

def point (x : Rep) : Point := Quotient.mk raySetoid x

lemma point_eq (x y : Rep) : point x = point y ↔ same x y :=
  ⟨Quotient.exact, Quotient.sound (s := raySetoid)⟩

lemma norm_pos (x : Rep) : 0 < x.val.1 ^ 2 + x.val.2 ^ 2 := by
  rcases x.property with h | h
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h)

/-- The complex-product identity guarantees a valid output even when the
denominator vanishes. -/
lemma product_pos (x y : Rep) :
    0 < (x.val.1*y.val.2 + x.val.2*y.val.1)^2 +
      (x.val.2*y.val.2 - x.val.1*y.val.1)^2 := by
  convert mul_pos (norm_pos x) (norm_pos y) using 1
  ring

def product (x y : Rep) : Rep :=
  ⟨(x.val.1*y.val.2 + x.val.2*y.val.1, x.val.2*y.val.2 - x.val.1*y.val.1), by
    have h := product_pos x y
    by_contra! he
    dsimp only at he
    simp [he.1, he.2] at h⟩

/-- Two entries of the normalized orthogonal projector onto a line. -/
def embed (x : Rep) : ℝ × ℝ :=
  (x.val.1^2 / (x.val.1^2 + x.val.2^2),
    x.val.1*x.val.2 / (x.val.1^2 + x.val.2^2))

lemma embed_eq (x y : Rep) : embed x = embed y ↔ same x y := by
  have hx := (norm_pos x).ne'
  have hy := (norm_pos y).ne'
  have hp := product_pos x y
  rcases x with ⟨⟨a,b⟩,_⟩
  rcases y with ⟨⟨c,d⟩,_⟩
  dsimp only [embed, same] at *
  rw [Prod.mk.injEq, div_eq_div_iff hx hy, div_eq_div_iff hx hy]
  constructor
  · rintro ⟨h₁,h₂⟩
    by_contra hn
    have h₃ : (a*d-b*c)*(a*d+b*c) = 0 := by linear_combination h₁
    have h₄ : (a*d-b*c)*(b*d-a*c) = 0 := by linear_combination h₂
    rw [(mul_eq_zero.mp h₃).resolve_left (sub_ne_zero.mpr hn),
      (mul_eq_zero.mp h₄).resolve_left (sub_ne_zero.mpr hn)] at hp
    norm_num at hp
  · intro h
    constructor
    · linear_combination (a*d+b*c)*h
    · linear_combination (b*d-a*c)*h

instance pointT2 : T2Space Point := by
  let E : Point → ℝ × ℝ := Quotient.lift embed (fun x y => (embed_eq x y).mpr)
  have hi : Injective E := by
    intro x y
    induction x using Quotient.inductionOn with
    | _ x =>
      induction y using Quotient.inductionOn with
      | _ y => exact fun h => (point_eq x y).mpr ((embed_eq x y).mp h)
  apply T2Space.of_injective_continuous hi
  rw [isQuotientMap_quotient_mk'.continuous_iff]
  change Continuous embed
  have h₁ : Continuous (fun x : Rep => x.val.1) := continuous_fst.comp continuous_subtype_val
  have h₂ : Continuous (fun x : Rep => x.val.2) := continuous_snd.comp continuous_subtype_val
  have hw := (h₁.pow 2).add (h₂.pow 2)
  exact ((h₁.pow 2).div hw (fun x => (norm_pos x).ne')).prodMk
    ((h₁.mul h₂).div hw (fun x => (norm_pos x).ne'))

def angleRep (t : ℝ) : Rep :=
  ⟨(sin (π*t), cos (π*t)), by
    have h := sin_sq_add_cos_sq (π*t)
    by_contra! he
    dsimp only at he
    simp [he.1, he.2] at h⟩

lemma angle_periodic : Periodic (fun t => point (angleRep t)) 1 := by
  intro t
  rw [point_eq]
  simp [same, angleRep, mul_add, sin_add_pi, cos_add_pi, mul_comm]

def angle : T → Point := angle_periodic.lift

lemma angle_coe (t : ℝ) : angle ↑t = point (angleRep t) := angle_periodic.lift_coe t

theorem angle_continuous : Continuous angle := by
  rw [(QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples (1 : ℝ))).continuous_iff]
  have ht : Continuous (fun t : ℝ => π*t) := continuous_const.mul continuous_id
  have hr : Continuous angleRep :=
    ((continuous_sin.comp ht).prodMk (continuous_cos.comp ht)).subtype_mk _
  exact continuous_quotient_mk'.comp hr

theorem angle_injective : Injective angle := by
  intro x y
  obtain ⟨t,_,rfl⟩ := AddCircle.eq_coe_Ico x
  obtain ⟨u,_,rfl⟩ := AddCircle.eq_coe_Ico y
  intro h
  rw [angle_coe, angle_coe, point_eq] at h
  have hs : sin (π*t - π*u) = 0 := by rw [sin_sub, sub_eq_zero]; exact h
  obtain ⟨n, hn⟩ := sin_eq_zero_iff.mp hs
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  refine ⟨n, ?_⟩
  rw [zsmul_eq_mul, mul_one]
  apply mul_right_cancel₀ pi_ne_zero
  rw [hn]
  ring

theorem angle_surjective : Surjective angle := by
  intro z
  induction z using Quotient.inductionOn with
  | _ z =>
    rcases z with ⟨⟨a,b⟩,hz⟩
    by_cases hb : b = 0
    · refine ⟨↑((1 : ℝ)/2), ?_⟩
      rw [angle_coe]
      apply (point_eq _ _).mpr
      simp [same, angleRep, hb, ← div_eq_mul_inv]
    · refine ⟨↑(arctan (a/b) / π), ?_⟩
      rw [angle_coe]
      apply (point_eq _ _).mpr
      dsimp only [same, angleRep]
      rw [mul_div_cancel₀ _ pi_ne_zero, mul_comm _ a]
      apply (div_eq_div_iff (cos_arctan_pos _).ne' hb).mp
      rw [← tan_eq_sin_div_cos, tan_arctan]

/-- The angle chart is a homeomorphism for the quotient topology on rays. -/
def chart : T ≃ₜ Point :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective angle ⟨angle_injective, angle_surjective⟩) angle_continuous

theorem chart_coe (t : ℝ) : chart ↑t = point (angleRep t) := angle_coe t

lemma product_angle (t u : ℝ) : product (angleRep t) (angleRep u) = angleRep (t+u) := by
  apply Subtype.ext
  simp [product, angleRep, mul_add, sin_add, cos_add]

lemma product_comm (x y : Rep) : product x y = product y x := by
  apply Subtype.ext
  dsimp only [product]
  congr 1 <;> ring

lemma product_respects {x x' : Rep} (y : Rep) (h : point x = point x') :
    point (product x y) = point (product x' y) := by
  rw [point_eq] at h ⊢
  dsimp only [same, product] at *
  linear_combination (y.val.1^2 + y.val.2^2) * h

/-- Addition transported by the angle chart. -/
def law (x y : Point) := chart (chart.symm x + chart.symm y)

theorem law_continuous : Continuous (uncurry law) :=
  chart.continuous.comp ((chart.symm.continuous.comp continuous_fst).add
    (chart.symm.continuous.comp continuous_snd))

theorem law_chart (x y : T) : law (chart x) (chart y) = chart (x+y) := by
  simp [law]

theorem law_left_alternative (x y : Point) : law (law x x) y = law x (law x y) := by
  simp [law, add_assoc]

/-- The formula works for arbitrary representatives, irrespective of scale or sign. -/
theorem law_rep (x y : Rep) : law (point x) (point y) = point (product x y) := by
  obtain ⟨t, _, ht⟩ := AddCircle.eq_coe_Ico (chart.symm (point x))
  obtain ⟨u, _, hu⟩ := AddCircle.eq_coe_Ico (chart.symm (point y))
  have hx : point (angleRep t) = point x := by
    rw [← chart_coe, ht, chart.apply_symm_apply]
  have hy : point (angleRep u) = point y := by
    rw [← chart_coe, hu, chart.apply_symm_apply]
  rw [law, ← ht, ← hu, ← AddCircle.coe_add, chart_coe, ← product_angle,
    product_respects _ hx, product_comm, product_respects _ hy, product_comm]

/-- The prescribed square is [2ab : b²-a²]. -/
def square (x : Rep) : Rep :=
  ⟨(2*x.val.1*x.val.2, x.val.2^2 - x.val.1^2), by
    have h := (product x x).property
    dsimp only [product] at h
    dsimp only
    convert h using 2 <;> congr 1 <;> ring⟩

lemma product_self (x : Rep) : product x x = square x := by
  apply Subtype.ext
  dsimp only [product, square]
  congr 1 <;> ring

lemma law_square (x : Rep) : law (point x) (point x) = point (square x) := by
  rw [law_rep, product_self]

/-- The diagonal alone forces this law under continuity and left alternativity. -/
theorem projective_square_unique {F : Point → Point → Point}
    (hc : Continuous (uncurry F)) (hl : ∀ x y, F (F x x) y = F x (F x y))
    (hd : ∀ x : Point, F x x = law x x) : F = law := by
  let G : T → T → T := fun x y => chart.symm (F (chart x) (chart y))
  have hG : Continuous (uncurry G) :=
    chart.symm.continuous.comp (hc.comp (chart.continuous.prodMap chart.continuous))
  have hL (x y : T) : G (G x x) y = G x (G x y) := by
    simp only [G, chart.apply_symm_apply, hl]
  have hD (x : T) : G x x = x+x := by
    simp only [G, hd, law_chart, chart.symm_apply_apply]
  have he := circle_square_standard hG hL hD
  funext x y
  apply chart.symm.injective
  have hs := congrFun (congrFun he (chart.symm x)) (chart.symm y)
  simpa only [G, chart.apply_symm_apply, law, chart.symm_apply_apply] using hs

/-- End-to-end reconstruction in homogeneous coordinates. -/
theorem projective_square_formula {F : Point → Point → Point}
    (hc : Continuous (uncurry F)) (hl : ∀ x y, F (F x x) y = F x (F x y))
    (hd : ∀ x : Rep, F (point x) (point x) = point (square x)) (x y : Rep) :
    F (point x) (point y) = point (product x y) := by
  have h (z : Point) : F z z = law z z := by
    induction z using Quotient.inductionOn with
    | _ z => exact (hd z).trans (law_square z).symm
  rw [projective_square_unique hc hl h, law_rep]

def finiteRep (x : ℝ) : Rep := ⟨(x,1), Or.inr one_ne_zero⟩
def infiniteRep : Rep := ⟨(1,0), Or.inl one_ne_zero⟩
def finite (x : ℝ) := point (finiteRep x)
def infinity := point infiniteRep

theorem tangent_formula (x y : ℝ) (h : 1 - x*y ≠ 0) :
    law (finite x) (finite y) = finite ((x+y)/(1-x*y)) := by
  rw [finite, finite, finite, law_rep, point_eq]
  dsimp only [product, finiteRep, same]
  rw [mul_one, one_mul, one_mul, mul_one, mul_div_cancel₀ _ h]

theorem tangent_pole (x y : ℝ) (h : 1 - x*y = 0) :
    law (finite x) (finite y) = infinity := by
  rw [finite, finite, infinity, law_rep, point_eq]
  simp [same, product, finiteRep, infiniteRep, h]

theorem tangent_examples :
    law (finite 100) (finite 0.01) = infinity ∧
    law infinity (finite 1) = finite (-1) ∧ law infinity infinity = finite 0 := by
  refine ⟨tangent_pole _ _ (by norm_num), ?_, ?_⟩ <;>
    simp only [infinity, finite, law_rep, point_eq, same, product, finiteRep, infiniteRep] <;>
    norm_num

theorem chart_zero : chart 0 = finite 0 := by
  rw [← AddCircle.coe_zero (1 : ℝ), chart_coe, finite, point_eq]
  simp [same, angleRep, finiteRep]

theorem chart_half : chart halfTurn = infinity := by
  rw [halfTurn, chart_coe, infinity, point_eq]
  simp [same, angleRep, infiniteRep, ← div_eq_mul_inv]

def swap (x : Rep) : Rep := ⟨(x.val.2, x.val.1), x.property.symm⟩
def opposite (x : Rep) : Rep :=
  ⟨(-x.val.1,x.val.2), x.property.imp_left (fun h => neg_ne_zero.mpr h)⟩

theorem chart_reciprocal (x : Rep) :
    chart (halfTurn - chart.symm (point x)) = point (swap x) := by
  obtain ⟨t, _, ht⟩ := AddCircle.eq_coe_Ico (chart.symm (point x))
  have hx : point (angleRep t) = point x := by
    rw [← chart_coe, ht, chart.apply_symm_apply]
  rw [point_eq] at hx
  rw [← ht, halfTurn, ← AddCircle.coe_sub, chart_coe, point_eq]
  dsimp only [same, angleRep, swap] at *
  rw [show π*(1/2-t) = π/2-π*t by ring, sin_pi_div_two_sub, cos_pi_div_two_sub]
  exact hx.symm

theorem chart_negation (x : Rep) :
    chart (-chart.symm (point x)) = point (opposite x) := by
  obtain ⟨t, _, ht⟩ := AddCircle.eq_coe_Ico (chart.symm (point x))
  have hx : point (angleRep t) = point x := by
    rw [← chart_coe, ht, chart.apply_symm_apply]
  rw [point_eq] at hx
  rw [← ht, ← AddCircle.coe_neg, chart_coe, point_eq]
  dsimp only [same, angleRep, opposite] at *
  rw [mul_neg, sin_neg, cos_neg, neg_mul, mul_neg, hx]

theorem projective_identities (x : Rep) :
    law (point x) (finite 0) = point x ∧
    law (point x) (point (opposite x)) = finite 0 ∧
    law (point x) (point (swap x)) = infinity := by
  simp only [law_rep, finite, infinity, point_eq, same, product, opposite, swap,
    infiniteRep, finiteRep]
  constructor
  · ring
  constructor <;> ring

theorem finite_continuous : Continuous finite := by
  have h : Continuous finiteRep :=
    (continuous_id.prodMk continuous_const).subtype_mk _
  exact continuous_quotient_mk'.comp h

/-- Agreement on all finite coordinates suffices by continuity at infinity. -/
lemma finite_ext {f g : Point → Point} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ t, f (finite t) = g (finite t)) : f = g := by
  let p : ℝ → Rep := fun t => ⟨(1,t), Or.inl one_ne_zero⟩
  have hp : Continuous p := (continuous_const.prodMk continuous_id).subtype_mk _
  have he (x : Rep) (hx : x.val.2 ≠ 0) : f (point x) = g (point x) := by
    have hx' : point x = finite (x.val.1 / x.val.2) := by
      rw [finite, point_eq]
      dsimp only [same, finiteRep]
      rw [mul_one, mul_div_cancel₀ _ hx]
    rw [hx', h]
  have hz : f infinity = g infinity := by
    have hq : Continuous (fun t : ℝ => point (p t)) := continuous_quotient_mk'.comp hp
    have hh := Continuous.ext_on (dense_compl_singleton (0 : ℝ)) (hf.comp hq) (hg.comp hq)
      (fun t ht => he (p t) ht)
    exact congrFun hh 0
  funext z
  induction z using Quotient.inductionOn with
  | _ z =>
    by_cases ht : z.val.2 = 0
    · have hz' : point z = infinity := by
        rw [infinity, point_eq]
        simp [same, infiniteRep, ht]
      change f (point z) = g (point z)
      rw [hz', hz]
    · exact he z ht

/-- The finite tangent-doubling formula away from its two poles is sufficient.
Continuity supplies the three missing inputs 1, −1 and infinity. -/
theorem tangent_diagonal_forces_law {F : Point → Point → Point}
    (hc : Continuous (uncurry F)) (hl : ∀ x y, F (F x x) y = F x (F x y))
    (hd : ∀ x : ℝ, 1 - x^2 ≠ 0 →
      F (finite x) (finite x) = finite (2*x/(1-x^2))) :
    F = law := by
  have hf : Continuous (fun x => F x x) := hc.comp (continuous_id.prodMk continuous_id)
  have hg : Continuous (fun x => law x x) :=
    law_continuous.comp (continuous_id.prodMk continuous_id)
  have dense := (dense_compl_singleton (1 : ℝ)).inter_of_isOpen_right
    (dense_compl_singleton (-1 : ℝ)) isOpen_compl_singleton
  have h : (fun x => F x x) ∘ finite = (fun x => law x x) ∘ finite := by
    refine Continuous.ext_on dense (hf.comp finite_continuous) (hg.comp finite_continuous) ?_
    intro t ht
    have hp : t ≠ 1 := ht.1
    have hm : t ≠ -1 := ht.2
    have ht' : 1 - t^2 ≠ 0 := by
      rw [show 1-t^2 = -(t-1)*(t- -1) by ring]
      exact mul_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr hp)) (sub_ne_zero.mpr hm)
    change F (finite t) (finite t) = law (finite t) (finite t)
    rw [hd _ ht', tangent_formula _ _ (by rwa [← sq]), ← sq, two_mul]
  exact projective_square_unique hc hl (congrFun (finite_ext hf hg (congrFun h)))

/-- The affine-chart restriction of a fractional-linear row. Each displayed
representative must be valid, even when its denominator is zero. -/
def FractionalRow (f : Point → Point) : Prop :=
  ∃ a b c d : ℝ, ∀ y : ℝ, ∃ h : a*y+b ≠ 0 ∨ c*y+d ≠ 0,
    f (finite y) = point ⟨(a*y+b, c*y+d),h⟩

/-- The three specified images determine each fractional-linear row for x ≠ 0. -/
theorem row_determined {x : ℝ} (hx : x ≠ 0) {f : Point → Point}
    (hr : FractionalRow f) (h₀ : f (finite 0) = finite x)
    (h₁ : f (finite (-x)) = finite 0) (h₂ : f (finite (1/x)) = infinity)
    (y : ℝ) : f (finite y) = law (finite x) (finite y) := by
  obtain ⟨a,b,c,d,hh⟩ := hr
  obtain ⟨_,e₀⟩ := hh 0
  obtain ⟨_,e₁⟩ := hh (-x)
  obtain ⟨_,e₂⟩ := hh (1/x)
  rw [h₀, finite, point_eq] at e₀
  rw [h₁, finite, point_eq] at e₁
  rw [h₂, infinity, point_eq] at e₂
  simp [same, finiteRep, infiniteRep] at e₀ e₁ e₂
  have hb : b = x*d := e₀.symm
  have ha : a = d := by
    apply mul_right_cancel₀ hx
    nlinarith
  have hc : c = -x*d := by
    field_simp at e₂
    nlinarith
  obtain ⟨_,hy⟩ := hh y
  rw [hy, finite, finite, law_rep, point_eq]
  dsimp only [same, finiteRep, product]
  rw [ha, hb, hc]
  ring

/-- After reduction to fractional-linear rows, the three images and continuity
determine the law. This statement does not assume a power identity. -/
theorem fractional_rows_force_law {F : Point → Point → Point} (hc : Continuous (uncurry F))
    (hr : ∀ x : ℝ, x ≠ 0 → FractionalRow (F (finite x)))
    (h₀ : ∀ x, F (finite x) (finite 0) = finite x)
    (h₁ : ∀ x, F (finite x) (finite (-x)) = finite 0)
    (h₂ : ∀ x, x ≠ 0 → F (finite x) (finite (1/x)) = infinity) :
    F = law := by
  funext x y
  have hf : Continuous (fun z => F z y) := hc.comp (continuous_id.prodMk continuous_const)
  have hg : Continuous (fun z => law z y) :=
    law_continuous.comp (continuous_id.prodMk continuous_const)
  refine congrFun (finite_ext hf hg ?_) x
  have he : (fun z => F z y) ∘ finite = (fun z => law z y) ∘ finite := by
    refine Continuous.ext_on (dense_compl_singleton (0 : ℝ))
      (hf.comp finite_continuous) (hg.comp finite_continuous) ?_
    intro t ht
    have hf' : Continuous (F (finite t)) := hc.comp (continuous_const.prodMk continuous_id)
    have hg' : Continuous (law (finite t)) :=
      law_continuous.comp (continuous_const.prodMk continuous_id)
    exact congrFun (finite_ext hf' hg'
      (row_determined ht (hr t ht) (h₀ t) (h₁ t) (h₂ t ht))) y
  exact congrFun he

end Homogeneous
end TorusProof
