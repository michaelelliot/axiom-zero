import Torus.Dense
import Torus.DenseOrbit
import Torus.Propagate
import Torus.Straighten
import Torus.Winding
import Torus.FixedPoint
import Torus.Projective
import Torus.Reconstruction

/-! Circle rigidity for one fixed exponent, and its consequences. -/
open Function
namespace TorusProof
local notation "C" => AddCircle (1:ℝ)
variable {F : C → C → C} {m : ℕ}

theorem circle_rigidity_lift (hm : 2 ≤ m) (hF : Continuous (uncurry F))
    (hp : ∀ x, F (diagonal F m x) = (F x)^[m])
    {L : ℝ → ℝ → ℝ} (hL : Continuous (uncurry L))
    (hproj : ∀ u v : ℝ, (↑(L u v) : C) = F ↑u ↑v)
    (hp1 : ∀ u v, L (u+1) v = L u v + 1)
    (hp2 : ∀ u v, L u (v+1) = L u v + 1) :
    ∃ g : C ≃ₜ C, (∀ x y, g (F x y) = g x + g y) ∧
      ∃ G : ℝ → ℝ, Continuous G ∧ (∀ v, G (v+1) = G v + 1) ∧
        ∀ v : ℝ, g ↑v = (G v : C) := by
  have hs := circleRows_surjective_of_winding hL hproj hp2
  obtain ⟨M,hM,hπ,hshift,hbij⟩ := circleRows_lift_of_winding hL hproj hp1 hp2
    (fun x => rowInjective hF hm hp x (hs x))
  obtain ⟨α,hd⟩ := dense_exp m hm
  obtain ⟨u,hu⟩ := pickRow M hM hshift α
  let f := M u
  have sem : Semiconj (fun t : ℝ => (t : C)) f (F ↑u) := hπ u
  have recu : ∀ (x : ℝ) (U : Set C), IsOpen U → (x : C) ∈ U →
      ∃ n : ℕ, 0 < n ∧ (↑(f^[n] x) : C) ∈ U := by
    intro x U ho hx
    obtain ⟨ε,he,heU⟩ := Metric.isOpen_iff.mp ho _ hx
    obtain ⟨n,hn,hr⟩ := returns hF hm hp ↑u (hs ↑u) ε he
    refine ⟨n,hn,heU ?_⟩
    rw [show (↑(f^[n] x) : C) = (F ↑u)^[n] ↑x from sem.iterate_right n x]
    exact Metric.mem_ball.mpr (hr _)
  have denseN : DenseRange fun j : ℕ => (↑((j:ℝ) * f.translationNumber) : C) := by
    change DenseRange fun j : ℕ => (↑((j:ℝ) * (M u).translationNumber) : C)
    rw [hu]
    apply hd.mono
    rintro _ ⟨j,rfl⟩
    exact ⟨m^j,rfl⟩
  obtain ⟨H,hstrict,hcont,heq⟩ := straighten_dense f (hbij u) denseN recu
  obtain ⟨h,hh⟩ := descend_lift H hstrict hcont
  have ha : ∀ y, h (F ↑u y) = h y + (α : C) := by
    intro y
    obtain ⟨x,_,rfl⟩ := AddCircle.eq_coe_Ico y
    rw [← hπ, hh, hh, show H (M u x) = H x + (M u).translationNumber from heq x, hu,
      AddCircle.coe_add]
  have hdn : DenseRange fun j : ℕ => (m^j : ℕ) • (α : C) := by
    simp only [← AddCircle.coe_nsmul, nsmul_eq_mul]
    exact hd
  obtain ⟨g,hg,hgh⟩ := conjugateOfDenseRow hm hF hp h ↑u ↑α ha hdn
  obtain ⟨b,_,hb⟩ := AddCircle.eq_coe_Ico ((α:C) - h ↑u)
  refine ⟨g,hg,fun x => H x + b,hcont.add continuous_const,?_,?_⟩
  · intro v
    simp only [H.map_add_one]
    abel
  · intro v
    rw [hgh, hh, AddCircle.coe_add, hb]

/-- The only possible diagonal winding above one is m. It forces global conjugacy.
The last conjunct specifies a degree-one lift of the conjugacy. -/
theorem circle_rigidity (hm : 2 ≤ m) (hF : Continuous (uncurry F))
    (hp : ∀ x, F (diagonal F m x) = (F x)^[m])
    {d : ℝ → ℝ} {e : ℤ} (hd : Continuous d)
    (hπ : ∀ u : ℝ, (↑(d u) : C) = diagonal F m ↑u)
    (hs : ∀ u, d (u+1) = d u + e) (he : 1 < e) :
    e = m ∧ ∃ g : C ≃ₜ C, (∀ x y, g (F x y) = g x + g y) ∧
      ∃ G : ℝ → ℝ, Continuous G ∧ (∀ v, G (v+1) = G v + 1) ∧
        ∀ v : ℝ, g ↑v = (G v : C) := by
  have hp' : ∀ x y, F ((F x)^[m-1] x) y = (F x)^[m-1+1] y := by
    rw [Nat.sub_add_cancel (show 1 ≤ m by omega)]
    exact fun x y => congrFun (hp x) y
  rcases circle_degree_classification (by omega : 0 < m-1) hF hp' hd hπ hs with
    h | h | ⟨h,L,hL,q,p₁,p₂⟩
  · omega
  · omega
  · exact ⟨by omega, circle_rigidity_lift hm hF hp hL q p₁ p₂⟩

/-- No identity, right division, or associativity assumed. -/
theorem circle_free_iff (hF : Continuous (uncurry F))
    (hp : ∀ x y, F (F x x) y = F x (F x y)) :
    (∃ a, ∀ y, F a y ≠ y) ↔ ∃ h : C ≃ₜ C, ∀ x y, h (F x y) = h x + h y := by
  constructor
  · rintro ⟨a,ha⟩
    obtain ⟨L,hL,q,p₁,p₂⟩ := circle_winding_of_fixed_point_free hF hp ha
    obtain ⟨h,hh,_⟩ := circle_rigidity_lift (m := 2) le_rfl hF
      (fun x => funext (hp x)) hL q p₁ p₂
    exact ⟨h,hh⟩
  · rintro ⟨h,hh⟩
    obtain ⟨a,ha⟩ := h.surjective halfTurn
    refine ⟨a,fun y hy => halfTurn_ne_zero ?_⟩
    have he := hh a y
    rw [hy,ha] at he
    exact add_right_cancel (he.symm.trans (zero_add _).symm)

/-- Every continuous unital operation in coordinates based at zero satisfying
one power identity is conjugate to addition. -/
theorem circle_unital (hm : 2 ≤ m) (hF : Continuous (uncurry F))
    (hp : ∀ x, F (diagonal F m x) = (F x)^[m])
    (hl : ∀ y, F 0 y = y) (hr : ∀ x, F x 0 = x) :
    ∃ h : C ≃ₜ C, ∀ x y, h (F x y) = h x + h y := by
  obtain ⟨L,hL,q,p₁,p₂,_⟩ := circle_winding_of_identity hF hl hr
  obtain ⟨h,hh,_⟩ := circle_rigidity_lift hm hF hp hL q p₁ p₂
  exact ⟨h,hh⟩

theorem projective_classification (hm : 2 ≤ m) (hF : Continuous (uncurry F))
    (hp : ∀ x, F (diagonal F m x) = (F x)^[m]) :
    ProjectiveRules F ↔ ∃ h : C ≃ₜ C, (∀ x y, h (F x y) = h x + h y) ∧ AngleSymmetries h := by
  constructor
  · intro hr
    obtain ⟨L,hL,q,p₁,p₂⟩ := circle_winding_of_inverse hF hr.1 hr.2.1
    obtain ⟨h,hh,_⟩ := circle_rigidity_lift hm hF hp hL q p₁ p₂
    exact ⟨h,hh,(projective_rules_iff hh).mp hr⟩
  · rintro ⟨h,he,hs⟩
    exact (projective_rules_iff he).mpr hs

theorem projective_associative (hF : Continuous (uncurry F))
    (hp : ∀ x y, F (F x x) y = F x (F x y)) (hr : ProjectiveRules F) :
    (∀ x y z, F (F x y) z = F x (F y z)) ∧ (∀ x y, F x y = F y x) := by
  obtain ⟨h,hh,_⟩ := (projective_classification (m := 2) le_rfl hF
    (fun x => funext (hp x))).mp hr
  constructor
  · intro x y z
    apply h.injective
    rw [hh,hh,hh,hh,add_assoc]
  · intro x y
    apply h.injective
    rw [hh,hh,add_comm]
end TorusProof
