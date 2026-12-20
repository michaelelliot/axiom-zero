import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Dense forward orbits of multiplication by m

Every circle point is a limit of points sent to a prescribed target by
successive powers of m. This works coordinate by coordinate. Baire's
theorem then supplies points with dense orbit on every countable torus.
-/

open Set Filter Topology Function TopologicalSpace
namespace TorusProof

/-- Approximate a circle point by points killed by successive powers of m. -/
lemma circle_torsion_seq {m : ℕ} (hm : 1 < m) (y : UnitAddCircle) :
    ∃ s : ℕ → UnitAddCircle, Tendsto s atTop (𝓝 y) ∧ ∀ k, (m ^ k : ℕ) • s k = 0 := by
  obtain ⟨a, rfl⟩ := (show Surjective (fun a : ℝ => (a : UnitAddCircle)) from
    QuotientAddGroup.mk_surjective) y
  let r := fun k : ℕ => (m : ℝ) ^ k
  have hm' : 1 < (m : ℝ) := by exact_mod_cast hm
  have hr (k : ℕ) : 0 < r k := pow_pos (zero_lt_one.trans hm') k
  let b := fun k => (⌊a * r k⌋ : ℝ) / r k
  have hlim : Tendsto b atTop (𝓝 a) := by
    have hpow : Tendsto (fun k => (r k)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt hm')
    have hsub : Tendsto (fun k => a - (r k)⁻¹) atTop (𝓝 a) := by
      simpa using (tendsto_const_nhds (x := a)).sub hpow
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hsub tendsto_const_nhds ?_ ?_
    · intro k
      apply (le_div_iff₀ (hr k)).mpr
      rw [sub_mul, inv_mul_cancel₀ (hr k).ne']
      exact (sub_le_iff_le_add).mpr (Int.lt_floor_add_one _).le
    · intro k
      exact (div_le_iff₀ (hr k)).mpr (Int.floor_le _)
  refine ⟨fun k => (b k : UnitAddCircle), ((AddCircle.continuous_mk' 1).tendsto a).comp hlim, ?_⟩
  intro k
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul, Nat.cast_pow]
  apply (AddCircle.coe_eq_zero_iff 1).mpr
  refine ⟨⌊a * r k⌋, ?_⟩
  rw [zsmul_eq_mul, mul_one]
  exact (mul_div_cancel₀ _ (hr k).ne').symm

variable {ι : Type*}

lemma torus_torsion_seq {m : ℕ} (hm : 1 < m) (y : ι → UnitAddCircle) :
    ∃ s : ℕ → (ι → UnitAddCircle), Tendsto s atTop (𝓝 y) ∧ ∀ k, (m ^ k : ℕ) • s k = 0 := by
  choose s hs ht using fun i => circle_torsion_seq hm (y i)
  exact ⟨fun k i => s i k, tendsto_pi_nhds.mpr hs, fun k => funext fun i => ht i k⟩

lemma circle_target_seq {m : ℕ} (hm : 1 < m) (x y : UnitAddCircle) :
    ∃ s : ℕ → UnitAddCircle, Tendsto s atTop (𝓝 x) ∧ ∀ k, (m ^ k : ℕ) • s k = y := by
  obtain ⟨s, hs, ht⟩ := circle_torsion_seq hm x
  obtain ⟨a, rfl⟩ := (show Surjective (fun a : ℝ => (a : UnitAddCircle)) from
    QuotientAddGroup.mk_surjective) y
  let r := fun k : ℕ => (m : ℝ) ^ k
  have hm' : 1 < (m : ℝ) := by exact_mod_cast hm
  have hpow : Tendsto (fun k => (r k)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt hm')
  have hdiv : Tendsto (fun k => a / r k) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using (tendsto_const_nhds (x := a)).mul hpow
  have hadd : Tendsto (fun k => (↑(a / r k) : UnitAddCircle)) atTop (𝓝 0) := by
    rw [← AddCircle.coe_zero (1 : ℝ)]
    exact ((AddCircle.continuous_mk' 1).tendsto 0).comp hdiv
  refine ⟨fun k => s k + (↑(a / r k) : UnitAddCircle), by simpa using hs.add hadd, ?_⟩
  intro k
  have hpos : 0 < r k := pow_pos (zero_lt_one.trans hm') k
  rw [smul_add, ht, zero_add, ← AddCircle.coe_nsmul, nsmul_eq_mul, Nat.cast_pow]
  exact congrArg (fun b : ℝ => (b : UnitAddCircle)) (mul_div_cancel₀ a hpos.ne')

lemma torus_target_seq {m : ℕ} (hm : 1 < m) (x y : ι → UnitAddCircle) :
    ∃ s : ℕ → (ι → UnitAddCircle), Tendsto s atTop (𝓝 x) ∧ ∀ k, (m ^ k : ℕ) • s k = y := by
  choose s hs ht using fun i => circle_target_seq hm (x i) (y i)
  exact ⟨fun k i => s i k, tendsto_pi_nhds.mpr hs, fun k => funext fun i => ht i k⟩

/-- A Baire argument for continuous sequences of maps with dense preimages
of each target point. -/
lemma dense_orbits_of_targets {X : Type*} [TopologicalSpace X]
    [BaireSpace X] [SecondCountableTopology X]
    (f : ℕ → X → X) (hf : ∀ k, Continuous (f k))
    (ht : ∀ x y : X, ∃ s : ℕ → X, Tendsto s atTop (𝓝 x) ∧ ∀ k, f k (s k) = y) :
    Dense {a : X | DenseRange fun j => f j a} := by
  let U := fun B : countableBasis X => ⋃ k, f k ⁻¹' B.val
  have ho (B : countableBasis X) : IsOpen (U B) :=
    isOpen_iUnion fun k => (isOpen_of_mem_countableBasis B.property).preimage (hf k)
  have hd (B : countableBasis X) : Dense (U B) := by
    intro x
    obtain ⟨y, hy⟩ := nonempty_of_mem_countableBasis B.property
    obtain ⟨s, hs, ht'⟩ := ht x y
    refine mem_closure_of_tendsto hs (Eventually.of_forall fun k => mem_iUnion.mpr ⟨k, ?_⟩)
    rw [mem_preimage, ht']
    exact hy
  apply (dense_iInter_of_isOpen ho hd).mono
  intro a ha
  apply (isBasis_countableBasis X).dense_iff.mpr
  intro B hB _
  obtain ⟨k, hk⟩ := mem_iUnion.mp (mem_iInter.mp ha ⟨B, hB⟩)
  exact ⟨f k a, hk, k, rfl⟩

/-- For multiplication by m on the circle, the points with dense orbit are dense. -/
theorem circle_dense_orbits {m : ℕ} (hm : 1 < m) :
    Dense {a : UnitAddCircle | DenseRange fun j : ℕ => (m^j : ℕ) • a} :=
  dense_orbits_of_targets _ (fun k => continuous_id.nsmul (m^k)) (circle_target_seq hm)

/-- Dense orbits of simultaneous multiplication by m in a countable product. -/
theorem torus_dense_orbits [Countable ι] {m : ℕ} (hm : 1 < m) :
    Dense {a : ι → UnitAddCircle | DenseRange fun j : ℕ => (m^j : ℕ) • a} :=
  dense_orbits_of_targets _ (fun k => continuous_id.nsmul (m^k)) (torus_target_seq hm)

theorem dense_exp (m : ℕ) (hm : 2 ≤ m) :
    ∃ α : ℝ, DenseRange fun j : ℕ => (↑(((m^j : ℕ) : ℝ) * α) : AddCircle (1:ℝ)) := by
  obtain ⟨a, ha⟩ := (circle_dense_orbits hm).nonempty
  obtain ⟨α, rfl⟩ := (show Surjective (fun t : ℝ => (t : UnitAddCircle)) from
    QuotientAddGroup.mk_surjective) a
  refine ⟨α, ?_⟩
  simp_rw [← nsmul_eq_mul, AddCircle.coe_nsmul]
  exact ha

theorem torus_dense_exp [Countable ι] (m : ℕ) (hm : 2 ≤ m) :
    ∃ α : ι → ℝ, DenseRange fun j : ℕ => fun i =>
      (↑(((m^j : ℕ) : ℝ) * α i) : AddCircle (1:ℝ)) := by
  obtain ⟨a, ha⟩ := (torus_dense_orbits (ι := ι) hm).nonempty
  choose α hα using fun i => (show Surjective (fun t : ℝ => (t : UnitAddCircle)) from
    QuotientAddGroup.mk_surjective) (a i)
  refine ⟨α, ?_⟩
  simp_rw [← nsmul_eq_mul, AddCircle.coe_nsmul, hα]
  exact ha

end TorusProof
