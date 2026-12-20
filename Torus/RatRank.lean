import Mathlib.FieldTheory.RatFunc.IntermediateField

/-!
# A rational function with a rational left inverse has degree one

Recovering X by rational operations on f makes the intermediate field generated
by f equal to the full rational function field. The degree formula in Mathlib
then determines the maximum of the reduced numerator and denominator degrees.
-/
namespace TorusProof
open IntermediateField Polynomial

variable {K : Type*} [Field K]

theorem rat_degree_one (f : RatFunc K) (P Q : Polynomial K)
    (he : aeval f P / aeval f Q = RatFunc.X) :
    max f.num.natDegree f.denom.natDegree = 1 := by
  have hmem : (RatFunc.X : RatFunc K) ∈ K⟮f⟯ :=
    (mem_adjoin_simple_iff _ _).mpr ⟨P,Q,he.symm⟩
  have htop : K⟮f⟯ = ⊤ := by
    have hle := adjoin_simple_le_iff.mpr hmem
    rwa [RatFunc.adjoin_X, top_le_iff] at hle
  rw [← RatFunc.finrank_eq_max_natDegree]
  exact IntermediateField.finrank_eq_one_iff_eq_top.mpr htop

theorem rat_rank (f : RatFunc K) (P Q : Polynomial K)
    (he : aeval f P / aeval f Q = RatFunc.X) :
    f.num.natDegree ≤ 1 ∧ f.denom.natDegree ≤ 1 :=
  max_le_iff.mp (rat_degree_one f P Q he).le

end TorusProof
