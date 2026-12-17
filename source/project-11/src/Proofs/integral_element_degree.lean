import Proofs.fiber_sum_radical_condition
import Mathlib.RingTheory.SimpleRing.Principal

section

noncomputable section
namespace multivariate_polynomial_homogeneous.valuation_radical_condition.integral_degree_bound
open NumberField Module Filter Polynomial

theorem integral_element_degree_bound_integral_degree_bound {n m : ℕ} {π : Fin (n + 1) → Fin (n + 1)} {z : Fin (n + 1) → ℂ}
    (hz : good_tuple_structure_density_approximation_conditions m π z)
    (b : Fin (n + 1)) : IsIntegral ℤ (z b) ∧ IsIntegral ℚ (z b) ∧ (minpoly ℚ (z b)).natDegree ≤
        n + 1 := by
  classical
  have h0 : IsIntegral ℚ (z 0) := hz.integral.tower_top
  have bounded_integral_power_and_root : ∀ b, aeval (z b) (minpoly ℚ (z 0)) = 0 := fun b => (hz.conjugate (z b)).2 ⟨b, rfl⟩
  have heq : minpoly ℚ (z 0) = minpoly ℚ (z b) :=
    minpoly.eq_of_irreducible_of_monic (minpoly.irreducible h0) (bounded_integral_power_and_root b) (minpoly.monic h0)
  have morphism_evaluation_at_points : minpoly ℚ (z 0) = (minpoly ℤ (z 0)).map (algebraMap ℤ ℚ) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hz.integral
  refine ⟨⟨minpoly ℤ (z 0), minpoly.monic hz.integral, ?_⟩, ⟨_, minpoly.monic h0, ?_⟩, ?_⟩
  · have h := bounded_integral_power_and_root b
    rw [morphism_evaluation_at_points, aeval_map_algebraMap, aeval_def] at h
    exact h
  · rw [← aeval_def]
    exact bounded_integral_power_and_root b
  · rw [← heq]
    have hsep : (minpoly ℚ (z 0)).Separable := (minpoly.irreducible h0).separable
    rw [← card_rootSet_eq_natDegree (K := ℂ) hsep (IsAlgClosed.splits _)]
    have hmem : ∀ y ∈ (minpoly ℚ (z 0)).rootSet ℂ, ∃ b, z b = y := fun y hy =>
      (hz.conjugate y).1 (mem_rootSet.1 hy).2
    calc Fintype.card ((minpoly ℚ (z 0)).rootSet ℂ) ≤ Fintype.card (Fin (n + 1)) := by
          refine Fintype.card_le_of_injective (fun y => (hmem y.1 y.2).choose) ?_
          intro y y' h
          apply Subtype.ext
          rw [← (hmem y.1 y.2).choose_spec, ← (hmem y'.1 y'.2).choose_spec]
          exact congrArg z h
      _ = n + 1 := Fintype.card_fin _

end multivariate_polynomial_homogeneous.valuation_radical_condition.integral_degree_bound
