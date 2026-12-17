import Proofs.sieve_bilinear_implication_chain
import Proofs.q_power_monotonicity

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions
open bounded_height_framework.E (integer_valued_function bounded_prime_predicate transformed_process)
open bounded_height_framework.E.sieve_parameter_context (primrec_fst_of_tuple)

namespace injective_reindexing_preserves_approximation

private theorem pullback_invariance_is_good_homogeneous {σ τ C : Type} (f : τ → σ)
    (Z : σ × C → integer_valued_function) (p : ℝ) :
    bounded_prime_predicate (transformed_process 1 (Z ∘ Prod.map f id)) (primrec_fst_of_tuple (fun v => v ∘ Prod.map f id) Z) ((0 : ℕ) * p) := by
  have h : ∀ ω, ¬∃ x, transformed_process 1 (Z ∘ Prod.map f id) x ω ≠ primrec_fst_of_tuple (fun v => v ∘ Prod.map f id) Z x ω := by
    rintro ω ⟨x, hx⟩
    refine hx ?_
    simp only [transformed_process, primrec_fst_of_tuple, probabilistic_independence_bounds.action_fix_iff_stabilizer.mpr (one_mem _)]
    rfl
  simp only [bounded_prime_predicate, Nat.cast_zero, zero_mul]
  exact (probabilistic_independence_bounds.independent_family_measure.probability_of_false_event h).le

end injective_reindexing_preserves_approximation

theorem opaque_prop_f_holds : prop_f_sieve_bilinear_intersection_axioms := by
  intro embedding_bounds_implies_sieve_2 embedding_exists_alias_2 prop_d_main_chain prop_e_bilinear A n K hK σ _ _ _ τ _ _ _ f Z a b y e i c one_point_weighted_sum_probabilistic_independence_bounds hf hint hab
    house_zero_eq_zero_house_function_and_theta_polynomials hrep
  have hrows := (prop_e_bilinear K).1 σ
  have hsub : K.lie_algebra_data Z (K.row_at_label σ ∘ f) b y e i c := by
    have h := (prop_d_main_chain K hK (Z ∘ Prod.map f id) (K.row_at_label τ)).carry Z (fun v => v ∘ Prod.map f id)
      (K.row_at_label σ ∘ f) 1 b y e i 0 c (fun _ => one_point_weighted_sum_probabilistic_independence_bounds _) (injective_reindexing_preserves_approximation.pullback_invariance_is_good_homogeneous f Z _)
      (hrows.comp f hf hint) hrep
    rwa [one_smul] at h
  refine ⟨hsub.1, (embedding_bounds_implies_sieve_2 K.S).mono hsub.2 le_rfl fun P hP h_mem_5 => ⟨hrows.frame P, fun E hE => ?_⟩⟩
  rw [((embedding_exists_alias_2 K.S P (K.row_at_label σ) E hP (hrows.frame P) hE.1).sub f a b hf hab house_zero_eq_zero_house_function_and_theta_polynomials).2]
  exact h_mem_5.2 E hE

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
