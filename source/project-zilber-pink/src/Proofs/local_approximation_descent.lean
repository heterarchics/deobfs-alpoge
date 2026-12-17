import Proofs.sieve_bilinear_implication_chain
import Proofs.trivial_opaque_instance

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open bounded_height_framework.E.sieve_parameter_context (indicator_nonneg_real primrec_fst_of_tuple)
open bounded_height_framework.E (integer_valued_function bounded_prime_predicate transformed_process)
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions

private theorem loc_zero_for_finite_type_family {σ : Type} [Fintype σ] (Z : σ → integer_valued_function) : bounded_prime_predicate Z Z 0 := by
  simp [bounded_prime_predicate, probabilistic_independence_bounds.probability_x]

private theorem loc_preserved_under_phi {σ τ : Type} [Fintype σ] (φ : (σ → ℤ) → τ → ℤ) (Z : σ → integer_valued_function)
    (one_point_weighted_sum_probabilistic_independence_bounds : ∀ α, probabilistic_independence_bounds.Loc (Z α)) (β : τ) : probabilistic_independence_bounds.Loc (primrec_fst_of_tuple φ Z β) :=
  (probabilistic_independence_bounds.Loc.iInf_mem_x one_point_weighted_sum_probabilistic_independence_bounds).comp fun v => φ v β

theorem local_approximation_properties_hold_main_implication_chain_2 : prop_j_sieve_bilinear_intersection_axioms := by
  intro X _ _ _ σ _ Z pt one_point_weighted_sum_probabilistic_independence_bounds
  obtain ⟨-, -, -, -, h_covariance_2, -, -, -, -, h_extra_63, hComp, -, -, -, -, -, -, -, -, -, -, -, -, h_axioms_conj, h_theta_transform_4,
    -, -, -, -, -⟩ := E.sieve_parameter_context.trivial_opaque_structure_instance.var
  refine ⟨⟨1, ?_, by simp⟩, ?_, ?_, ?_⟩
  · exact loc_zero_for_finite_type_family Z
  · rintro φ p δ p' δ' ⟨g, hg, hd⟩ hp hδ
    exact ⟨g, le_trans hg hp, hd.trans hδ⟩
  · rintro φ φ' p δ p' δ' ⟨g, hg, hd⟩ ⟨g', hg', hd'⟩
    refine ⟨g * g', ?_, ?_⟩
    · have h1 : bounded_prime_predicate (transformed_process g (transformed_process g' Z)) (transformed_process g (primrec_fst_of_tuple φ' Z)) p' :=
        h_extra_63 _ _ _ g (fun α => (one_point_weighted_sum_probabilistic_independence_bounds α).loc_action g') (loc_preserved_under_phi φ' Z one_point_weighted_sum_probabilistic_independence_bounds) hg'
      have h2 : bounded_prime_predicate (primrec_fst_of_tuple φ' (transformed_process g Z)) (primrec_fst_of_tuple φ' (primrec_fst_of_tuple φ Z)) p :=
        h_covariance_2 (transformed_process g Z) (primrec_fst_of_tuple φ Z) p hg fun β v => φ' v β
      rw [hComp, add_comm]
      exact h_theta_transform_4 _ _ _ _ _ h1 h2
    · calc dist ((g * g') • pt) pt ≤ dist (g • g' • pt) (g • pt) + dist (g • pt) pt := by
            rw [mul_smul]; exact dist_triangle _ _ _
        _ = dist (g' • pt) pt + dist (g • pt) pt := by rw [_root_.dist_smul]
        _ ≤ δ + δ' := by linarith
  · rintro φ p δ nonvanishing_specialization_derivation_wronskian_galois_invariance ⟨g, hg, hd⟩
    refine ⟨g, hg, ?_⟩
    calc dist (g • nonvanishing_specialization_derivation_wronskian_galois_invariance) nonvanishing_specialization_derivation_wronskian_galois_invariance ≤ dist (g • nonvanishing_specialization_derivation_wronskian_galois_invariance) (g • pt) + (dist (g • pt) pt + dist pt nonvanishing_specialization_derivation_wronskian_galois_invariance) :=
          (dist_triangle _ _ _).trans (by gcongr; exact dist_triangle _ _ _)
      _ = dist nonvanishing_specialization_derivation_wronskian_galois_invariance pt + (dist (g • pt) pt + dist pt nonvanishing_specialization_derivation_wronskian_galois_invariance) := by rw [_root_.dist_smul]
      _ ≤ δ + 2 * dist pt nonvanishing_specialization_derivation_wronskian_galois_invariance := by rw [dist_comm nonvanishing_specialization_derivation_wronskian_galois_invariance pt]; linarith

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
