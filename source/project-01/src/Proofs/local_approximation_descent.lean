import Proofs.sieve_bilinear_implication_chain
import Proofs.trivial_opaque_instance

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.bounded_height_number_field_conditions
open bounded_height_framework_2.E.ultrafilter_limit_structure_reduction_valuation_roth (indicator_nonneg_real primrec_fst_of_tuple)
open bounded_height_framework_2.E (integer_valued_function exists_nonvanishing_homogeneous transformed_process)
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions

private theorem loc_zero_for_finite_type_family {σ : Type} [Fintype σ] (Z : σ → integer_valued_function) : exists_nonvanishing_homogeneous Z Z 0 := by
  simp [exists_nonvanishing_homogeneous, probabilistic_independence_bounds.probability_x]

private theorem loc_preserved_under_phi {σ τ : Type} [Fintype σ] (φ : (σ → ℤ) → τ → ℤ) (Z : σ → integer_valued_function)
    (morphism_evaluation_at_points : ∀ α, probabilistic_independence_bounds.Loc (Z α)) (β : τ) : probabilistic_independence_bounds.Loc (primrec_fst_of_tuple φ Z β) :=
  (probabilistic_independence_bounds.Loc.Sub_prod morphism_evaluation_at_points).comp fun v => φ v β

theorem local_approximation_properties_hold_main_implication_chain_2 : prop_j_sieve_bilinear_intersection_axioms := by
  intro X _ _ _ σ _ Z pt morphism_evaluation_at_points
  obtain ⟨-, -, -, -, h_covariance, -, -, -, -, h_extra_83, hComp, -, -, -, -, -, -, -, -, -, -, -, -, h_axioms_conj, h_theta_transform_5,
    -, -, -, -, -⟩ := E.ultrafilter_limit_structure_reduction_valuation_roth.trivial_opaque_structure_instance.var
  refine ⟨⟨1, ?_, by simp⟩, ?_, ?_, ?_⟩
  · exact loc_zero_for_finite_type_family Z
  · rintro φ p δ p' δ' ⟨g, hg, hd⟩ hp hδ
    exact ⟨g, le_trans hg hp, hd.trans hδ⟩
  · rintro φ φ' p δ p' δ' ⟨g, hg, hd⟩ ⟨g', hg', hd'⟩
    refine ⟨g * g', ?_, ?_⟩
    · have h1 : exists_nonvanishing_homogeneous (transformed_process g (transformed_process g' Z)) (transformed_process g (primrec_fst_of_tuple φ' Z)) p' :=
        h_extra_83 _ _ _ g (fun α => (morphism_evaluation_at_points α).loc_rename g') (loc_preserved_under_phi φ' Z morphism_evaluation_at_points) hg'
      have h2 : exists_nonvanishing_homogeneous (primrec_fst_of_tuple φ' (transformed_process g Z)) (primrec_fst_of_tuple φ' (primrec_fst_of_tuple φ Z)) p :=
        h_covariance (transformed_process g Z) (primrec_fst_of_tuple φ Z) p hg fun β v => φ' v β
      rw [hComp, add_comm]
      exact h_theta_transform_5 _ _ _ _ _ h1 h2
    · calc dist ((g * g') • pt) pt ≤ dist (g • g' • pt) (g • pt) + dist (g • pt) pt := by
            rw [mul_smul]; exact dist_triangle _ _ _
        _ = dist (g' • pt) pt + dist (g • pt) pt := by rw [_root_.dist_smul]
        _ ≤ δ + δ' := by linarith
  · rintro φ p δ nonvanishing_specialization_derivation_wronskian_galois_invarian ⟨g, hg, hd⟩
    refine ⟨g, hg, ?_⟩
    calc dist (g • nonvanishing_specialization_derivation_wronskian_galois_invarian) nonvanishing_specialization_derivation_wronskian_galois_invarian ≤ dist (g • nonvanishing_specialization_derivation_wronskian_galois_invarian) (g • pt) + (dist (g • pt) pt + dist pt nonvanishing_specialization_derivation_wronskian_galois_invarian) :=
          (dist_triangle _ _ _).trans (by gcongr; exact dist_triangle _ _ _)
      _ = dist nonvanishing_specialization_derivation_wronskian_galois_invarian pt + (dist (g • pt) pt + dist pt nonvanishing_specialization_derivation_wronskian_galois_invarian) := by rw [_root_.dist_smul]
      _ ≤ δ + 2 * dist pt nonvanishing_specialization_derivation_wronskian_galois_invarian := by rw [dist_comm nonvanishing_specialization_derivation_wronskian_galois_invarian pt]; linarith

end bounded_height_framework_2.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.bounded_height_number_field_conditions
