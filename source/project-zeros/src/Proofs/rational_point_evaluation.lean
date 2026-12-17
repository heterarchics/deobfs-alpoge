module

public import Proofs.shear_matrix_equidistribution
public import Proofs.projection_orth_decomp
public import Proofs.lattice_discriminant_bounds
public import Proofs.step_projection_volume
public import Proofs.admissible_density_projection

@[expose] public section

open scoped NNReal

noncomputable section

namespace spectral_character_approximation.canonical_submodule_pair.good_point_evaluation_properties

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

theorem nonzero_rational_pair_from_condition {k : ℕ} {ν : Fin k → ℤ} {q : ℤ × ℤ} (hq : good_point_condition_predicate_height_bounds ν q) :
    (((q.1 : ℚ), (q.2 : ℚ)) : ℚ × ℚ) ≠ 0 := by
  intro h
  have h1 : (q.1 : ℚ) = 0 := congrArg Prod.fst h
  have h2 : (q.2 : ℚ) = 0 := congrArg Prod.snd h
  have e1 : q.1 = 0 := by exact_mod_cast h1
  have e2 : q.2 = 0 := by exact_mod_cast h2
  have := hq.1
  rw [e1, e2] at this
  simp at this

theorem evaluation_equality_for_valid_points {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {Γ : Type} [Fintype Γ] {k : ℕ} {ν : Fin k → ℤ}
    (hν : Function.Injective ν) {pt nonvanishing_specialization_derivation_wronskian_galois_invarian : ℤ × ℤ} (existence_special_eigenvector : good_point_condition_predicate_height_bounds ν pt) (h_witt_cond : good_point_condition_predicate_height_bounds ν nonvanishing_specialization_derivation_wronskian_galois_invarian)
    (t : ℝ≥0) (R : ℕ) (z : Fin k → approximation_data_field_sieve_construction w Γ) (X : product_finite_type → Γ) :
    norm_from_origin ((construct_approximating_family hν t R z X).mk_step_function_data.support_pair ((pt.1 : ℚ), (pt.2 : ℚ))).is_rat_of =
      norm_from_origin ((construct_approximating_family hν t R z X).mk_step_function_data.support_pair ((nonvanishing_specialization_derivation_wronskian_galois_invarian.1 : ℚ), (nonvanishing_specialization_derivation_wronskian_galois_invarian.2 : ℚ))).is_rat_of := by
  have hm : top_val (w.A.M.Sub Unit) = 1 := submodule_index_one w.A
  set D := construct_approximating_family hν t R z X
  have s1 := step_function_structure_entropy_decomposition_determinant.proj_norm_sq_decomp hm (D.mk_step_function_data.support_pair ((pt.1 : ℚ), (pt.2 : ℚ)))
  have s2 := step_function_structure_entropy_decomposition_determinant.proj_norm_sq_decomp hm (D.mk_step_function_data.support_pair ((nonvanishing_specialization_derivation_wronskian_galois_invarian.1 : ℚ), (nonvanishing_specialization_derivation_wronskian_galois_invarian.2 : ℚ)))
  rw [← matrix_step_filtration_foundations.step_function_structure_matrix_step_filtration_foundations.self_discriminant_is_square _ (nonzero_rational_pair_from_condition existence_special_eigenvector), matrix_step_filtration_foundations.matrix_step_function_data_structure.equals_sum D (nonzero_rational_pair_from_condition existence_special_eigenvector)] at s1
  rw [← matrix_step_filtration_foundations.step_function_structure_matrix_step_filtration_foundations.self_discriminant_is_square _ (nonzero_rational_pair_from_condition h_witt_cond), matrix_step_filtration_foundations.matrix_step_function_data_structure.equals_sum D (nonzero_rational_pair_from_condition h_witt_cond)] at s2
  have hsq : norm_from_origin (D.mk_step_function_data.support_pair ((pt.1 : ℚ), (pt.2 : ℚ))).is_rat_of ^ 2 =
      norm_from_origin (D.mk_step_function_data.support_pair ((nonvanishing_specialization_derivation_wronskian_galois_invarian.1 : ℚ), (nonvanishing_specialization_derivation_wronskian_galois_invarian.2 : ℚ))).is_rat_of ^ 2 := by rw [s1, s2]
  exact (pow_left_inj₀ (norm_nonneg_normed_cone_structure_3 _) (norm_nonneg_normed_cone_structure_3 _) two_ne_zero).1 hsq

end spectral_character_approximation.canonical_submodule_pair.good_point_evaluation_properties
