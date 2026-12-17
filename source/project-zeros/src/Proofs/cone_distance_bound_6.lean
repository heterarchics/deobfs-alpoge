module
public import Proofs.lattice_approximation_data
public import Proofs.height_bound_existence
public import Proofs.perturbed_square_decay
public import Proofs.energy_decay_lattice_bound
public import Proofs.lattice_distance_bound
public import Proofs.residual_geodesic_bound
public import Proofs.lattice_pairing_reduction
public import Proofs.frobenius_operator_estimate
public import Proofs.swap_inequality_bound
public import Proofs.quadratic_form_increment

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace spectral_character_approximation.lattice_approximation_and_height_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem main_inequality_bound_lattice_approximation_and_height_bounds : ∃ K : ℝ, 1 ≤ K ∧ ∀ (w : main_construction_data_additive_combinatorics_sieve L) (sc : sieve_parameter_context) (g : Parameters) (c : ℕ) (σ₀ : Type) [Fintype σ₀]
    [DecidableEq σ₀] (witt_vector_root_data hp_decomp : Type) [Fintype witt_vector_root_data] [DecidableEq witt_vector_root_data] [Fintype hp_decomp] [DecidableEq hp_decomp] (N : ℕ) [NeZero N]
    (reindexed_Q : σ₀ ⊕ Unit → ℕ) [∀ γ, NeZero (reindexed_Q γ)] (C : Type) [Fintype C] [DecidableEq C] (cp : ext_group_action_structure w.toExt)
    (p : place_type_measure_minkowski_constructions L) (S : dense_embedding_data w.tomasking_structure cp p) (Q : main_construction_data_lattice_approximation_and_height_bounds w sc g c σ₀ witt_vector_root_data hp_decomp N reindexed_Q C S),
    inner_product_form (S.residual_map (Q.xs Q.D.c₀)) (S.residual_map (Q.us Q.D.c₀)) ≤
      inner_product_form (S.residual_map (Q.xs Q.D.c₀)) (S.residual_map Q.u') + K * Q.combined_structural_conditions_analytic_coordinate_subalgebra ^ K * (Q.lattice_height_bound + sc.T⁻¹) ^ ((1 : ℝ) / 8) := by
  obtain ⟨K₁, hK₁, h₁⟩ := existence_of_K_bound (L := L)
  obtain ⟨K₂, hK₂, h₂⟩ := exists_K_decay_estimate (L := L)
  obtain ⟨K₃, hK₃, h₃⟩ := uniform_constant_exists_lattice_approximation_and_height_bounds_2 (L := L)
  refine ⟨K₁ + K₂ + K₃, by linarith, ?_⟩
  intro w sc g c σ₀ i_two_ge_one alpha_plus_three_le_two_pow_i_two witt_vector_root_data hp_decomp index_type_d_lower_bound_one k_times_index_type_d_bounded_by choice_cubic_bound divides_power_of_two N k_times_bounded_by_power_of_two reindexed_Q choice_triple_product_bound_choice_cardinality_bounds_3 C gamma_two_lower_bound_one gamma2_upper_bound_by_two_pow_I2 cp p S Q
  have hj := h₁ w sc g c σ₀ witt_vector_root_data hp_decomp N reindexed_Q C cp p S Q
  set e : ℝ := (Q.lattice_height_bound + sc.T⁻¹) ^ ((1 : ℝ) / 8) with he
  have hT : 0 ≤ sc.T⁻¹ := inv_nonneg.2 (by linarith [sc.sc_T_lower_bound])
  have he0 : 0 ≤ e := Real.rpow_nonneg (by linarith [Q.nonneg_7]) _
  have one_point_weighted_sum_probabilistic_independence_bounds : ∀ k : ℝ, k ≤ K₁ + K₂ + K₃ → Q.combined_structural_conditions_analytic_coordinate_subalgebra ^ k ≤ Q.combined_structural_conditions_analytic_coordinate_subalgebra ^ (K₁ + K₂ + K₃) := fun k hk =>
    Real.rpow_le_rpow_of_exponent_le Q.h_structural_cond hk
  have h_z_nonneg : 0 ≤ Q.combined_structural_conditions_analytic_coordinate_subalgebra ^ (K₁ + K₂ + K₃) := Real.rpow_nonneg (by linarith [Q.h_structural_cond]) _
  have hb₁ : K₁ * Q.combined_structural_conditions_analytic_coordinate_subalgebra ^ K₁ * e ≤ K₁ * Q.combined_structural_conditions_analytic_coordinate_subalgebra ^ (K₁ + K₂ + K₃) * e :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (one_point_weighted_sum_probabilistic_independence_bounds _ (by linarith)) (by linarith)) he0
  have hs : inner_product_form Q.iterate_D_from_D Q.iterate_E_from_E ≤ inner_product_form (S.residual_map (Q.xs Q.D.c₀)) (S.residual_map Q.u') + (K₂ + K₃) * Q.combined_structural_conditions_analytic_coordinate_subalgebra ^ (K₁ + K₂ + K₃) * e := by
    rcases Q.reduced_matrix_construction with ha | ha
    · have h := h₂ w sc g c σ₀ witt_vector_root_data hp_decomp N reindexed_Q C cp p S Q ha
      have hb : K₂ * Q.combined_structural_conditions_analytic_coordinate_subalgebra ^ K₂ * e ≤ K₂ * Q.combined_structural_conditions_analytic_coordinate_subalgebra ^ (K₁ + K₂ + K₃) * e :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (one_point_weighted_sum_probabilistic_independence_bounds _ (by linarith)) (by linarith)) he0
      have h3 : 0 ≤ K₃ * Q.combined_structural_conditions_analytic_coordinate_subalgebra ^ (K₁ + K₂ + K₃) * e := mul_nonneg (mul_nonneg (by linarith) h_z_nonneg) he0
      nlinarith
    · have h := h₃ w sc g c σ₀ witt_vector_root_data hp_decomp N reindexed_Q C cp p S Q ha
      have hb : K₃ * Q.combined_structural_conditions_analytic_coordinate_subalgebra ^ K₃ * e ≤ K₃ * Q.combined_structural_conditions_analytic_coordinate_subalgebra ^ (K₁ + K₂ + K₃) * e :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (one_point_weighted_sum_probabilistic_independence_bounds _ (by linarith)) (by linarith)) he0
      have h2 : 0 ≤ K₂ * Q.combined_structural_conditions_analytic_coordinate_subalgebra ^ (K₁ + K₂ + K₃) * e := mul_nonneg (mul_nonneg (by linarith) h_z_nonneg) he0
      nlinarith
  nlinarith

end spectral_character_approximation.lattice_approximation_and_height_bounds
