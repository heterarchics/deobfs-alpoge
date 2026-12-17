module

public import Proofs.filtration_measure_construction
public import Proofs.sum_preservation_bounds
public import Proofs.lattice_pairing_reduction
public import Proofs.isometry_predicate_property
public import Proofs.kernel_equivariance_local
public import Proofs.independence_factorization
public import Proofs.conditional_expectation
public import Proofs.probabilistic_independence_bounds_4

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.approximation_error_and_height_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem bounded_degree_approximation_approximation_error_and_height_bounds (hH : field_galois_approximation.uniform_nonempty_property L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ F : E.filtration_data_diophantine_approximation_main_10, E.closeness_condition F.m F.r (E.Z ^ k')⁻¹ (E.weighted_step_function F.v) →
      E.S.b F.top_element_construction_elements_and_measures (E.S.base_point F.sigma_plus_vertex) ≤ E.S.b F.top_element_construction_elements_and_measures (E.S.base_point (E.weighted_sum_motive F.σ F.r F.X.select_vector)) + E.g.β * (E.Z ^ k)⁻¹ := by
  intro k
  refine ⟨0, 0, ?_⟩
  intro E _ F _
  haveI : E.w.W.IsDense := E.w.is_dense_field_ext
  have hU := F.X.unit_interval_measure
  have h_subset_orbit : uniform_random_variable F.X.select_vector :=
    entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure.indep_fst (E := F.X.select_vector) (E' := fun ω => (F.X.V ω, F.X.A ω, F.X.U ω)) hU
  have hR : uniform_random_variable fun ω => (F.X.V ω, F.X.A ω, F.X.U ω) :=
    entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure.pair_independent_snd (E := F.X.select_vector) (E' := fun ω => (F.X.V ω, F.X.A ω, F.X.U ω)) hU
  have hV : uniform_random_variable F.X.V :=
    entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure.indep_fst (E := F.X.V) (E' := fun ω => (F.X.A ω, F.X.U ω)) hR
  have hIR : entropy_decomposition_determinant.probabilistic_independence_bounds.Indep F.X.select_vector fun ω => (F.X.V ω, F.X.A ω, F.X.U ω) :=
    (indep_pair_iff_probabilistic_independence_bounds_3.mp hU).2.2
  have hI : entropy_decomposition_determinant.probabilistic_independence_bounds.Indep F.X.select_vector F.X.V :=
    hIR.mono (fun _ _ h => h) (fun _ _ h => congrArg Prod.fst h)
  have h_proper_action_9 : uniform_random_variable (shifted_pair F.X.V F.X.select_vector) :=
    indep_pair_iff_probabilistic_independence_bounds_3.mpr ⟨hV, h_subset_orbit, hI.symm⟩
  have h_main_2 : chain_and_tails_property E.w E.sc E.nat_matrix_to_real E.B F.m (E.weighted_step_function F.v) :=
    ⟨F.h_param_constraint.1, F.h_param_constraint.2.1, E.g, E.beta_T_bounds, E.beta_times_t_le_b_2, F.h_param_constraint.2.2.2.1⟩
  have h_nonpos_on_set : is_nonpositive_on_special_set F.top_element_construction_elements_and_measures := E.ℛ.apply_satisfies F.X.select_vector h_main_2 F.h_param_constraint.2.2.2.2 h_subset_orbit
  have h_transfer_3 : stabilizer_of_coloring F.X.select_vector F.top_element_construction_elements_and_measures := E.ℛ.fix F.X.select_vector h_main_2 F.h_param_constraint.2.2.2.2 h_subset_orbit
  have hres : ∀ j : ℕ, measurable_wrt (E.lift_to_power (j + 1) F.X.select_vector) F.X.select_vector := by
    intro j o o' h
    exact congrArg (fun x : vec_mod_q E.w.D F.S.Ω =>
      basis_repr_to_zmod (E.w.basis_poly_term 1) (E.P ^ (j + 1)) (E.w.twisted_module_map 1 (fun _ => x) o)) h
  have h_loc_all : ∀ j : ℕ, Loc (E.lift_to_power (j + 1) F.X.select_vector) := fun j => h_subset_orbit.1.pair_relation_base (hres j)
  have h_nonpos_on_special_11 : is_nonpositive_on_special_set (E.weighted_sum_motive F.σ F.r F.X.select_vector) :=
    additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.sum_preservation_properties.preserved_under_sum_sum_preservation_properties_2 E.w _ fun j _ =>
      ((additive_combinatorics_sieve.Field.field_galois_approximation.to_is_integral (h := E.w.tomasking_structure) (h_loc_all j)).smul _).apply_satisfies
  have stabilizer_fixed_5 : stabilizer_of_coloring F.X.select_vector (E.weighted_sum_motive F.σ F.r F.X.select_vector) :=
    additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.sum_preservation_properties.preserved_under_sum_sum_preservation_properties_3 E.w _ fun j _ =>
      entropy_decomposition_determinant.probabilistic_independence_bounds.sieve_projection_bounds.scalar_mul_preserves_vanishing ((W_Z_satisfies_predicate (h_loc_all j)).mono (hres j)) _
  set t : ℝ≥0 := (F.σ 0).toNNReal with ht
  have hu : additive_combinatorics_sieve.Field.field_galois_approximation.field_surj_onto E.w.tomasking_structure (t • kernel_quotient_path_construction E.w.W F.X.V) :=
    (additive_combinatorics_sieve.Field.field_galois_approximation.to_is_integral (h := E.w.tomasking_structure) hV.1).smul t
  obtain ⟨u', hu', h_le_two_s_minus_t, -, transition_bound⟩ := spectral_character_approximation.dense_embedding_data.complement_pair_existence (h := E.w.tomasking_structure) h_proper_action_9 t
  have key := E.S.bilinear_shift_identity hu hu' h_le_two_s_minus_t (transition_bound _ h_nonpos_on_special_11 stabilizer_fixed_5) (transition_bound _ h_nonpos_on_set h_transfer_3) h_nonpos_on_special_11.step_mean h_nonpos_on_set.step_mean
  have hip : inner_product_form F.top_element_construction_elements_and_measures (t • kernel_quotient_path_construction E.w.W F.X.V) = 0 := by
    rw [inner_smul_right_normed_cone_structure, (indep_conditional_expectation_orthogonality hI h_transfer_3).2, mul_zero]
  have hpos : 0 ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    have h_z_nonneg : (0 : ℝ) < E.Z := lt_of_lt_of_le (by norm_num) E.lower_bound_z
    exact mul_nonneg E.g.beta_pos_x.le (inv_nonneg.mpr (pow_pos h_z_nonneg k).le)
  show E.S.b F.top_element_construction_elements_and_measures (E.S.base_point (E.weighted_sum_motive F.σ F.r F.X.select_vector ⊞₂ t • kernel_quotient_path_construction E.w.W F.X.V)) ≤ _
  rw [key, hip]
  linarith

end spectral_character_approximation.main_structure_spectral_character_approximation.approximation_error_and_height_bounds

end
