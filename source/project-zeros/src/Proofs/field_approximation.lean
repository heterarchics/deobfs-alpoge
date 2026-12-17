module
public import Proofs.shifted_derivative_independence
public import Proofs.galois_approximation_properties
public import Proofs.field_main_existence
public import Proofs.stabilizer_distance_bound
public import Proofs.field_component_bound
public import Proofs.crt_decomposition
public import Proofs.polynomial_growth_bounds
public import Proofs.multi_index_distance_bound_2
public import Proofs.bilinear_form_independence_2
public import Proofs.field_sieve_approximation_3

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : main_construction_data_additive_combinatorics_sieve L} {c c₁ k : ℕ} {κ : Type} [Fintype κ]
  [DecidableEq κ] {bounding_function_computation_height_and_lattice_definitions : κ → ℕ} [∀ α, NeZero (bounding_function_computation_height_and_lattice_definitions α)] {rho_image_in_ball_2 : ℕ} [NeZero rho_image_in_ball_2]

namespace large_construction_data

def field_construction_matrix (D : large_construction_data w c c₁ k κ bounding_function_computation_height_and_lattice_definitions rho_image_in_ball_2) (X : κ × Fin D.N → product_finite_type → vec_mod_q w.D rho_image_in_ball_2) : w.W.M.F :=
  (w.multi_sieve_apply (fun i : κ × Fin D.N => D.approx_condition i.1) (fun i o => reduce_mod_n (bounding_function_computation_height_and_lattice_definitions i.1) (X i o)) ⊞₂
      (w.multi_sieve_apply (fun i : κ × Fin D.N => D.JB i.1) X ⊞₂ kernel_quotient_path_construction w.W (fun o i => quotient_mod_v (bounding_function_computation_height_and_lattice_definitions i.1) (D.v' i.1) (X i o)))) ⊞₂
    kernel_quotient_path_construction w.W (fun o i => split_with_pre_reduce w.m0 (D.M i.1) D.v₁ (bounding_function_computation_height_and_lattice_definitions i.1) (X i o))

end large_construction_data

open Classical in
theorem large_construction_data.main_approximation_existence_field_galois_approximation (hH : uniform_nonempty_property L) (hR : local_uniqueness_property L) (h_aux_construction_prop : auxiliary_construction_property_field_galois_approximation L) :
    ∃ cG : ℕ, ∀ {w : main_construction_data_additive_combinatorics_sieve L} {c c₁ k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] {bounding_function_computation_height_and_lattice_definitions : κ → ℕ}
      [∀ α, NeZero (bounding_function_computation_height_and_lattice_definitions α)] {rho_image_in_ball_2 : ℕ} [NeZero rho_image_in_ball_2] (D : large_construction_data w c c₁ k κ bounding_function_computation_height_and_lattice_definitions rho_image_in_ball_2), cG ≤ c₁ → 20 * c₁ + 2 ≤ k →
      k * c₁ + 1 ≤ c →
    ∀ X : κ × Fin D.N → product_finite_type → vec_mod_q w.D rho_image_in_ball_2, uniform_random_variable (fun o i => X i o) →
    ∃ (ŷ type_e : w.W.M.F) (tiling_type : Type) (_ : Fintype tiling_type) (Z : product_finite_type → tiling_type),
      uniform_random_variable (fun o => ((fun i => X i o), Z o)) ∧
      is_nonpositive_on_special_set ŷ ∧ ŷ.step_mean = 0 ∧ stabilizer_of_coloring (fun o i => X i o) ŷ ∧
      dist (D.field_construction_matrix X) ŷ ≤ (D.scale_params_2.T ^ 5)⁻¹ * Real.sqrt (Fintype.card κ * D.N) ∧
      is_nonpositive_on_special_set type_e ∧ type_e.step_mean = 0 ∧ stabilizer_of_coloring Z type_e ∧
      w.approximation_sequence type_e (D.scale_params_2.T ^ cG) (D.g.β * D.scale_params_2.T ^ cG) (D.scale_params_2.T ^ 20)⁻¹ ∧
      (∀ p ∈ D.Ps, (w.pair_equiv_fin_mul p).b (ŷ ⊞₂ type_e) ((D.ν X).n p) ≤
        ∑ i : κ × Fin D.N, (D.s i.1 p * (Real.log (p.1.P : ℕ) + Real.log (Nat.card (D.ne_pair_subtype i.1)) + 3 * D.g.η) +
          200 * D.sc.n * Real.log (D.g.β * D.scale_params_2.T) * (D.g.β * Real.exp (D.iA i.1 * D.g.η)) / (p.1.P : ℕ)) +
        D.g.β / D.scale_params_2.T) ∧
      inner_product_form (ŷ ⊞₂ type_e) (D.build_matrix_field X) ≤ ∑ i : κ × Fin D.N, Real.log (Nat.card (D.ne_pair_subtype i.1)) +
        Fintype.card κ * D.N / D.scale_params_2.T ∧
      norm_from_origin (ŷ ⊞₂ type_e) ^ 2 ≤ D.scale_params_2.T ^ 9 := by
  obtain ⟨mod_Mprime_lift, hC⟩ := field_section_construction.main_large_establishment h_aux_construction_prop
  obtain ⟨cF, hF⟩ := field_section_construction.field_component_bound hH hR
  obtain ⟨vec_to_int, left_kernel_of_one_minus_eps⟩ := field_section_construction.lift_junction_with hH (max (max mod_Mprime_lift cF) 20)
  refine ⟨max (max vec_to_int (4 * max (max mod_Mprime_lift cF) 20 + 4)) (max mod_Mprime_lift cF), ?_⟩
  intro w c c₁ k κ _ _ bounding_function_computation_height_and_lattice_definitions _ rho_image_in_ball_2 _ D power_series_homogenized_eval hk hc X hX
  set a := max (max mod_Mprime_lift cF) 20 with a_norm_sq
  have h_extra_6 : vec_to_int ≤ c₁ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) power_series_homogenized_eval
  have ha4 : 4 * a + 4 ≤ c₁ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) power_series_homogenized_eval
  have h_witness_62 : mod_Mprime_lift ≤ c₁ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) power_series_homogenized_eval
  have hcF : cF ≤ c₁ := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) power_series_homogenized_eval
  have h_a_lower_bound : 20 ≤ a := le_max_right _ _
  have intertwining_structured_decomposition_partition_2 : mod_Mprime_lift ≤ a := le_trans (le_max_left _ _) (le_max_left _ _)
  have haF : cF ≤ a := le_trans (le_max_right _ _) (le_max_left _ _)
  haveI := field_section_construction.m0_ne_zero D
  obtain ⟨s, s₁, sU, hs, h₁, hU⟩ := field_section_construction.exists_good_trivial_enlarged D a h_a_lower_bound ha4 hk
  have hs' := hs
  obtain ⟨-, hsn, -, hsY, h_mul_le_26, -, -, orthogonal_bracket_yields_scalar, h_rs_bound⟩ := hs'
  have hsn' : s.n = D.sc.n := hsn.trans D.scaled_config_compat.2.1
  have h_y_eq : s.Y = D.sc.Y := hsY.trans D.scaled_config_compat.2.2.2.1
  have h_analytic_at_5 : sU.e = s.T ^ 2 * s.e := hU.2.2.2.2.2.2.1
  obtain ⟨approx_condition, JB, h_approx_cond_4, J, comap_eq_p, hJB⟩ := left_kernel_of_one_minus_eps D h_extra_6 hk hc s s₁ hs h₁
  have bound_holds := field_section_construction.main_distance_bound_field_section_construction D h_a_lower_bound hs h₁ hU approx_condition JB h_approx_cond_4 J
  have h_build_mf_eq := main_construction_data_additive_combinatorics_sieve.product_dist_bound_additive_combinatorics_sieve (w := w) s s₁ D.g D.σ (fun i : κ × Fin D.N => D.amf_construction i.1)
    (fun i => D.iA i.1) (fun i => D.exponential_map_definition i.1) (m0 := w.m0) (v₁ := D.v₁) (q := rho_image_in_ball_2) (M := fun i => D.M i.1)
    (v' := fun i => D.v' i.1) (bounding_function_computation_height_and_lattice_definitions := fun i => bounding_function_computation_height_and_lattice_definitions i.1)
    (fun i => by rw [D.bounding_formula i.1]; simp only [large_construction_data.M, large_construction_data.N₀]; ring) (fun i => D.rho_image_in_ball i.1)
    (fun i => approx_condition i.1) (fun i => JB i.1) (fun i => J i.1) (ρ := 50 * s.e + 50 * sU.e)
    (fun i Y hY => bound_holds i.1 Y hY) X hX
  obtain ⟨tiling_type, coeff_zero_eq, Z, type_e, hXZ, h_integral, h_ae_linear, h_witness_52, local_smoothness, h_finite_dim_field, hSn, hSA, h_exists_bound_2⟩ :=
    hC D h_witness_62 hk hc s hsn' h_y_eq h_mul_le_26 (main_construction_data_additive_combinatorics_sieve.full_approximation_property_field_sieve_construction.mono w intertwining_structured_decomposition_partition_2 h_rs_bound) J X hX
  have mono_bound_result := hF D hcF hk hc s hsn' h_y_eq h_mul_le_26 (main_construction_data_additive_combinatorics_sieve.full_approximation_property_field_sieve_construction.mono w haF h_rs_bound) J X hX
  obtain ⟨h_13, integrality_result, primitive_recursive_primitive_recursive_approximation_3, h_y_pow_ne_zero⟩ := field_section_construction.main_construction_properties_field_section_construction D (by omega) hk h_mul_le_26 J X hX
  have hswap := main_construction_data_additive_combinatorics_sieve.commute_conditional_exp_residual_S w (fun i : κ × Fin D.N => J i.1) (field_section_construction.reindex_X_x D X)
    (fun i o => D.residue_map_algebraic_independence_transformed_family X i o) Z type_e h_integral h_ae_linear ⟨h_witness_52, h_finite_dim_field⟩
  have h_sc_lower_bound : (100 : ℝ) ≤ D.scale_params_2.T := D.scale_params_2.sc_T_lower_bound
  have hρ : 50 * s.e + 50 * sU.e ≤ (D.scale_params_2.T ^ 5)⁻¹ := by
    rw [h_analytic_at_5, orthogonal_bracket_yields_scalar, h_mul_le_26]
    have last_component_8 : 0 < D.scale_params_2.T ^ a := by positivity
    have house_pow_le_pow_house : D.scale_params_2.T ^ 8 ≤ D.scale_params_2.T ^ a := pow_le_pow_right₀ (by linarith) (by omega)
    have h3 : (50 + 50 * D.scale_params_2.T ^ 2) * D.scale_params_2.T ^ 5 ≤ D.scale_params_2.T ^ 8 := by
      have : 50 + 50 * D.scale_params_2.T ^ 2 ≤ D.scale_params_2.T ^ 3 := by nlinarith
      calc (50 + 50 * D.scale_params_2.T ^ 2) * D.scale_params_2.T ^ 5 ≤ D.scale_params_2.T ^ 3 * D.scale_params_2.T ^ 5 :=
            mul_le_mul_of_nonneg_right this (by positivity)
        _ = D.scale_params_2.T ^ 8 := by ring
    rw [show 50 * (D.scale_params_2.T ^ a)⁻¹ + 50 * (D.scale_params_2.T ^ 2 * (D.scale_params_2.T ^ a)⁻¹) =
        (50 + 50 * D.scale_params_2.T ^ 2) / D.scale_params_2.T ^ a by ring, div_le_iff₀ last_component_8, inv_mul_eq_div,
      le_div_iff₀ (by positivity)]
    linarith
  refine ⟨w.product_over_indexed_galois_families (fun i : κ × Fin D.N => J i.1) (field_section_construction.reindex_X_x D X) ⊞₂
      kernel_quotient_path_construction w.W (fun o i => D.residue_map_algebraic_independence_transformed_family X i o), type_e, tiling_type, coeff_zero_eq, Z, hXZ, h_13, integrality_result, primitive_recursive_primitive_recursive_approximation_3, ?_, h_witness_52, local_smoothness, h_finite_dim_field,
      hSA _ (le_trans (le_max_left _ _) (le_max_right _ _)), ?_, ?_, ?_⟩
  · have e1 : D.field_construction_matrix X = (w.multi_sieve_apply (fun i : κ × Fin D.N => approx_condition i.1) (fun i o => reduce_mod_n (bounding_function_computation_height_and_lattice_definitions i.1) (X i o)) ⊞₂
          (w.multi_sieve_apply (fun i : κ × Fin D.N => JB i.1) X ⊞₂ kernel_quotient_path_construction w.W (fun o i => quotient_mod_v (bounding_function_computation_height_and_lattice_definitions i.1) (D.v' i.1) (X i o)))) ⊞₂
        kernel_quotient_path_construction w.W (fun o i => split_with_pre_reduce w.m0 (D.M i.1) D.v₁ (bounding_function_computation_height_and_lattice_definitions i.1) (X i o)) := by
      simp only [large_construction_data.field_construction_matrix, main_construction_data_additive_combinatorics_sieve.multi_sieve_apply, comap_eq_p, hJB]
    rw [e1]
    refine h_build_mf_eq.trans ?_
    rw [Fintype.card_prod, Fintype.card_fin]
    push_cast
    exact mul_le_mul_of_nonneg_right hρ (Real.sqrt_nonneg _)
  · intro p hp
    rw [hswap]
    exact h_exists_bound_2 p hp
  · rw [hswap]
    have h := main_construction_data_additive_combinatorics_sieve.distance_bound_with_log_card w (fun i : κ × Fin D.N => J i.1) (field_section_construction.reindex_X_x D X)
      (fun i o => D.residue_map_algebraic_independence_transformed_family X i o) Z type_e h_integral h_ae_linear ⟨h_witness_52, h_finite_dim_field⟩ D.N₀ (θ := 1 / s.T) mono_bound_result
    clear hC hF left_kernel_of_one_minus_eps bound_holds h_build_mf_eq
    rw [h_mul_le_26] at h
    refine (le_of_eq rfl).trans (h.trans (le_of_eq ?_))
    simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin]
    push_cast
    ring
  · rw [hswap, main_construction_data_additive_combinatorics_sieve.variance_decomposition_field_galois_approximation w (fun i : κ × Fin D.N => J i.1) (field_section_construction.reindex_X_x D X)
      (fun i o => D.residue_map_algebraic_independence_transformed_family X i o) Z type_e h_integral h_ae_linear ⟨h_witness_52, h_finite_dim_field⟩]
    have h0 := norm_nonneg_normed_cone_structure_3 type_e
    have z_sub_x_ne_zero : norm_from_origin type_e ^ 2 ≤ D.scale_params_2.T ^ 8 := by
      calc norm_from_origin type_e ^ 2 ≤ (D.scale_params_2.T ^ 4) ^ 2 := pow_le_pow_left₀ h0 hSn 2
        _ = D.scale_params_2.T ^ 8 := by ring
    linarith

end additive_combinatorics_sieve.Field.field_galois_approximation
