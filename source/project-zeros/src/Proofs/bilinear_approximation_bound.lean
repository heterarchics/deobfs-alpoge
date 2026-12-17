module

public import Proofs.sieve_construction
public import Proofs.bounded_automorphism_family
public import Proofs.field_degree_bound
public import Proofs.norm_triangle_estimate
public import Proofs.measurable_partition_fiber
public import Proofs.reduction_distance_bounds
public import Proofs.independent_sum_decompose
public import Proofs.lipschitz_entropy_lower_bound
public import Proofs.projection_orth_decomp

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.sieve_construction_and_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem bilinear_form_approximation_bound (hH : field_galois_approximation.uniform_nonempty_property L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ F : E.construction_parameters_structure, (F.M : ℝ) ≤ E.Z ^ κ → ∀ X₀ : product_finite_type → vec_mod_q E.w.D F.q,
      uniform_random_variable (fun ω => (X₀ ω, fun k => F.is_bounded_element_bounded_integer_matrix_constructions k ω)) →
      E.S.b (sieve_with_X0_def F X₀) (E.map_to_X_via_action (E.ℛ.sieve_map_definition F.constant_sigma_r F.q X₀ ⊞₂ base_sieve_def F)) - E.g.β * (E.Z ^ k)⁻¹ ≤
        E.S.b (sieve_with_X0_def F X₀) (E.map_to_X_via_action (sieve_with_X0_full_def F X₀)) := by
  intro κ k
  obtain ⟨c₁, hc₁⟩ := filtration_vanishing_and_bilinear_bound.property_q1_holds (L := L)
  obtain ⟨c₂, hc₂⟩ := filtration_vanishing_and_bilinear_bound.main_estimate_bound_norm_automorphism_bounds (L := L) κ
  refine ⟨c₁ + c₂ + κ + k + 8, ?_⟩
  intro E hE F hM X₀ hU
  classical
  have hcR : c₁ + c₂ + κ + k + 8 ≤ E.nat_matrix_to_real := hE.1
  have hZc : E.Z ^ (c₁ + c₂ + κ + k + 8) ≤ E.sc.T := hE.2.1
  have hm1 : 1 ≤ F.m := F.m_ge_one
  have hmn : F.m ≤ E.sc.n := F.m_le_n
  have hq₁ : spectral_character_approximation.is_admissible_packing E.w E.sc F.m F.q₁ := hc₁ E (hE.mono (by omega)) F
  have h_sep : norm_from_origin (sieve_with_X0_def F X₀) ≤ 2 * E.Z ^ κ * E.sc.T := hc₂ E (hE.mono (by omega)) F hM X₀ hU
  have h_x_nonneg : uniform_random_variable X₀ := independent_family_measure.indep_fst (E := X₀) (E' := fun ω k => F.is_bounded_element_bounded_integer_matrix_constructions k ω) hU
  have hXs : uniform_random_variable (fun ω k => F.is_bounded_element_bounded_integer_matrix_constructions k ω) := independent_family_measure.pair_independent_snd (E := X₀) (E' := fun ω k => F.is_bounded_element_bounded_integer_matrix_constructions k ω) hU
  have h_ae_linear := (indep_pair_iff_probabilistic_independence_bounds_3 (E := X₀) (E' := fun ω k => F.is_bounded_element_bounded_integer_matrix_constructions k ω)).mp hU |>.2.2
  have four_k_eq : ∀ k', uniform_random_variable (F.is_bounded_element_bounded_integer_matrix_constructions k') := (indep_pi_iff (E := F.is_bounded_element_bounded_integer_matrix_constructions)).mp hXs |>.1
  have to_witness : ∀ a : bounded_measurable_function L, bounded_measurable_function.is_pull_family E.g F.m a → spectral_character_approximation.chain_and_tails_property E.w E.sc E.nat_matrix_to_real E.B F.m a :=
    fun a h => ⟨hm1, hmn, E.g, E.beta_T_bounds, E.beta_times_t_le_b_2, h⟩
  have beta_ne_zero : 0 < E.g.β := E.g.beta_pos_x
  have jac_det_field : (1 : ℝ) ≤ E.Z := by linarith [E.lower_bound_z]
  have hA : ((E.A : ℝ≥0) : ℝ) = E.g.β * E.Z := Real.coe_toNNReal _ (by positivity)
  have h_poly_coeff_nonneg : (0 : ℝ) < (E.A : ℝ≥0) := by rw [hA]; positivity
  have h_z_pow_eq : F.constant_sigma_r = F.sigma_r_V + F.c := filtration_vanishing_and_bilinear_bound.decomposition_identity_norm_automorphism_bounds F
  have h_pull_family : bounded_measurable_function.is_pull_family E.g F.m F.constant_sigma_r := by
    refine main_energy_and_height_bounds.partition_weights_and_step_functions.step_function_family_is_simple E (fun τ j k' => ?_) (fun τ j k' => ?_) (fun τ j k' hk' => ?_)
    · simp only [main_structure_spectral_character_approximation.multi_pair_truncation]
      split_ifs
      · exact Real.toNNReal_le_one.mpr ((div_le_one h_poly_coeff_nonneg).mpr (F.filtration_bound k'))
      · exact zero_le
    · simp only [main_structure_spectral_character_approximation.multi_pair_truncation]
      split_ifs with h1 h2
      · exact Real.toNNReal_le_toNNReal (div_le_div_of_nonneg_right (F.sigma_antitone (Nat.le_succ k')) h_poly_coeff_nonneg.le)
      · exact absurd ⟨h1.1, h1.2.1, by omega⟩ h2
      · exact zero_le
      · exact le_refl _
    · simp only [main_structure_spectral_character_approximation.multi_pair_truncation]
      have : ¬ k' < F.r := by have := F.r_le; omega
      simp [this]
  have height_product_bound := to_witness _ (filtration_vanishing_and_bilinear_bound.g_applied_m F)
  have h_continuous_3 := to_witness _ (filtration_vanishing_and_bilinear_bound.bounded_automorphism_family_at_c F)
  have hTs := to_witness _ (filtration_vanishing_and_bilinear_bound.bounded_automorphism_family_at_s F)
  have w_matrix_bound : spectral_character_approximation.chain_and_tails_property E.w E.sc E.nat_matrix_to_real E.B F.m (F.sigma_r_V + F.c) := h_z_pow_eq ▸ to_witness _ h_pull_family
  have hd : dist (E.ℛ.sieve_map_definition F.constant_sigma_r F.q X₀) (E.ℛ.sieve_map_definition F.sigma_r_V F.q X₀ ⊞₂ E.ℛ.sieve_map_definition F.c F.q X₀) ≤ E.sc.e * E.sc.T ^ 2 := by
    rw [h_z_pow_eq]
    exact spectral_character_approximation.sieve_data_structure_spectral_character_approximation.dist_additivity_bound E.ℛ (by omega) height_product_bound h_continuous_3 w_matrix_bound F.adm h_x_nonneg
  have : E.w.W.IsDense := E.w.toExt.is_dense_field_ext
  have hsN : is_nonpositive_on_special_set (base_sieve_def F) :=
    spectral_character_approximation.sieve_data_structure_spectral_character_approximation.independent_sum_preserves_condition hXs _ (fun k' => E.ℛ.apply_satisfies _ hTs hq₁ (four_k_eq k')) (fun k' => E.ℛ.fix _ hTs hq₁ (four_k_eq k'))
  have hsF : stabilizer_of_coloring (fun ω k' => F.is_bounded_element_bounded_integer_matrix_constructions k' ω) (base_sieve_def F) :=
    spectral_character_approximation.sieve_data_structure_spectral_character_approximation.measurable_product_map hXs _ (fun k' => E.ℛ.apply_satisfies _ hTs hq₁ (four_k_eq k')) (fun k' => E.ℛ.fix _ hTs hq₁ (four_k_eq k'))
  have haF : stabilizer_of_coloring X₀ (E.ℛ.sieve_map_definition F.sigma_r_V F.q X₀) := E.ℛ.fix X₀ height_product_bound F.adm h_x_nonneg
  have hcF : stabilizer_of_coloring X₀ (E.ℛ.sieve_map_definition F.c F.q X₀) := E.ℛ.fix X₀ h_continuous_3 F.adm h_x_nonneg
  have hasFDeriv_re_of_hasDerivAt := (dist_add_indep_eq h_ae_linear.symm hsN hsF haF hcF).2
  have existence_special_eigenvector : sieve_with_X0_full_def F X₀ = base_sieve_def F ⊞₂ (E.ℛ.sieve_map_definition F.sigma_r_V F.q X₀ ⊞₂ E.ℛ.sieve_map_definition F.c F.q X₀) := by
    unfold sieve_with_X0_full_def
    rw [normed_smul_metric_space.op_commutativity (E.ℛ.sieve_map_definition F.sigma_r_V F.q X₀) (base_sieve_def F), hasFDeriv_re_of_hasDerivAt]
  have hP : dist (E.ℛ.sieve_map_definition F.constant_sigma_r F.q X₀ ⊞₂ base_sieve_def F) (sieve_with_X0_full_def F X₀) ≤ E.sc.e * E.sc.T ^ 2 := by
    rw [existence_special_eigenvector, normed_smul_metric_space.op_commutativity (E.ℛ.sieve_map_definition F.constant_sigma_r F.q X₀) (base_sieve_def F)]
    calc _ ≤ dist (base_sieve_def F) (base_sieve_def F) + dist (E.ℛ.sieve_map_definition F.constant_sigma_r F.q X₀) (E.ℛ.sieve_map_definition F.sigma_r_V F.q X₀ ⊞₂ E.ℛ.sieve_map_definition F.c F.q X₀) :=
          normed_smul_metric_space.op_lipschitz _ _ _ _
      _ ≤ _ := by rw [dist_self, zero_add]; exact hd
  have top_val_eq : entropy_decomposition_determinant.top_val (E.w.tomasking_structure.W.M.Sub Unit) = 1 := by rw [finite_strict_complete_distance.val_eq_M_val]; exact E.w.tomasking_structure.W.mass
  set u₁ := E.ℛ.sieve_map_definition F.constant_sigma_r F.q X₀ ⊞₂ base_sieve_def F with hu₁
  set sum_problem_instance_parameters := sieve_with_X0_full_def F X₀ with hu₂
  have hv₁ : E.S.pair_equiv_fin_mul.lub_value (E.S.pair_equiv_fin_mul.base_point (E.A • u₁)) = 0 := (E.S.pair_equiv_fin_mul.g_lipschitz_and_bilinear_bound _ 0).2.1
  have hv₂ : E.S.pair_equiv_fin_mul.lub_value (E.S.pair_equiv_fin_mul.base_point (E.A • sum_problem_instance_parameters)) = 0 := (E.S.pair_equiv_fin_mul.g_lipschitz_and_bilinear_bound _ 0).2.1
  have hn : dist (E.S.pair_equiv_fin_mul.base_point (E.A • u₁)) (E.S.pair_equiv_fin_mul.base_point (E.A • sum_problem_instance_parameters)) ≤
      (E.A : ℝ) * (E.sc.e * E.sc.T ^ 2) := by
    calc dist (E.S.pair_equiv_fin_mul.base_point (E.A • u₁)) (E.S.pair_equiv_fin_mul.base_point (E.A • sum_problem_instance_parameters)) ≤ dist (E.A • u₁).is_rat_of (E.A • sum_problem_instance_parameters).is_rat_of :=
          (E.S.pair_equiv_fin_mul.g_lipschitz_and_bilinear_bound _ _).1
      _ ≤ dist (E.A • u₁) (E.A • sum_problem_instance_parameters) := entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant.proj_dist_le_dist top_val_eq _ _
      _ = (E.A : ℝ) * dist u₁ sum_problem_instance_parameters := normed_smul_metric_space.dist_smul_nnreal _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hP (NNReal.coe_nonneg _)
  have hb := additive_combinatorics_sieve.modular_data_structure.b_lipschitz_in_n_modular_lift_approximations E.S.pair_equiv_fin_mul (sieve_with_X0_def F X₀) hv₁ hv₂
  have h_val_ideal : norm_from_origin (sieve_with_X0_def F X₀).is_rat_of ≤ norm_from_origin (sieve_with_X0_def F X₀) := entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant.le_R top_val_eq (sieve_with_X0_def F X₀)
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.sc_T_lower_bound
  have hZT : E.Z ≤ E.sc.T := (le_self_pow₀ jac_det_field (by omega : c₁ + c₂ + κ + k + 8 ≠ 0)).trans hZc
  have he : E.sc.e ≤ (E.sc.T ^ E.nat_matrix_to_real)⁻¹ := E.beta_T_bounds.1.1.1
  have he0 : 0 ≤ E.sc.e := E.sc.chain_edge_lengths_positive.le
  have h_set_eq_2 : 0 < E.Z ^ k := by positivity
  have h2 : 2 * E.sc.T ^ (κ + 1 + k) * E.sc.T ^ 3 ≤ E.sc.T ^ E.nat_matrix_to_real := by
    calc 2 * E.sc.T ^ (κ + 1 + k) * E.sc.T ^ 3 ≤ E.sc.T * E.sc.T ^ (κ + 1 + k) * E.sc.T ^ 3 := by
          gcongr; linarith
      _ = E.sc.T ^ (κ + k + 5) := by ring
      _ ≤ E.sc.T ^ E.nat_matrix_to_real := pow_le_pow_right₀ (by linarith) (by omega)
  have h3 : E.sc.e * E.sc.T ^ E.nat_matrix_to_real ≤ 1 := by
    rw [← le_div_iff₀ (by positivity), one_div]; exact he
  have log_bound_8 : 2 * E.Z ^ κ * E.sc.T * (E.Z * (E.sc.e * E.sc.T ^ 2)) ≤ (E.Z ^ k)⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ h_set_eq_2]
    have h1 : E.Z ^ (κ + 1 + k) ≤ E.sc.T ^ (κ + 1 + k) := pow_le_pow_left₀ (by linarith) hZT _
    calc 2 * E.Z ^ κ * E.sc.T * (E.Z * (E.sc.e * E.sc.T ^ 2)) * E.Z ^ k
        = 2 * E.Z ^ (κ + 1 + k) * E.sc.T ^ 3 * E.sc.e := by ring
      _ ≤ 2 * E.sc.T ^ (κ + 1 + k) * E.sc.T ^ 3 * E.sc.e := by gcongr
      _ ≤ E.sc.T ^ E.nat_matrix_to_real * E.sc.e := mul_le_mul_of_nonneg_right h2 he0
      _ ≤ 1 := by linarith [h3]
  have hfin : norm_from_origin (sieve_with_X0_def F X₀).is_rat_of * dist (E.S.pair_equiv_fin_mul.base_point (E.A • u₁)) (E.S.pair_equiv_fin_mul.base_point (E.A • sum_problem_instance_parameters)) ≤
      E.g.β * (E.Z ^ k)⁻¹ := by
    calc norm_from_origin (sieve_with_X0_def F X₀).is_rat_of * dist (E.S.pair_equiv_fin_mul.base_point (E.A • u₁)) (E.S.pair_equiv_fin_mul.base_point (E.A • sum_problem_instance_parameters))
        ≤ (2 * E.Z ^ κ * E.sc.T) * ((E.A : ℝ) * (E.sc.e * E.sc.T ^ 2)) :=
          mul_le_mul (h_val_ideal.trans h_sep) hn dist_nonneg (by positivity)
      _ = E.g.β * (2 * E.Z ^ κ * E.sc.T * (E.Z * (E.sc.e * E.sc.T ^ 2))) := by rw [hA]; ring
      _ ≤ E.g.β * (E.Z ^ k)⁻¹ := mul_le_mul_of_nonneg_left log_bound_8 beta_ne_zero.le
  have hb' := (abs_le.mp hb).2
  show E.S.pair_equiv_fin_mul.b (sieve_with_X0_def F X₀) (E.S.pair_equiv_fin_mul.base_point (E.A • u₁)) - E.g.β * (E.Z ^ k)⁻¹ ≤
    E.S.pair_equiv_fin_mul.b (sieve_with_X0_def F X₀) (E.S.pair_equiv_fin_mul.base_point (E.A • sum_problem_instance_parameters))
  linarith

end spectral_character_approximation.main_structure_spectral_character_approximation.sieve_construction_and_bounds

end
