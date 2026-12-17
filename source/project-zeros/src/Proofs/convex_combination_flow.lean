module

public import Proofs.restricted_function_eval
public import Proofs.midpoint_norm_bounds
public import Proofs.diophantine_approximation_bound_2
public import Proofs.lattice_param_constraints
public import Proofs.reachability_bound
public import Proofs.zmod_covering_preservation
public import Proofs.reduction_distance_bounds
public import Proofs.operator_norm_and_concentration

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def construction_parameters_structure.matrix_patch {E : main_structure_spectral_character_approximation L} (F : E.construction_parameters_structure) (u : ℝ≥0) : bounded_measurable_function L := (1 - u) • F.y + u • F.s

namespace convex_flow_bounds

theorem convex_combination_componentwise {E : main_structure_spectral_character_approximation L} (F : E.construction_parameters_structure) (u : ℝ≥0) :
    F.matrix_patch u = E.weighted_step_function fun τ j k => (1 - u) * (if k < single_embedding_indicator F.τ F.i F.f τ j then 1 else 0) +
      u * (if k < F.decompose_F τ j then 1 else 0) := by
  funext τ k μ
  simp only [construction_parameters_structure.matrix_patch, construction_parameters_structure.y, construction_parameters_structure.s_eq_times_q0, main_structure_spectral_character_approximation.mk_word, main_structure_spectral_character_approximation.weighted_step_function, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

theorem convex_combination_property_for_unit_interval {E : main_structure_spectral_character_approximation L} (F : E.construction_parameters_structure) {u : ℝ≥0} (hu : u ≤ 1) : bounded_measurable_function.is_pull_family E.g F.m (F.matrix_patch u) := by
  have hy : ∀ τ j, single_embedding_indicator F.τ F.i F.f τ j ≤ F.m := fun τ j => by
    unfold single_embedding_indicator; split_ifs <;> [exact F.f_eval_valuation_le_one.trans F.r_le; exact Nat.zero_le _]
  have hs : ∀ τ j, F.decompose_F τ j ≤ F.m := fun τ j => by
    have h := F.f_i_lt_V_second
    simp only [construction_parameters_structure.decompose_F, single_embedding_indicator, Pi.add_apply]
    split_ifs with h1 h2 h2
    · exact absurd (h1.2.symm.trans h2.2) (by omega)
    · simpa using F.f_eval_valuation_le_one.trans F.r_le
    · simpa using F.r_le
    · simp
  have hle : ∀ k a : ℕ, (if k < a then (1 : ℝ≥0) else 0) ≤ 1 := fun k a => by split_ifs <;> simp
  have hmono : ∀ k a : ℕ, (if k + 1 < a then (1 : ℝ≥0) else 0) ≤ if k < a then 1 else 0 := fun k a => by
    split_ifs <;> first | exact le_rfl | exact zero_le_one | omega
  rw [convex_combination_componentwise]
  refine main_energy_and_height_bounds.partition_weights_and_step_functions.step_function_family_is_simple E (fun τ j k => ?_) (fun τ j k => ?_) (fun τ j k hk => ?_)
  · calc (1 - u) * (if k < single_embedding_indicator F.τ F.i F.f τ j then 1 else 0) + u * (if k < F.decompose_F τ j then 1 else 0)
        ≤ (1 - u) * 1 + u * 1 := add_le_add (mul_le_mul_of_nonneg_left (hle _ _) (by positivity)) (mul_le_mul_of_nonneg_left (hle _ _) (by positivity))
      _ = 1 := by rw [mul_one, mul_one, tsub_add_cancel_of_le hu]
  · exact add_le_add (mul_le_mul_of_nonneg_left (hmono _ _) (by positivity)) (mul_le_mul_of_nonneg_left (hmono _ _) (by positivity))
  · have h1 := hy τ j
    have h2 := hs τ j
    rw [if_neg (by omega), if_neg (by omega)]
    simp

theorem tower_eval_le_scaled {E : main_structure_spectral_character_approximation L} (F : E.construction_parameters_structure) {u : ℝ≥0} (hu : u ≤ 1) :
    ∀ τ j μ, F.matrix_patch u τ j μ ≤ F.s τ j μ := by
  intro τ j μ
  have h := (function_inequalities F).1 τ j μ
  simp only [construction_parameters_structure.matrix_patch, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  calc (1 - u) * F.y τ j μ + u * F.s τ j μ ≤ (1 - u) * F.s τ j μ + u * F.s τ j μ := by gcongr
    _ = F.s τ j μ := by rw [← add_mul, tsub_add_cancel_of_le hu, one_mul]

variable {E : main_structure_spectral_character_approximation L} (F : E.construction_parameters_structure)

def rescaled_y_flow (u : ℝ≥0) : ∀ _ : Option (Fin F.M), E.w.W.M.F
  | none => 0
  | some k => (1 - u) • E.ℛ.sieve_map_definition F.y F.q₁ (F.is_bounded_element_bounded_integer_matrix_constructions k)

def rescaled_s_flow (u : ℝ≥0) : ∀ _ : Option (Fin F.M), E.w.W.M.F
  | none => u • E.ℛ.sieve_map_definition F.sigma_r_V F.q F.X
  | some k => u • E.ℛ.sieve_map_definition F.s F.q₁ (F.is_bounded_element_bounded_integer_matrix_constructions k)

def mixed_convex_flow (u : ℝ≥0) : ∀ _ : Option (Fin F.M), E.w.W.M.F
  | none => E.ℛ.sieve_map_definition (u • F.sigma_r_V) F.q F.X
  | some k => E.ℛ.sieve_map_definition (F.matrix_patch u) F.q₁ (F.is_bounded_element_bounded_integer_matrix_constructions k)

theorem d1_plus_t_d2_bound {z t M e D₁ D₂ : ℝ} {κ k : ℕ} (hz : 100 ≤ z) (height_of_finite_family_nonneg : 0 ≤ t) (ht : t ≤ z ^ κ) (omega1_relation : 0 ≤ M)
    (hM : M ≤ z ^ κ) (he0 : 0 ≤ e) (he : e ≤ (z ^ (3 * κ + 2 * k + 6))⁻¹) (obtain_extra_2 : 0 ≤ D₁) (d_bound : 0 ≤ D₂)
    (h₁ : D₁ ^ 2 ≤ 4 * t * (z ^ (κ + 2 * k + 4))⁻¹) (h₂ : D₂ ^ 2 ≤ 8 * (M + 1) * z ^ 2 * (3 * e)) :
    D₁ + (1 + t) * D₂ ≤ (z ^ k)⁻¹ := by
  have norm_nonneg_z : 0 < z := by linarith
  simp only [← inv_pow] at h₁ he ⊢
  set y := z⁻¹ with hy
  have hy0 : 0 < y := inv_pos.2 norm_nonneg_z
  have hzy : z * y = 1 := mul_inv_cancel₀ norm_nonneg_z.ne'
  have hy1 : y ≤ 1 / 100 := by
    rw [hy, one_div]; exact inv_anti₀ (by norm_num) hz
  have null_space_span_bound_bounded_integral_element : 1 ≤ z ^ κ := one_le_pow₀ (by linarith)
  have h_bound_104 : t * y ^ κ ≤ 1 := by
    calc t * y ^ κ ≤ z ^ κ * y ^ κ := by gcongr
      _ = 1 := by rw [← mul_pow, hzy, one_pow]
  have h_y_in_ball : y ^ 4 ≤ 1 / 10 ^ 8 := by
    calc y ^ 4 ≤ (1 / 100) ^ 4 := by gcongr
      _ = 1 / 10 ^ 8 := by norm_num
  have hyk : 0 ≤ (y ^ k) ^ 2 := sq_nonneg _
  have hB₁ : D₁ ≤ y ^ k / 2 := by
    have h : D₁ ^ 2 ≤ (y ^ k / 2) ^ 2 := by
      calc D₁ ^ 2 ≤ 4 * t * y ^ (κ + 2 * k + 4) := h₁
        _ = 4 * (t * y ^ κ) * (y ^ k) ^ 2 * y ^ 4 := by ring
        _ ≤ 4 * 1 * (y ^ k) ^ 2 * (1 / 10 ^ 8) := by gcongr
        _ ≤ (y ^ k / 2) ^ 2 := by nlinarith
    exact (sq_le_sq₀ obtain_extra_2 (by positivity)).1 h
  have hB₂ : (1 + t) * D₂ ≤ y ^ k / 2 := by
    have h1t : 1 + t ≤ 2 * z ^ κ := by linarith
    have hM1 : M + 1 ≤ 2 * z ^ κ := by linarith
    have h2' : D₂ ^ 2 ≤ 8 * (2 * z ^ κ) * z ^ 2 * (3 * y ^ (3 * κ + 2 * k + 6)) := by
      calc D₂ ^ 2 ≤ 8 * (M + 1) * z ^ 2 * (3 * e) := h₂
        _ ≤ 8 * (2 * z ^ κ) * z ^ 2 * (3 * y ^ (3 * κ + 2 * k + 6)) :=
          mul_le_mul (by gcongr) (by linarith) (by linarith) (by positivity)
    have h : ((1 + t) * D₂) ^ 2 ≤ (y ^ k / 2) ^ 2 := by
      calc ((1 + t) * D₂) ^ 2 = (1 + t) ^ 2 * D₂ ^ 2 := by ring
        _ ≤ (2 * z ^ κ) ^ 2 * (8 * (2 * z ^ κ) * z ^ 2 * (3 * y ^ (3 * κ + 2 * k + 6))) :=
          mul_le_mul (pow_le_pow_left₀ (by linarith) h1t 2) h2' (sq_nonneg _) (by positivity)
        _ = 192 * (z * y) ^ (3 * κ + 2) * (y ^ k) ^ 2 * y ^ 4 := by ring
        _ = 192 * (y ^ k) ^ 2 * y ^ 4 := by rw [hzy, one_pow, mul_one]
        _ ≤ 192 * (y ^ k) ^ 2 * (1 / 10 ^ 8) := by gcongr
        _ ≤ (y ^ k / 2) ^ 2 := by nlinarith
    exact (sq_le_sq₀ (by positivity) (by positivity)).1 h
  linarith

end convex_flow_bounds

open convex_flow_bounds in
theorem approximation_distance_bound_diophantine_approximation_main_10 (hH : field_galois_approximation.uniform_nonempty_property L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c → ∀ F : E.construction_parameters_structure, (F.M : ℝ) ≤ E.Z ^ κ →
    ∀ t : ℝ≥0, 1 ≤ t → (t : ℝ) ≤ E.Z ^ κ →
      dist (E.S.residual_map F.Y_sum_component ⊞₂ t • E.S.residual_map F.p)
          ((1 + t) • E.S.residual_map (E.ℛ.sieve_map_definition ((t / (1 + t)) • F.sigma_r_V) F.q F.X ⊞₂
            span_of_finset_pairwise Finset.univ fun k => E.ℛ.sieve_map_definition (F.matrix_patch (t / (1 + t))) F.q₁ (F.is_bounded_element_bounded_integer_matrix_constructions k))) ≤ (E.Z ^ k)⁻¹ ∧
        bounded_measurable_function.is_pull_family E.g F.m (F.matrix_patch (t / (1 + t))) ∧ ∀ τ j μ, F.matrix_patch (t / (1 + t)) τ j μ ≤ F.s τ j μ := by
  intro κ k
  obtain ⟨c1, h1⟩ := main_approximation_bound_diophantine_approximation_main_10_2 hH κ (κ + 2 * k + 4)
  obtain ⟨c2, h2⟩ := modular_reduction_counting_independence.reduction_preserves_relation (L := L)
  obtain ⟨matrix_divisibility_implies_subspace_preservation, h3⟩ := approximation_distance_bounds_2.cone_foldr_summability.inverse_power_dominates_error (L := L) (3 * κ + 2 * k + 6)
  obtain ⟨four_element_fin_vector, h4⟩ := crt_combining_and_approximation_framework.reachability_bound.reduction_bound_le_T (L := L)
  refine ⟨c1 + c2 + matrix_divisibility_implies_subspace_preservation + four_element_fin_vector + 1, fun E hE F hM t height_eq_one_when_in_ring t_le_z => ?_⟩
  have fourier_parity : E.valid_encoding_structure_conditional_midpoint_protocol c1 := hE.mono (by omega)
  have implies_euclidean_plane : E.valid_encoding_structure_conditional_midpoint_protocol c2 := hE.mono (by omega)
  have lie_adj_intertwining : E.valid_encoding_structure_conditional_midpoint_protocol matrix_divisibility_implies_subspace_preservation := hE.mono (by omega)
  have weight_decomp_proximity : E.valid_encoding_structure_conditional_midpoint_protocol four_element_fin_vector := hE.mono (by omega)
  have hc1 : 1 ≤ E.nat_matrix_to_real := le_trans (by omega) hE.1
  have h1t : (1 + t) ≠ 0 := by positivity
  set u : ℝ≥0 := t / (1 + t) with h_u_exists_2
  have hu1 : u ≤ 1 := (div_le_one (by positivity)).2 (le_add_of_nonneg_left zero_le_one)
  have transcendence_basis_implies_intermediate_field_generation : (1 + t) * u = t := by rw [h_u_exists_2]; field_simp
  have hs1 : (1 + t) * (1 - u) = 1 := by rw [mul_tsub, mul_one, transcendence_basis_implies_intermediate_field_generation, add_tsub_cancel_right]
  refine ⟨?_, convex_combination_property_for_unit_interval F hu1, tower_eval_le_scaled F hu1⟩
  have to_witness : ∀ {a : bounded_measurable_function L} {q : ℕ}, E.parameter_size_constraints_complexity_degree_bounds F.m a q → chain_and_tails_property E.w E.sc E.nat_matrix_to_real E.B F.m a :=
    fun h => ⟨h.1, h.2.1, E.g, E.beta_T_bounds, E.beta_times_t_le_b_2, h.2.2.2.1⟩
  have hy : E.parameter_size_constraints_complexity_degree_bounds F.m F.y F.q := F.E_y
  have h_log_height_bound : E.parameter_size_constraints_complexity_degree_bounds F.m F.sigma_r_V F.q := F.E_construction_and_lipschitz_estimates
  have hy₁ : E.parameter_size_constraints_complexity_degree_bounds F.m F.y F.q₁ := h2 E implies_euclidean_plane F.m 0 F.q F.q₁ F.y F.E_y F.E_zero_q1 F.q1_le_top
  have hs₁ : E.parameter_size_constraints_complexity_degree_bounds F.m F.s F.q₁ := h2 E implies_euclidean_plane F.m 0 F.q F.q₁ F.s F.E_s F.E_zero_q1 F.q1_le_top
  have h_param_constraints : E.parameter_size_constraints_complexity_degree_bounds F.m (u • F.sigma_r_V) F.q := ⟨h_log_height_bound.1, h_log_height_bound.2.1, h_log_height_bound.2.2.1, scaling_preservation_diophantine_approximation_main_10 h_log_height_bound.2.2.2.1 hu1, h_log_height_bound.2.2.2.2⟩
  have huy : E.parameter_size_constraints_complexity_degree_bounds F.m ((1 - u) • F.y) F.q₁ :=
    ⟨hy₁.1, hy₁.2.1, hy₁.2.2.1, scaling_preservation_diophantine_approximation_main_10 hy₁.2.2.2.1 tsub_le_self, hy₁.2.2.2.2⟩
  have hus : E.parameter_size_constraints_complexity_degree_bounds F.m (u • F.s) F.q₁ := ⟨hs₁.1, hs₁.2.1, hs₁.2.2.1, scaling_preservation_diophantine_approximation_main_10 hs₁.2.2.2.1 hu1, hs₁.2.2.2.2⟩
  have h_deriv_on_ratfunc : E.parameter_size_constraints_complexity_degree_bounds F.m (F.matrix_patch u) F.q₁ := ⟨hy₁.1, hy₁.2.1, hy₁.2.2.1, convex_combination_property_for_unit_interval F hu1, hy₁.2.2.2.2⟩
  obtain ⟨hX, hXs, -, h_subset_orbit⟩ := vector_properties F
  obtain ⟨four_k_eq, -⟩ := (indep_pi_iff (E := F.is_bounded_element_bounded_integer_matrix_constructions)).1 hXs
  have h_ramification_tower : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ (3 * κ + 2 * k + 6))⁻¹ := h3 E lie_adj_intertwining
  have hZ2 : (0 : ℝ) ≤ E.Z ^ 2 := by positivity
  have h_analytic_closure : is_nonpositive_on_special_set (0 : E.w.W.M.F) := fun p _ => by simp
  have h_scaled_norm_bound : ∀ {x : E.w.W.M.F} {a : ℝ≥0}, a ≤ 1 → norm_from_origin x ≤ E.Z ^ 2 → norm_from_origin (a • x) ≤ E.Z ^ 2 := fun ha hx => by
    rw [normed_smul_metric_space.norm_smul_nnreal]
    exact le_trans (mul_le_of_le_one_left (norm_nonneg_normed_cone_structure_3 _) (by exact_mod_cast ha)) hx
  have h_analytic_at_6 : ∀ i, is_nonpositive_on_special_set (rescaled_y_flow F u i) := by
    rintro (_ | j)
    · exact h_analytic_closure
    · exact (E.ℛ.apply_satisfies (F.is_bounded_element_bounded_integer_matrix_constructions j) (to_witness hy₁) hy₁.2.2.2.2 (four_k_eq j)).smul _
  have h_nonpos_on_special_4 : ∀ i, is_nonpositive_on_special_set (rescaled_s_flow F u i) := by
    rintro (_ | j)
    · exact (E.ℛ.apply_satisfies F.X (to_witness h_log_height_bound) F.adm hX).smul _
    · exact (E.ℛ.apply_satisfies (F.is_bounded_element_bounded_integer_matrix_constructions j) (to_witness hs₁) hs₁.2.2.2.2 (four_k_eq j)).smul _
  have ball_subset_c : ∀ i, is_nonpositive_on_special_set (mixed_convex_flow F u i) := by
    rintro (_ | j)
    · exact E.ℛ.apply_satisfies F.X (to_witness h_param_constraints) F.adm hX
    · exact E.ℛ.apply_satisfies (F.is_bounded_element_bounded_integer_matrix_constructions j) (to_witness h_deriv_on_ratfunc) h_deriv_on_ratfunc.2.2.2.2 (four_k_eq j)
  have hfA : ∀ i, stabilizer_of_coloring (F.select_vector i) (rescaled_y_flow F u i) := by
    rintro (_ | j)
    · exact (fixed_set_of_cocycle_nonempty_closed _).1.zero
    · exact (fixed_set_of_cocycle_nonempty_closed _).1.smul _ _ (E.ℛ.fix (F.is_bounded_element_bounded_integer_matrix_constructions j) (to_witness hy₁) hy₁.2.2.2.2 (four_k_eq j))
  have hfB : ∀ i, stabilizer_of_coloring (F.select_vector i) (rescaled_s_flow F u i) := by
    rintro (_ | j)
    · exact (fixed_set_of_cocycle_nonempty_closed _).1.smul _ _ (E.ℛ.fix F.X (to_witness h_log_height_bound) F.adm hX)
    · exact (fixed_set_of_cocycle_nonempty_closed _).1.smul _ _ (E.ℛ.fix (F.is_bounded_element_bounded_integer_matrix_constructions j) (to_witness hs₁) hs₁.2.2.2.2 (four_k_eq j))
  have hfC : ∀ i, stabilizer_of_coloring (F.select_vector i) (mixed_convex_flow F u i) := by
    rintro (_ | j)
    · exact E.ℛ.fix F.X (to_witness h_param_constraints) F.adm hX
    · exact E.ℛ.fix (F.is_bounded_element_bounded_integer_matrix_constructions j) (to_witness h_deriv_on_ratfunc) h_deriv_on_ratfunc.2.2.2.2 (four_k_eq j)
  have hnA : ∀ i, norm_from_origin (rescaled_y_flow F u i) ≤ E.Z ^ 2 := by
    rintro (_ | j)
    · simpa [rescaled_y_flow] using hZ2
    · exact h_scaled_norm_bound tsub_le_self (h4 E weight_decomp_proximity F.m F.q₁ F.y (F.is_bounded_element_bounded_integer_matrix_constructions j) hy₁ (four_k_eq j))
  have hnB : ∀ i, norm_from_origin (rescaled_s_flow F u i) ≤ E.Z ^ 2 := by
    rintro (_ | j)
    · exact h_scaled_norm_bound hu1 (h4 E weight_decomp_proximity F.m F.q F.sigma_r_V F.X h_log_height_bound hX)
    · exact h_scaled_norm_bound hu1 (h4 E weight_decomp_proximity F.m F.q₁ F.s (F.is_bounded_element_bounded_integer_matrix_constructions j) hs₁ (four_k_eq j))
  have cost_bound_scaled : ∀ i, norm_from_origin (mixed_convex_flow F u i) ≤ E.Z ^ 2 := by
    rintro (_ | j)
    · exact h4 E weight_decomp_proximity F.m F.q (u • F.sigma_r_V) F.X h_param_constraints hX
    · exact h4 E weight_decomp_proximity F.m F.q₁ (F.matrix_patch u) (F.is_bounded_element_bounded_integer_matrix_constructions j) h_deriv_on_ratfunc (four_k_eq j)
  have hd : ∀ i, dist (rescaled_y_flow F u i ⊞₂ rescaled_s_flow F u i) (mixed_convex_flow F u i) ≤ 3 * (E.sc.e * E.sc.T ^ 2) := by
    rintro (_ | j)
    · have d := spectral_character_approximation.sieve_data_structure_spectral_character_approximation.dist_scalar_mult_bound E.ℛ hu1 hc1 (to_witness h_log_height_bound) (to_witness h_param_constraints) F.adm hX
      have he0 := le_trans dist_nonneg d
      simp only [rescaled_y_flow, rescaled_s_flow, mixed_convex_flow, normed_smul_metric_space.midpoint_zero_left]
      rw [dist_comm]
      linarith
    · have d1 := spectral_character_approximation.sieve_data_structure_spectral_character_approximation.dist_scalar_mult_bound E.ℛ tsub_le_self hc1 (to_witness hy₁) (to_witness huy) hy₁.2.2.2.2 (four_k_eq j)
      have d2 := spectral_character_approximation.sieve_data_structure_spectral_character_approximation.dist_scalar_mult_bound E.ℛ hu1 hc1 (to_witness hs₁) (to_witness hus) hs₁.2.2.2.2 (four_k_eq j)
      have d3 : dist (E.ℛ.sieve_map_definition (F.matrix_patch u) F.q₁ (F.is_bounded_element_bounded_integer_matrix_constructions j)) (E.ℛ.sieve_map_definition ((1 - u) • F.y) F.q₁ (F.is_bounded_element_bounded_integer_matrix_constructions j) ⊞₂
          E.ℛ.sieve_map_definition (u • F.s) F.q₁ (F.is_bounded_element_bounded_integer_matrix_constructions j)) ≤ E.sc.e * E.sc.T ^ 2 :=
        spectral_character_approximation.sieve_data_structure_spectral_character_approximation.dist_additivity_bound E.ℛ hc1 (to_witness huy) (to_witness hus) (to_witness h_deriv_on_ratfunc) hy₁.2.2.2.2 (four_k_eq j)
      have linear_combination_bounded_by_exponential := normed_smul_metric_space.op_lipschitz ((1 - u) • E.ℛ.sieve_map_definition F.y F.q₁ (F.is_bounded_element_bounded_integer_matrix_constructions j)) (u • E.ℛ.sieve_map_definition F.s F.q₁ (F.is_bounded_element_bounded_integer_matrix_constructions j))
        (E.ℛ.sieve_map_definition ((1 - u) • F.y) F.q₁ (F.is_bounded_element_bounded_integer_matrix_constructions j)) (E.ℛ.sieve_map_definition (u • F.s) F.q₁ (F.is_bounded_element_bounded_integer_matrix_constructions j))
      have complex_sum_bounded_by := dist_triangle ((1 - u) • E.ℛ.sieve_map_definition F.y F.q₁ (F.is_bounded_element_bounded_integer_matrix_constructions j) ⊞₂ u • E.ℛ.sieve_map_definition F.s F.q₁ (F.is_bounded_element_bounded_integer_matrix_constructions j))
        (E.ℛ.sieve_map_definition ((1 - u) • F.y) F.q₁ (F.is_bounded_element_bounded_integer_matrix_constructions j) ⊞₂ E.ℛ.sieve_map_definition (u • F.s) F.q₁ (F.is_bounded_element_bounded_integer_matrix_constructions j)) (E.ℛ.sieve_map_definition (F.matrix_patch u) F.q₁ (F.is_bounded_element_bounded_integer_matrix_constructions j))
      rw [dist_comm] at d1 d2 d3
      simp only [rescaled_y_flow, rescaled_s_flow, mixed_convex_flow]
      linarith
  have hN := midpoint_norm_and_distance_bounds.product_midpoint_dist_bound E.w F.select_vector h_subset_orbit (rescaled_y_flow F u) (rescaled_s_flow F u) (mixed_convex_flow F u) (E.Z ^ 2)
    (3 * (E.sc.e * E.sc.T ^ 2)) h_analytic_at_6 h_nonpos_on_special_4 ball_subset_c hfA hfB hfC hnA hnB cost_bound_scaled hd
  set valuation_and_derivative_properties := E.ℛ.sieve_map_definition (u • F.sigma_r_V) F.q F.X ⊞₂ span_of_finset_pairwise Finset.univ fun k => E.ℛ.sieve_map_definition (F.matrix_patch u) F.q₁ (F.is_bounded_element_bounded_integer_matrix_constructions k) with h_tendsto_3
  have hA : span_of_finset_pairwise Finset.univ (rescaled_y_flow F u) = (1 - u) • F.Y_sum_component := by
    rw [spectral_character_approximation.sieve_data_structure_spectral_character_approximation.option_indexed_sum_decomposition h_subset_orbit _ h_analytic_at_6 hfA]
    simp only [rescaled_y_flow, normed_smul_metric_space.midpoint_zero_left, construction_parameters_structure.Y_sum_component, probabilistic_independence_bounds.scalar_mul_sum_commutes]
  have hB : span_of_finset_pairwise Finset.univ (rescaled_s_flow F u) = u • F.p := by
    rw [spectral_character_approximation.sieve_data_structure_spectral_character_approximation.option_indexed_sum_decomposition h_subset_orbit _ h_nonpos_on_special_4 hfB]
    simp only [rescaled_s_flow, construction_parameters_structure.p, probabilistic_independence_bounds.scalar_mul_sum_commutes, normed_smul_metric_space.smul_dist_add]
  have hC : span_of_finset_pairwise Finset.univ (mixed_convex_flow F u) = valuation_and_derivative_properties := by
    rw [spectral_character_approximation.sieve_data_structure_spectral_character_approximation.option_indexed_sum_decomposition h_subset_orbit _ ball_subset_c hfC]
    simp only [mixed_convex_flow, h_tendsto_3]
  rw [hA, hB, hC, Fintype.card_option, Fintype.card_fin] at hN
  push_cast at hN
  have homogeneous_scaling_identity : (1 + t) • ((1 - u) • F.Y_sum_component ⊞₂ u • F.p) = F.Y_sum_component ⊞₂ t • F.p := by
    rw [normed_smul_metric_space.smul_dist_add, smul_smul, smul_smul, hs1, transcendence_basis_implies_intermediate_field_generation, one_smul]
  have cone_witt_cond : dist (E.S.residual_map (F.Y_sum_component ⊞₂ t • F.p)) ((1 + t) • E.S.residual_map valuation_and_derivative_properties) ≤
      ((1 + t : ℝ≥0) : ℝ) * dist ((1 - u) • F.Y_sum_component ⊞₂ u • F.p) valuation_and_derivative_properties := by
    rw [← dense_embedding_data.prime_element_operator_properties.operator_homogeneity, ← homogeneous_scaling_identity, ← normed_smul_metric_space.dist_smul_nnreal]
    exact dense_embedding_data.prime_element_operator_properties.operator_nonexpansive E.S _ _
  push_cast at cone_witt_cond
  have hR := dense_embedding_data.prime_element_operator_properties.operator_additive_error_bound E.S F.Y_sum_component (t • F.p)
  rw [dense_embedding_data.prime_element_operator_properties.operator_homogeneity, normed_smul_metric_space.inner_smul_right_normed_cone_structure, normed_smul_metric_space.inner_smul_right_normed_cone_structure, dist_comm] at hR
  obtain ⟨he_exists_2, h_exists_23⟩ := h1 E fourier_parity F hM
  have sieve_nonzero_cond : inner_product_form (E.S.residual_map F.Y_sum_component) (E.S.residual_map F.p) - inner_product_form F.Y_sum_component F.p ≤ 2 * (E.Z ^ (κ + 2 * k + 4))⁻¹ := by
    rw [normed_smul_metric_space.inner_symm_normed_cone_structure (E.S.residual_map F.Y_sum_component), normed_smul_metric_space.inner_symm_normed_cone_structure F.Y_sum_component]
    linarith
  have height_of_finite_family_nonneg : (0 : ℝ) ≤ t := t.2
  have hD1 : dist (E.S.residual_map F.Y_sum_component ⊞₂ t • E.S.residual_map F.p) (E.S.residual_map (F.Y_sum_component ⊞₂ t • F.p)) ^ 2 ≤
      4 * t * (E.Z ^ (κ + 2 * k + 4))⁻¹ := by
    nlinarith [mul_le_mul_of_nonneg_left sieve_nonzero_cond height_of_finite_family_nonneg]
  have he0 : 0 ≤ E.sc.e * E.sc.T ^ 2 :=
    le_trans dist_nonneg (spectral_character_approximation.sieve_data_structure_spectral_character_approximation.dist_scalar_mult_bound E.ℛ hu1 hc1 (to_witness h_log_height_bound) (to_witness h_param_constraints) F.adm hX)
  have hfin := d1_plus_t_d2_bound E.lower_bound_z height_of_finite_family_nonneg t_le_z (Nat.cast_nonneg F.M) hM he0 h_ramification_tower dist_nonneg dist_nonneg hD1 hN
  linarith [dist_triangle (E.S.residual_map F.Y_sum_component ⊞₂ t • E.S.residual_map F.p) (E.S.residual_map (F.Y_sum_component ⊞₂ t • F.p)) ((1 + t) • E.S.residual_map valuation_and_derivative_properties)]

end spectral_character_approximation.main_structure_spectral_character_approximation

end
