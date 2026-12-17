module

public import Proofs.sieve_construction
public import Proofs.bounded_automorphism_family
public import Proofs.field_degree_bound
public import Proofs.index_restriction_decomposition
public import Proofs.reduction_distance_bounds
public import Proofs.lipschitz_entropy_lower_bound

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.sieve_construction_and_bounds.approximation_log_bound.stabilizer_preservation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem i_lt_V_second {E : main_structure_spectral_character_approximation L} (F : E.construction_parameters_structure) : F.i < F.V.2 := by
  have hm : 0 < E.m₁ := E.m_one_ge_one
  have hq : 0 < (E.alg_closure_zmod_p_unitary_approximation_setup - 1 - F.i) / E.m₁ := Nat.div_pos (by have := F.relfinrank_bounded_by_prime; omega) hm
  show F.i < F.i + (E.alg_closure_zmod_p_unitary_approximation_setup - 1 - F.i) / E.m₁ * E.m₁
  have h := Nat.mul_pos hq hm
  generalize (E.alg_closure_zmod_p_unitary_approximation_setup - 1 - F.i) / E.m₁ * E.m₁ = t at h ⊢
  omega

theorem quadratic_approximation_lower_bound (hH : field_galois_approximation.uniform_nonempty_property L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ F : E.construction_parameters_structure, ∀ j : Fin F.M,
      norm_from_origin (E.ℛ.sieve_map_definition F.y F.q₁ (F.is_bounded_element_bounded_integer_matrix_constructions j)) ^ 2 - (E.Z ^ k)⁻¹ ≤
        inner_product_form (E.ℛ.sieve_map_definition F.y F.q₁ (F.is_bounded_element_bounded_integer_matrix_constructions j)) (E.ℛ.sieve_map_definition F.s F.q₁ (F.is_bounded_element_bounded_integer_matrix_constructions j)) := by
  intro k
  obtain ⟨c₁, hc₁⟩ := filtration_vanishing_and_bilinear_bound.property_q1_holds (L := L)
  refine ⟨c₁ + k + 6, ?_⟩
  intro E hE F j
  classical
  have hcR : c₁ + k + 6 ≤ E.nat_matrix_to_real := hE.1
  have hZc : E.Z ^ (c₁ + k + 6) ≤ E.sc.T := hE.2.1
  have hm1 : 1 ≤ F.m := F.m_ge_one
  have hmn : F.m ≤ E.sc.n := F.m_le_n
  have hq₁ : spectral_character_approximation.is_admissible_packing E.w E.sc F.m F.q₁ := hc₁ E (hE.mono (by omega)) F
  have hXs : uniform_random_variable (fun ω k' => F.is_bounded_element_bounded_integer_matrix_constructions k' ω) :=
    independent_family_measure.pair_independent_snd (E := F.X) (E' := fun ω k' => F.is_bounded_element_bounded_integer_matrix_constructions k' ω) F.unit_interval_measure
  have witt_vector_exists : uniform_random_variable (F.is_bounded_element_bounded_integer_matrix_constructions j) := ((indep_pi_iff (E := F.is_bounded_element_bounded_integer_matrix_constructions)).mp hXs).1 j
  have to_witness : ∀ a : bounded_measurable_function L, bounded_measurable_function.is_pull_family E.g F.m a → spectral_character_approximation.chain_and_tails_property E.w E.sc E.nat_matrix_to_real E.B F.m a :=
    fun a h => ⟨hm1, hmn, E.g, E.beta_T_bounds, E.beta_times_t_le_b_2, h⟩
  set a' : bounded_measurable_function L := E.mk_word (single_embedding_indicator F.V.1 F.V.2 F.r) with ha'
  have h_finite_mem : bounded_measurable_function.is_pull_family E.g F.m a' := approximation_existence_and_bounds.bounded_implies_smooth_approximation_existence_and_bounds E fun τ' j' => by
    simp only [single_embedding_indicator]
    split_ifs
    · exact F.r_le
    · exact Nat.zero_le _
  have hsum : F.s = F.y + a' := by
    have hV := i_lt_V_second F
    funext τ' k' μ
    simp only [construction_parameters_structure.s, construction_parameters_structure.y, ha', main_structure_spectral_character_approximation.mk_word, Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j' _ => ?_
    simp only [single_embedding_indicator]
    split_ifs <;> simp_all <;> omega
  have h_t_eq_s := to_witness _ (filtration_vanishing_and_bilinear_bound.bounded_automorphism_family_at_y F)
  have last_component_8 := to_witness _ h_finite_mem
  have hTs : spectral_character_approximation.chain_and_tails_property E.w E.sc E.nat_matrix_to_real E.B F.m (F.y + a') := hsum ▸ to_witness _ (filtration_vanishing_and_bilinear_bound.bounded_automorphism_family_at_s F)
  set u := E.ℛ.sieve_map_definition F.y F.q₁ (F.is_bounded_element_bounded_integer_matrix_constructions j) with hu
  set v := E.ℛ.sieve_map_definition a' F.q₁ (F.is_bounded_element_bounded_integer_matrix_constructions j) with boolean_component_weight
  set s' := E.ℛ.sieve_map_definition F.s F.q₁ (F.is_bounded_element_bounded_integer_matrix_constructions j) with hs'
  have hd : dist (u ⊞₂ v) s' ≤ E.sc.e * E.sc.T ^ 2 := by
    rw [dist_comm, hs', hsum]
    exact spectral_character_approximation.sieve_data_structure_spectral_character_approximation.dist_additivity_bound E.ℛ (by omega) h_t_eq_s last_component_8 hTs hq₁ witt_vector_exists
  have hneg : -(E.sc.e * E.sc.T ^ 2) ≤ inner_product_form u v :=
    spectral_character_approximation.sieve_data_structure_spectral_character_approximation.pairwise_height_lower_bound E.ℛ (by omega) h_t_eq_s last_component_8 hq₁ hq₁ witt_vector_exists witt_vector_exists
  have height_product_bound_height_invariance_and_dependence := additive_pairing u u v
  have homogeneous_component_id := norm_sq_eq_sq_norm u
  have hlip := inner_lipschitz_in_second_arg u (u ⊞₂ v) s'
  have analytic_at_squared_norm : norm_from_origin u ^ 2 ≤ 2 * Fintype.card E.w.D * E.sc.T :=
    spectral_character_approximation.sieve_data_structure_spectral_character_approximation.norm_sq_bound_single E.ℛ (by omega) (by omega) h_t_eq_s hq₁ witt_vector_exists
  have jac_det_field : (1 : ℝ) ≤ E.Z := by linarith [E.lower_bound_z]
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.sc_T_lower_bound
  have hZT : E.Z ≤ E.sc.T := (le_self_pow₀ jac_det_field (by omega : c₁ + k + 6 ≠ 0)).trans hZc
  have h_d_exists : (Fintype.card E.w.D : ℝ) ≤ E.Z := by
    have h5 : (5 : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) := by exact_mod_cast E.lower_bound_on_M
    have h1 : (Fintype.card E.w.D : ℝ) ≤ 5 ^ Fintype.card E.w.D := by
      exact_mod_cast (Nat.lt_pow_self (by norm_num : 1 < 5)).le
    exact h1.trans ((pow_le_pow_left₀ (by norm_num) h5 _).trans E.pow_le)
  have he : E.sc.e ≤ (E.sc.T ^ E.nat_matrix_to_real)⁻¹ := E.beta_T_bounds.1.1.1
  have he0 : 0 ≤ E.sc.e := E.sc.chain_edge_lengths_positive.le
  have quadratic_form_real_part_nonnegativity : 0 ≤ norm_from_origin u := norm_nonneg_normed_cone_structure_3 u
  have norm_sq_eq_3 : norm_from_origin u ≤ 1 + 2 * E.sc.T ^ 2 := by
    have h1 : norm_from_origin u ^ 2 ≤ 2 * E.sc.T ^ 2 := analytic_at_squared_norm.trans (by nlinarith [h_d_exists, hZT])
    nlinarith
  have h_poly_coeff_nonneg : 0 ≤ E.sc.e * E.sc.T ^ 2 := mul_nonneg he0 (sq_nonneg _)
  have cumulative_implication : E.sc.e * E.sc.T ^ 2 * (2 + 2 * E.sc.T ^ 2) ≤ (E.Z ^ k)⁻¹ := by
    have h_set_eq_2 : 0 < E.Z ^ k := pow_pos (by linarith) k
    rw [inv_eq_one_div, le_div_iff₀ h_set_eq_2]
    have h1 : E.Z ^ k ≤ E.sc.T ^ k := pow_le_pow_left₀ (by linarith) hZT k
    have h2 : 2 + 2 * E.sc.T ^ 2 ≤ 4 * E.sc.T ^ 2 := by nlinarith
    have h3 : 4 * E.sc.T ^ (k + 4) ≤ E.sc.T ^ E.nat_matrix_to_real := by
      calc 4 * E.sc.T ^ (k + 4) ≤ E.sc.T * E.sc.T ^ (k + 4) :=
            mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (by linarith) _)
        _ = E.sc.T ^ (k + 5) := by ring
        _ ≤ E.sc.T ^ E.nat_matrix_to_real := pow_le_pow_right₀ (by linarith) (by omega)
    have h4 : E.sc.e * E.sc.T ^ E.nat_matrix_to_real ≤ 1 := by
      rw [← le_div_iff₀ (pow_pos (by linarith) _), one_div]
      exact he
    calc E.sc.e * E.sc.T ^ 2 * (2 + 2 * E.sc.T ^ 2) * E.Z ^ k
        ≤ E.sc.e * E.sc.T ^ 2 * (4 * E.sc.T ^ 2) * E.sc.T ^ k :=
          mul_le_mul (mul_le_mul_of_nonneg_left h2 h_poly_coeff_nonneg) h1 h_set_eq_2.le (mul_nonneg h_poly_coeff_nonneg (by positivity))
      _ = E.sc.e * (4 * E.sc.T ^ (k + 4)) := by ring
      _ ≤ E.sc.e * E.sc.T ^ E.nat_matrix_to_real := mul_le_mul_of_nonneg_left h3 he0
      _ ≤ 1 := h4
  have H_product_rule : norm_from_origin u * dist (u ⊞₂ v) s' ≤ (1 + 2 * E.sc.T ^ 2) * (E.sc.e * E.sc.T ^ 2) :=
    mul_le_mul norm_sq_eq_3 hd dist_nonneg (by positivity)
  linarith

end spectral_character_approximation.main_structure_spectral_character_approximation.sieve_construction_and_bounds.approximation_log_bound.stabilizer_preservation

end
