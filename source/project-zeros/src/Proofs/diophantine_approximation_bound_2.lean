module

public import Proofs.restricted_function_eval
public import Proofs.pairing_distance_bounds
public import Proofs.bounded_automorphism_family
public import Proofs.quadratic_approximation_bound_2
public import Proofs.reduction_distance_bounds
public import Proofs.product_pairwise_distance
public import Proofs.independent_sum_decompose

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace indicator_and_power_decay

variable {E : main_structure_spectral_character_approximation L}

theorem y_function_is_zero_or_one (F : E.construction_parameters_structure) (τ : L ≃ₐ[ℚ] L) (k : ℕ) (μ : ℝ) : F.y τ k μ = 0 ∨ F.y τ k μ = 1 := by
  have hi : F.i < E.alg_closure_zmod_p_unitary_approximation_setup := by have := F.relfinrank_bounded_by_prime; omega
  simp only [construction_parameters_structure.y, main_structure_spectral_character_approximation.mk_word]
  rw [Finset.sum_eq_single F.i (fun j _ hj => ?_) (fun h => absurd (Finset.mem_range.mpr hi) h)]
  · split_ifs
    · by_cases hμ : μ ∈ E.union_of_sets_for_block F.i
      · right
        simp [Set.indicator_of_mem hμ]
      · left
        simp [Set.indicator_of_notMem hμ]
    · left
      rfl
  · simp [single_embedding_indicator, hj]

theorem y_function_idempotent (F : E.construction_parameters_structure) (τ : L ≃ₐ[ℚ] L) (k : ℕ) (μ : ℝ) :
    (F.y τ k μ : ℝ) * F.y τ k μ = F.y τ k μ := by
  rcases y_function_is_zero_or_one F τ k μ with h | h <;> simp [h]

theorem y_function_power_identity (F : E.construction_parameters_structure) (m : ℕ) : automorphism_family_weight m F.y = automorphism_family_distance m F.y F.y := by
  simp only [automorphism_family_weight, automorphism_family_distance, single_weight_integral_sum, weighted_integral_sum_additive_combinatorics_sieve, y_function_idempotent]

theorem automorphism_family_weight_at_zero_is_zero (m : ℕ) : automorphism_family_weight m (0 : bounded_measurable_function L) = 0 := by
  simp [automorphism_family_weight, single_weight_integral_sum]

theorem inner_product_form_at_zero_is_zero (x : E.w.W.M.F) : inner_product_form x 0 = 0 := by
  simp [normed_smul_metric_space.inner_product_form, normed_smul_metric_space.norm_from_origin]

theorem power_inverse_doubling_bound (E : main_structure_spectral_character_approximation L) (k : ℕ) : 2 * (E.Z ^ (k + 1))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
  have one_point_weighted_sum_probabilistic_independence_bounds : (100 : ℝ) ≤ E.Z := E.lower_bound_z
  have h_z_nonneg : 0 < E.Z := by linarith
  have null_space_span_bound_bounded_integral_element : 0 < (E.Z ^ k)⁻¹ := by positivity
  have z_inv_mul_two_le : E.Z⁻¹ * 2 ≤ 1 := by
    rw [inv_mul_le_iff₀ h_z_nonneg]
    linarith
  rw [pow_succ, mul_inv]
  nlinarith [mul_le_mul_of_nonneg_left z_inv_mul_two_le null_space_span_bound_bounded_integral_element.le]

theorem scaled_inverse_power_bound (E : main_structure_spectral_character_approximation L) {M : ℝ} {κ : ℕ} (hM : M ≤ E.Z ^ κ) (k : ℕ) :
    M * (E.Z ^ (k + κ + 1))⁻¹ ≤ (E.Z ^ (k + 1))⁻¹ := by
  have one_point_weighted_sum_probabilistic_independence_bounds : (100 : ℝ) ≤ E.Z := E.lower_bound_z
  have h_z_nonneg : 0 < E.Z := by linarith
  calc M * (E.Z ^ (k + κ + 1))⁻¹ ≤ E.Z ^ κ * (E.Z ^ (k + κ + 1))⁻¹ :=
        mul_le_mul_of_nonneg_right hM (by positivity)
    _ = (E.Z ^ (k + 1))⁻¹ := by
        rw [show k + κ + 1 = κ + (k + 1) by ring, pow_add]
        field_simp

end indicator_and_power_decay

open indicator_and_power_decay in
theorem main_approximation_bound_diophantine_approximation_main_10_2 (hH : field_galois_approximation.uniform_nonempty_property L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c → ∀ F : E.construction_parameters_structure, (F.M : ℝ) ≤ E.Z ^ κ →
    inner_product_form (E.S.residual_map F.p) (E.S.residual_map F.Y_sum_component) ≤ norm_from_origin F.Y_sum_component ^ 2 + (E.Z ^ k)⁻¹ ∧ norm_from_origin F.Y_sum_component ^ 2 ≤ inner_product_form F.p F.Y_sum_component + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k', c₁, h₁⟩ := pairing_bound_by_sum_of_terms (L := L) (κ + 1) (k + 1)
  obtain ⟨c₂, h₂⟩ := inverse_power_approximation_diophantine_approximation_main_10 hH k'
  obtain ⟨c₃, h₃⟩ := existence_of_constants (L := L)
  obtain ⟨c₄, h₄⟩ := sieve_construction_and_bounds.approximation_log_bound.stabilizer_preservation.quadratic_approximation_lower_bound hH (k + κ + 1)
  refine ⟨c₁ + c₂ + c₃ + c₄ + κ + k + 3, ?_⟩
  intro E hE F hM
  obtain ⟨h_good_regime, depth_bound_hypothesis, h_q_exists_3, h_le_mul_pow⟩ := h₃ E (hE.mono (by omega)) F
  obtain ⟨-, hhy⟩ := h₂ E (hE.mono (by omega)) F
  obtain ⟨-, hXs, -, h_subset_orbit⟩ := vector_properties F
  have one_point_weighted_sum_probabilistic_independence_bounds : (100 : ℝ) ≤ E.Z := E.lower_bound_z
  have h_z_nonneg : 0 < E.Z := by linarith
  have hc3 : 3 ≤ E.nat_matrix_to_real := le_trans (by omega) hE.1
  have analytic_approx : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.sc_T_lower_bound
  have h_t_pos_2 : 0 < E.sc.T := lt_of_lt_of_le one_pos analytic_approx
  have h_ramification_tower : E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T)⁻¹ := by
    have he : E.sc.e ≤ (E.sc.T ^ E.nat_matrix_to_real)⁻¹ := E.beta_T_bounds.1.1.1
    have hp : E.sc.T ^ 3 ≤ E.sc.T ^ E.nat_matrix_to_real := pow_le_pow_right₀ analytic_approx hc3
    have hpos : 0 < E.sc.T ^ 3 := by positivity
    have h_ratio_bound_6 : E.sc.e ≤ (E.sc.T ^ 3)⁻¹ := le_trans he (inv_anti₀ hpos hp)
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ 3)⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right h_ratio_bound_6 (by positivity)
      _ = (E.sc.T)⁻¹ := by
          have valuation_subring_integral : E.sc.T ≠ 0 := h_t_pos_2.ne'
          field_simp
  have h_torus : E.Z ^ (k + κ + 1) ≤ E.sc.T :=
    le_trans (pow_le_pow_right₀ (by linarith) (by omega)) hE.2.1
  have fractional_bound : (F.M : ℝ) * (E.sc.e * E.sc.T ^ 2) ≤ (E.Z ^ (k + 1))⁻¹ := by
    have omega1_relation : (0 : ℝ) ≤ F.M := Nat.cast_nonneg _
    calc (F.M : ℝ) * (E.sc.e * E.sc.T ^ 2) ≤ F.M * (E.Z ^ (k + κ + 1))⁻¹ :=
          mul_le_mul_of_nonneg_left (h_ramification_tower.trans (inv_anti₀ (by positivity) h_torus)) omega1_relation
      _ ≤ (E.Z ^ (k + 1))⁻¹ := scaled_inverse_power_bound E hM k
  have two_pow_k_bound := power_inverse_doubling_bound E k
  let full_witness_property : Option (Fin F.M) → bounded_measurable_function L := fun i => i.elim F.sigma_r_V fun _ => F.s
  let co : Option (Fin F.M) → bounded_measurable_function L := fun i => i.elim 0 fun _ => F.y
  have h_log_height_bound := h_good_regime F.sigma_r_V (by simp) F.q (by simp)
  have h_pull_family_5 : bounded_measurable_function.is_pull_family E.g F.m (0 : bounded_measurable_function L) := by
    have h := scaling_preservation_diophantine_approximation_main_10 (sieve_construction_and_bounds.filtration_vanishing_and_bilinear_bound.bounded_automorphism_family_at_y F) (t := 0) zero_le_one
    rwa [zero_smul] at h
  have h_norm_bound_9 : ∀ i, E.parameter_size_constraints_complexity_degree_bounds F.m (full_witness_property i) (F.select_dimension i) := by
    intro i
    cases i with
    | none => exact h_log_height_bound
    | some _ => exact h_good_regime F.s (by simp) F.q₁ (by simp)
  have hFc : ∀ i, E.parameter_size_constraints_complexity_degree_bounds F.m (co i) (F.select_dimension i) := by
    intro i
    cases i with
    | none => exact ⟨h_log_height_bound.1, h_log_height_bound.2.1, h_log_height_bound.2.2.1, h_pull_family_5, h_log_height_bound.2.2.2.2⟩
    | some _ => exact h_good_regime F.y (by simp) F.q₁ (by simp)
  have h_closeness_condition_3 : E.closeness_condition F.m (2 * F.r) (E.Z ^ k')⁻¹ (0 : bounded_measurable_function L) := by
    intro q q' _ _ X X' _ _ _ _ _
    show dist (E.S.residual_map (E.ℛ.sieve_map_definition 0 q X)) (E.S.residual_map (E.ℛ.sieve_map_definition 0 q' X')) ≤ _
    rw [E.ℛ.zero, E.ℛ.zero, dist_self]
    positivity
  have h_transform_set : ∀ i, E.closeness_condition F.m (2 * F.r) (E.Z ^ k')⁻¹ (co i) := by
    intro i
    cases i with
    | none => exact h_closeness_condition_3
    | some _ => exact hhy
  have hSo : ∀ i, E.good_norm_condition F.m (2 * F.r) (F.select_dimension i) := by
    intro i
    cases i with
    | none => exact depth_bound_hypothesis F.q (by simp)
    | some _ => exact depth_bound_hypothesis F.q₁ (by simp)
  have h_is_open_t : ∀ i, F.select_dimension i * E.Υ ≤ E.top := by
    intro i
    cases i with
    | none => exact h_q_exists_3
    | some _ => exact h_le_mul_pow
  have hUo : ∀ i, uniform_random_variable (F.select_vector i) := (indep_pi_iff.mp h_subset_orbit).1
  have to_witness : ∀ {a : bounded_measurable_function L} {q : ℕ}, E.parameter_size_constraints_complexity_degree_bounds F.m a q → spectral_character_approximation.chain_and_tails_property E.w E.sc E.nat_matrix_to_real E.B F.m a :=
    fun h => ⟨h.1, h.2.1, E.g, E.beta_T_bounds, E.beta_times_t_le_b_2, h.2.2.2.1⟩
  have h_sc_reaches : ∀ i, is_nonpositive_on_special_set (E.ℛ.sieve_map_definition (full_witness_property i) (F.select_dimension i) (F.select_vector i)) :=
    fun i => E.ℛ.apply_satisfies _ (to_witness (h_norm_bound_9 i)) (h_norm_bound_9 i).2.2.2.2 (hUo i)
  have h_witness_59 : ∀ i, stabilizer_of_coloring (F.select_vector i) (E.ℛ.sieve_map_definition (full_witness_property i) (F.select_dimension i) (F.select_vector i)) :=
    fun i => E.ℛ.fix _ (to_witness (h_norm_bound_9 i)) (h_norm_bound_9 i).2.2.2.2 (hUo i)
  have h_n_ne_zero : ∀ i, is_nonpositive_on_special_set (E.ℛ.sieve_map_definition (co i) (F.select_dimension i) (F.select_vector i)) :=
    fun i => E.ℛ.apply_satisfies _ (to_witness (hFc i)) (hFc i).2.2.2.2 (hUo i)
  have h_analytic_at_2 : ∀ i, stabilizer_of_coloring (F.select_vector i) (E.ℛ.sieve_map_definition (co i) (F.select_dimension i) (F.select_vector i)) :=
    fun i => E.ℛ.fix _ (to_witness (hFc i)) (hFc i).2.2.2.2 (hUo i)
  have hp : E.product_construction_diophantine_approximation_main_10 full_witness_property F.select_dimension F.select_vector = F.p := spectral_character_approximation.sieve_data_structure_spectral_character_approximation.option_indexed_sum_decomposition h_subset_orbit _ h_sc_reaches h_witness_59
  have unique_derivation_implies_homogeneous_irreducibility : E.product_construction_diophantine_approximation_main_10 co F.select_dimension F.select_vector = F.Y_sum_component := by
    refine (spectral_character_approximation.sieve_data_structure_spectral_character_approximation.option_indexed_sum_decomposition h_subset_orbit _ h_n_ne_zero h_analytic_at_2).trans ?_
    show E.ℛ.sieve_map_definition 0 F.q F.X ⊞₂ F.Y_sum_component = F.Y_sum_component
    rw [E.ℛ.zero, normed_smul_metric_space.midpoint_zero_left]
  have hfy := h_good_regime F.y (by simp) F.q₁ (by simp)
  have four_k_eq : ∀ j, uniform_random_variable (F.is_bounded_element_bounded_integer_matrix_constructions j) := (indep_pi_iff.mp hXs).1
  have h_13 : ∀ j, is_nonpositive_on_special_set (E.ℛ.sieve_map_definition F.y F.q₁ (F.is_bounded_element_bounded_integer_matrix_constructions j)) := fun j => E.ℛ.apply_satisfies _ (to_witness hfy) hfy.2.2.2.2 (four_k_eq j)
  have primitive_recursive_primitive_recursive_approximation_3 : ∀ j, stabilizer_of_coloring (F.is_bounded_element_bounded_integer_matrix_constructions j) (E.ℛ.sieve_map_definition F.y F.q₁ (F.is_bounded_element_bounded_integer_matrix_constructions j)) :=
    fun j => E.ℛ.fix _ (to_witness hfy) hfy.2.2.2.2 (four_k_eq j)
  have h_norm_sq_eq_2 : norm_from_origin F.Y_sum_component ^ 2 = ∑ j, norm_from_origin (E.ℛ.sieve_map_definition F.y F.q₁ (F.is_bounded_element_bounded_integer_matrix_constructions j)) ^ 2 := by
    rw [← normed_smul_metric_space.norm_sq_eq_sq_norm]
    rw [show F.Y_sum_component = span_of_finset_pairwise Finset.univ fun j => E.ℛ.sieve_map_definition F.y F.q₁ (F.is_bounded_element_bounded_integer_matrix_constructions j) from rfl]
    rw [spectral_character_approximation.sieve_data_structure_spectral_character_approximation.pairing_with_sum hXs _ _ h_13 h_13 primitive_recursive_primitive_recursive_approximation_3 primitive_recursive_primitive_recursive_approximation_3]
    simp only [normed_smul_metric_space.norm_sq_eq_sq_norm]
  constructor
  ·
    have hmm := h₁ E (hE.mono (by omega)) F.m (2 * F.r) full_witness_property co F.select_dimension F.select_vector ?_ ?_ h_norm_bound_9 hFc h_transform_set hSo h_is_open_t h_subset_orbit
    · rw [hp, unique_derivation_implies_homogeneous_irreducibility, Fintype.sum_option] at hmm
      have hsum : ∑ j : Fin F.M, automorphism_family_weight F.m (co (some j)) = F.M * automorphism_family_distance F.m F.y F.y := by
        show ∑ _j : Fin F.M, automorphism_family_weight F.m F.y = _
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, y_function_power_identity]
      have h0 : automorphism_family_weight F.m (co none) = 0 := automorphism_family_weight_at_zero_is_zero F.m
      rw [hsum, h0, zero_add] at hmm
      have h_poly_ineq_5 : ∀ j, automorphism_family_distance F.m F.y F.y - E.sc.e * E.sc.T ^ 2 ≤ norm_from_origin (E.ℛ.sieve_map_definition F.y F.q₁ (F.is_bounded_element_bounded_integer_matrix_constructions j)) ^ 2 := by
        intro j
        have h := spectral_character_approximation.sieve_data_structure_spectral_character_approximation.resultant_difference_bound E.ℛ (by omega) (by omega) (to_witness hfy) (to_witness hfy)
          hfy.2.2.2.2 (four_k_eq j)
        rw [normed_smul_metric_space.norm_sq_eq_sq_norm] at h
        linarith [(abs_le.mp h).1]
      have hs := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h_poly_ineq_5 j
      rw [Finset.sum_sub_distrib] at hs
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
      rw [h_norm_sq_eq_2]
      nlinarith [fractional_bound, two_pow_k_bound]
    · rw [Fintype.card_option, Fintype.card_fin, pow_succ]
      push_cast
      have h1 : (1 : ℝ) ≤ E.Z ^ κ := one_le_pow₀ (by linarith)
      nlinarith
    · have hr : (F.r : ℝ) ≤ F.m := by exact_mod_cast F.r_le
      have hm := F.m_le_z
      have hZ2 : 2 ≤ E.Z * E.Z := by nlinarith
      push_cast
      nlinarith
  ·
    have hip : inner_product_form F.p F.Y_sum_component = ∑ j, inner_product_form (E.ℛ.sieve_map_definition F.s F.q₁ (F.is_bounded_element_bounded_integer_matrix_constructions j)) (E.ℛ.sieve_map_definition F.y F.q₁ (F.is_bounded_element_bounded_integer_matrix_constructions j)) := by
      rw [← hp, ← unique_derivation_implies_homogeneous_irreducibility]
      unfold main_structure_spectral_character_approximation.product_construction_diophantine_approximation_main_10
      rw [spectral_character_approximation.sieve_data_structure_spectral_character_approximation.pairing_with_sum h_subset_orbit _ _ h_sc_reaches h_n_ne_zero h_witness_59 h_analytic_at_2, Fintype.sum_option]
      have h0 : inner_product_form (E.ℛ.sieve_map_definition (full_witness_property none) (F.select_dimension none) (F.select_vector none)) (E.ℛ.sieve_map_definition (co none) (F.select_dimension none) (F.select_vector none)) = 0 := by
        show inner_product_form (E.ℛ.sieve_map_definition F.sigma_r_V F.q F.X) (E.ℛ.sieve_map_definition 0 F.q F.X) = 0
        rw [E.ℛ.zero]
        exact inner_product_form_at_zero_is_zero _
      rw [h0, zero_add]
      rfl
    have h_poly_ineq_5 : ∀ j, norm_from_origin (E.ℛ.sieve_map_definition F.y F.q₁ (F.is_bounded_element_bounded_integer_matrix_constructions j)) ^ 2 - (E.Z ^ (k + κ + 1))⁻¹ ≤
        inner_product_form (E.ℛ.sieve_map_definition F.s F.q₁ (F.is_bounded_element_bounded_integer_matrix_constructions j)) (E.ℛ.sieve_map_definition F.y F.q₁ (F.is_bounded_element_bounded_integer_matrix_constructions j)) := by
      intro j
      rw [normed_smul_metric_space.inner_symm_normed_cone_structure]
      exact h₄ E (hE.mono (by omega)) F j
    have hs := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h_poly_ineq_5 j
    rw [Finset.sum_sub_distrib] at hs
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    have hMk := scaled_inverse_power_bound E hM k
    rw [hip, h_norm_sq_eq_2]
    nlinarith [hMk, two_pow_k_bound, inv_pos.mpr (pow_pos h_z_nonneg (k + 1))]

end spectral_character_approximation.main_structure_spectral_character_approximation

end
