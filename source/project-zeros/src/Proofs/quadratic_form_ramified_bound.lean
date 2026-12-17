module

public import Proofs.sieve_construction
public import Proofs.bounded_automorphism_family
public import Proofs.field_degree_bound
public import Proofs.quadratic_approximation_bound_2
public import Proofs.measurable_partition_fiber
public import Proofs.reduction_distance_bounds
public import Proofs.product_pairwise_distance
public import Proofs.independent_sum_decompose
public import Proofs.lipschitz_entropy_lower_bound

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.sieve_construction_and_bounds.approximation_log_bound
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem quadratic_form_lower_bound_ramified_vanishing_bounds (hH : field_galois_approximation.uniform_nonempty_property L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ F : E.construction_parameters_structure, (F.M : ℝ) ≤ E.Z ^ κ →
      (E.A : ℝ) * norm_from_origin F.Y_sum_component ^ 2 - E.g.β * (E.Z ^ k)⁻¹ ≤ (E.A : ℝ) * inner_product_form F.Y_sum_component (base_sieve_def F) := by
  intro κ k
  obtain ⟨c₁, hc₁⟩ := filtration_vanishing_and_bilinear_bound.property_q1_holds (L := L)
  obtain ⟨c₂, hc₂⟩ := stabilizer_preservation.quadratic_approximation_lower_bound hH (k + κ + 1)
  refine ⟨c₁ + c₂, ?_⟩
  intro E hE F hM
  classical
  have hq₁ : spectral_character_approximation.is_admissible_packing E.w E.sc F.m F.q₁ := hc₁ E (hE.mono (by omega)) F
  have h_poly_ineq_5 := hc₂ E (hE.mono (by omega)) F
  have hXs : uniform_random_variable (fun ω k' => F.is_bounded_element_bounded_integer_matrix_constructions k' ω) :=
    independent_family_measure.pair_independent_snd (E := F.X) (E' := fun ω k' => F.is_bounded_element_bounded_integer_matrix_constructions k' ω) F.unit_interval_measure
  have four_k_eq : ∀ k', uniform_random_variable (F.is_bounded_element_bounded_integer_matrix_constructions k') := (indep_pi_iff (E := F.is_bounded_element_bounded_integer_matrix_constructions)).mp hXs |>.1
  have to_witness : ∀ a : bounded_measurable_function L, bounded_measurable_function.is_pull_family E.g F.m a → spectral_character_approximation.chain_and_tails_property E.w E.sc E.nat_matrix_to_real E.B F.m a :=
    fun a h => ⟨F.m_ge_one, F.m_le_n, E.g, E.beta_T_bounds, E.beta_times_t_le_b_2, h⟩
  have h_t_eq_s := to_witness _ (filtration_vanishing_and_bilinear_bound.bounded_automorphism_family_at_y F)
  have hTs := to_witness _ (filtration_vanishing_and_bilinear_bound.bounded_automorphism_family_at_s F)
  have h_13 : ∀ j, is_nonpositive_on_special_set (E.ℛ.sieve_map_definition F.y F.q₁ (F.is_bounded_element_bounded_integer_matrix_constructions j)) := fun j => E.ℛ.apply_satisfies _ h_t_eq_s hq₁ (four_k_eq j)
  have primitive_recursive_primitive_recursive_approximation_3 : ∀ j, stabilizer_of_coloring (F.is_bounded_element_bounded_integer_matrix_constructions j) (E.ℛ.sieve_map_definition F.y F.q₁ (F.is_bounded_element_bounded_integer_matrix_constructions j)) := fun j => E.ℛ.fix _ h_t_eq_s hq₁ (four_k_eq j)
  have hsN : ∀ j, is_nonpositive_on_special_set (E.ℛ.sieve_map_definition F.s F.q₁ (F.is_bounded_element_bounded_integer_matrix_constructions j)) := fun j => E.ℛ.apply_satisfies _ hTs hq₁ (four_k_eq j)
  have hsF : ∀ j, stabilizer_of_coloring (F.is_bounded_element_bounded_integer_matrix_constructions j) (E.ℛ.sieve_map_definition F.s F.q₁ (F.is_bounded_element_bounded_integer_matrix_constructions j)) := fun j => E.ℛ.fix _ hTs hq₁ (four_k_eq j)
  have h1 : inner_product_form F.Y_sum_component (base_sieve_def F) =
      ∑ j, inner_product_form (E.ℛ.sieve_map_definition F.y F.q₁ (F.is_bounded_element_bounded_integer_matrix_constructions j)) (E.ℛ.sieve_map_definition F.s F.q₁ (F.is_bounded_element_bounded_integer_matrix_constructions j)) :=
    spectral_character_approximation.sieve_data_structure_spectral_character_approximation.pairing_with_sum hXs _ _ h_13 hsN primitive_recursive_primitive_recursive_approximation_3 hsF
  have h2 : norm_from_origin F.Y_sum_component ^ 2 = ∑ j, norm_from_origin (E.ℛ.sieve_map_definition F.y F.q₁ (F.is_bounded_element_bounded_integer_matrix_constructions j)) ^ 2 := by
    rw [← normed_smul_metric_space.norm_sq_eq_sq_norm]
    rw [show F.Y_sum_component = span_of_finset_pairwise Finset.univ fun j => E.ℛ.sieve_map_definition F.y F.q₁ (F.is_bounded_element_bounded_integer_matrix_constructions j) from rfl]
    rw [spectral_character_approximation.sieve_data_structure_spectral_character_approximation.pairing_with_sum hXs _ _ h_13 h_13 primitive_recursive_primitive_recursive_approximation_3 primitive_recursive_primitive_recursive_approximation_3]
    simp only [normed_smul_metric_space.norm_sq_eq_sq_norm]
  have h3 : ∑ j, norm_from_origin (E.ℛ.sieve_map_definition F.y F.q₁ (F.is_bounded_element_bounded_integer_matrix_constructions j)) ^ 2 ≤
      ∑ j, inner_product_form (E.ℛ.sieve_map_definition F.y F.q₁ (F.is_bounded_element_bounded_integer_matrix_constructions j)) (E.ℛ.sieve_map_definition F.s F.q₁ (F.is_bounded_element_bounded_integer_matrix_constructions j)) +
        (F.M : ℝ) * (E.Z ^ (k + κ + 1))⁻¹ := by
    have hs := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h_poly_ineq_5 j
    rw [Finset.sum_sub_distrib] at hs
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    linarith
  have jac_det_field : (1 : ℝ) ≤ E.Z := by linarith [E.lower_bound_z]
  have h_z_nonneg : (0 : ℝ) < E.Z := by linarith
  have beta_ne_zero : 0 < E.g.β := E.g.beta_pos_x
  have hA : ((E.A : ℝ≥0) : ℝ) = E.g.β * E.Z := Real.coe_toNNReal _ (by positivity)
  have h_set_eq_2 : 0 < E.Z ^ k := pow_pos h_z_nonneg k
  have h_le_self_pow_2 : 0 < E.Z ^ κ := pow_pos h_z_nonneg κ
  have v_le_bound_expr : E.Z * ((F.M : ℝ) * (E.Z ^ (k + κ + 1))⁻¹) ≤ (E.Z ^ k)⁻¹ := by
    have he : E.Z * ((F.M : ℝ) * (E.Z ^ (k + κ + 1))⁻¹) = (F.M : ℝ) / E.Z ^ κ * (E.Z ^ k)⁻¹ := by
      rw [pow_add, pow_add, pow_one]
      field_simp
    rw [he]
    calc (F.M : ℝ) / E.Z ^ κ * (E.Z ^ k)⁻¹ ≤ 1 * (E.Z ^ k)⁻¹ := by
          gcongr
          exact (div_le_one h_le_self_pow_2).2 hM
      _ = (E.Z ^ k)⁻¹ := one_mul _
  rw [h1, h2, hA]
  have e1 := mul_le_mul_of_nonneg_left h3 (le_of_lt (mul_pos beta_ne_zero h_z_nonneg))
  have e2 := mul_le_mul_of_nonneg_left v_le_bound_expr beta_ne_zero.le
  nlinarith [e1, e2]

end spectral_character_approximation.main_structure_spectral_character_approximation.sieve_construction_and_bounds.approximation_log_bound

end
