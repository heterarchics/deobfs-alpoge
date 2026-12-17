module
public import Proofs.ai_transformed_family_weights
public import Proofs.kernel_decomposition_product
public import Proofs.kernel_quotient_decomposition
public import Proofs.witt_vector_nonzero_bounds
public import Proofs.entropy_energy_bounds_2
public import Proofs.isometry_predicate_property
public import Proofs.galois_approximation_norm
public import Proofs.zmod_lift_independence
public import Proofs.equidistribution_relabeling
public import Proofs.field_isometry_condition

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : main_construction_data_additive_combinatorics_sieve L} {c c₁ k : ℕ} {κ : Type} [Fintype κ]
  [DecidableEq κ] {bounding_function_computation_height_and_lattice_definitions : κ → ℕ} [∀ α, NeZero (bounding_function_computation_height_and_lattice_definitions α)] {rho_image_in_ball_2 : ℕ} [NeZero rho_image_in_ball_2]

namespace large_construction_data
variable (D : large_construction_data w c c₁ k κ bounding_function_computation_height_and_lattice_definitions rho_image_in_ball_2) {X : κ × Fin D.N → product_finite_type → vec_mod_q w.D rho_image_in_ball_2}

theorem algebraic_independence_of_translated_element (p : place_type_measure_minkowski_constructions L) (i : κ × Fin D.N) : measurable_wrt (D.pair_with_ideal_elem X p i) (X i) := by
  intro o o' h
  simp only [pair_with_ideal_elem, lift_to_ring_of_integers, residue_map_algebraic_independence_transformed_family, main_construction_data_additive_combinatorics_sieve.twisted_module_map, h]

theorem algebraic_independence_of_base_element (i : κ × Fin D.N) : measurable_wrt (D.pair_with_residue_construction X i) (X i) := by
  intro o o' h
  simp only [pair_with_residue_construction, lift_to_ring_of_integers, residue_map_algebraic_independence_transformed_family, main_construction_data_additive_combinatorics_sieve.twisted_module_map, h]

theorem derivative_shift_measurable_wrt_original (p : place_type_measure_minkowski_constructions L) : measurable_wrt (fun o i => D.pair_with_ideal_elem X p i o) (fun o i => X i o) := by
  intro o o' h
  funext i
  exact D.algebraic_independence_of_translated_element p i o o' (congrFun h i)

theorem base_derivative_preserves_relation : measurable_wrt (fun o i => D.pair_with_residue_construction X i o) (fun o i => X i o) := by
  intro o o' h
  funext i
  exact D.algebraic_independence_of_base_element i o o' (congrFun h i)

theorem measurable_family_decomposition (hX : uniform_random_variable fun o i => X i o) : (∀ i, uniform_random_variable (X i)) ∧ mutually_independent X := indep_pi_iff.mp hX

theorem shifted_derivative_is_loc (hX : uniform_random_variable fun o i => X i o) (p : place_type_measure_minkowski_constructions L) (i : κ × Fin D.N) : Loc (D.pair_with_ideal_elem X p i) :=
  ((D.measurable_family_decomposition hX).1 i).1.pair_relation_base (D.algebraic_independence_of_translated_element p i)

theorem shifted_derivative_has_property (hX : uniform_random_variable fun o i => X i o) (p : place_type_measure_minkowski_constructions L) : mutually_independent (D.pair_with_ideal_elem X p) :=
  additive_combinatorics_sieve.mutually_independent.equidistribution_transfer_additive_combinatorics_sieve (D.measurable_family_decomposition hX).2 (D.algebraic_independence_of_translated_element p)

theorem base_derivative_is_loc (hX : uniform_random_variable fun o i => X i o) : Loc fun o i => D.pair_with_residue_construction X i o :=
  Loc.iInf_mem_x fun i => ((D.measurable_family_decomposition hX).1 i).1.pair_relation_base (D.algebraic_independence_of_base_element i)

open Classical in
theorem transformed_family_has_property (hX : uniform_random_variable fun o i => X i o) (p : place_type_measure_minkowski_constructions L) : is_nonpositive_on_special_set (D.place_scaled_matrix X p) := by
  unfold place_scaled_matrix
  split_ifs
  · exact partial_rref_form.entropy_sum_is_bounded w.tomasking_structure _ _ (D.shifted_derivative_has_property hX p) (D.shifted_derivative_is_loc hX p)
  · exact (loc_implies_of_construction (D.base_derivative_is_loc hX)).smul _

open Classical in
theorem transformed_family_relation (hX : uniform_random_variable fun o i => X i o) (p : place_type_measure_minkowski_constructions L) : stabilizer_of_coloring (fun o i => X i o) (D.place_scaled_matrix X p) := by
  unfold place_scaled_matrix
  split_ifs
  · exact (partial_rref_form.entropy_sum_is_measurable w.tomasking_structure _ _ (D.shifted_derivative_is_loc hX p)).mono (D.derivative_shift_measurable_wrt_original p)
  · exact entropy_decomposition_determinant.probabilistic_independence_bounds.iterated_step.scalar_mul_preserves_vanishing ((W_Z_satisfies_predicate (D.base_derivative_is_loc hX)).mono D.base_derivative_preserves_relation) _

open Classical in
theorem transformed_family_bound (hX : uniform_random_variable fun o i => X i o) (p : place_type_measure_minkowski_constructions L) : field_surj_onto w.tomasking_structure (D.place_scaled_matrix X p) := by
  unfold place_scaled_matrix
  split_ifs
  · exact partial_rref_form.tower_eval_bound w.tomasking_structure _ _ (D.shifted_derivative_has_property hX p) (D.shifted_derivative_is_loc hX p)
  · exact (to_is_integral (D.base_derivative_is_loc hX)).smul _

theorem special_transform_properties (hX : uniform_random_variable fun o i => X i o) :
    (D.build_matrix_field X).step_mean = 0 ∧ is_nonpositive_on_special_set (D.build_matrix_field X) ∧ stabilizer_of_coloring (fun o i => X i o) (D.build_matrix_field X) :=
  ⟨(loc_implies_of_construction (D.base_derivative_is_loc hX)).step_mean, loc_implies_of_construction (D.base_derivative_is_loc hX), (W_Z_satisfies_predicate (D.base_derivative_is_loc hX)).mono D.base_derivative_preserves_relation⟩


theorem beta_lower_bound_algebraic_independence_transformed_family : 1 ≤ D.g.β := (one_le_pow₀ D.h_one_le_r).trans D.h_rc_le_beta

theorem T_lower_bound : (2 : ℝ) ≤ D.sc.T := by
  have h : (2 : ℝ) ≤ ((D.q₀ : ℕ) : ℝ) := by exact_mod_cast D.q₀.2.two_le
  exact h.trans D.q_le_two_x

theorem beta_times_T_positive : 0 < D.g.β * D.sc.T := mul_pos (by linarith [D.beta_lower_bound_algebraic_independence_transformed_family]) (by linarith [D.T_lower_bound])

theorem log_cardinality_of_selected_set_bounded_by_D_z : Real.log (Fintype.card (vec_mod_q w.D rho_image_in_ball_2)) ≤ D.z := by
  have h : Real.log (Fintype.card (vec_mod_q w.D rho_image_in_ball_2)) = (Fintype.card w.D : ℝ) * Real.log rho_image_in_ball_2 := by
    show Real.log (Fintype.card (w.D → ZMod rho_image_in_ball_2)) = _
    rw [Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
  rw [h]; exact D.card_log_bound_5

theorem D_z_is_nonnegative : 0 ≤ D.z := by
  have h : (1 : ℝ) ≤ Fintype.card (vec_mod_q w.D rho_image_in_ball_2) := by exact_mod_cast Fintype.card_pos
  exact (Real.log_nonneg h).trans D.log_cardinality_of_selected_set_bounded_by_D_z

open Classical in
theorem transformed_family_main_bound (hX : uniform_random_variable fun o i => X i o) {p : place_type_measure_minkowski_constructions L} (hp : p ∈ D.Ps ∪ D.P₂) :
    norm_from_origin (D.place_scaled_matrix X p) ≤ min (D.place_weight_algebraic_independence_transformed_family p) (D.g.β * D.sc.T) * Real.sqrt (Fintype.card κ * D.N * D.z) := by
  set m := min (D.place_weight_algebraic_independence_transformed_family p) (D.g.β * D.sc.T) with hm
  have hz := D.D_z_is_nonnegative
  have hcard : (Fintype.card (κ × Fin D.N) : ℝ) = Fintype.card κ * D.N := by
    rw [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have hA : 0 ≤ (Fintype.card κ : ℝ) * D.N * D.z := by positivity
  have hsq : (m * Real.sqrt (Fintype.card κ * D.N * D.z)) ^ 2 = m ^ 2 * (Fintype.card κ * D.N * D.z) := by
    rw [mul_pow, Real.sq_sqrt hA]
  have h_continuous_on_3 : ∀ i, H (X i) ≤ D.z := fun i => by
    rw [((D.measurable_family_decomposition hX).1 i).H]; exact D.log_cardinality_of_selected_set_bounded_by_D_z
  by_cases hP : p ∈ D.Ps
  · have hm0 : 0 ≤ m := le_min (by simp only [place_weight_algebraic_independence_transformed_family, if_pos hP]; exact D.galois_approx_nonneg p) D.beta_times_T_positive.le
    have hs : ∀ i : κ × Fin D.N, ((D.s i.1 p).toNNReal : ℝ) ≤ m := fun i => by
      rw [Real.coe_toNNReal']
      refine max_le (le_min ?_ ?_) hm0
      · simp only [place_weight_algebraic_independence_transformed_family, if_pos hP]; exact D.infl_s_le_iterate _ _
      · rcases D.s_bounded i.1 p with h | h
        · rw [h]; exact D.beta_times_T_positive.le
        · exact h.2
    have key : norm_from_origin (D.place_scaled_matrix X p) ^ 2 ≤ (m * Real.sqrt (Fintype.card κ * D.N * D.z)) ^ 2 := by
      rw [hsq]
      simp only [place_scaled_matrix, if_pos hP]
      rw [partial_rref_form.scaled_function_integral_identity w.tomasking_structure _ _ (D.shifted_derivative_has_property hX p) (D.shifted_derivative_is_loc hX p)]
      calc ∑ i, ((D.s i.1 p).toNNReal : ℝ) ^ 2 * H (D.pair_with_ideal_elem X p i)
          ≤ ∑ _i : κ × Fin D.N, m ^ 2 * D.z := by
            refine Finset.sum_le_sum fun i _ => ?_
            have h1 : H (D.pair_with_ideal_elem X p i) ≤ D.z :=
              (entropy_deterministic_map ((D.measurable_family_decomposition hX).1 i).1 (D.algebraic_independence_of_translated_element p i)).trans (h_continuous_on_3 i)
            exact mul_le_mul (pow_le_pow_left₀ (NNReal.coe_nonneg _) (hs i) 2) h1 (entropy_nonneg_of_random_variable _) (sq_nonneg _)
        _ = m ^ 2 * (Fintype.card κ * D.N * D.z) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]; ring
    exact (pow_le_pow_iff_left₀ (dist_nonneg) (by positivity) two_ne_zero).1 key
  · have hQ : p ∈ D.P₂ := (Finset.mem_union.1 hp).resolve_left hP
    have ha₂ : 0 ≤ D.a₂ := (div_nonneg (by linarith [D.beta_lower_bound_algebraic_independence_transformed_family]) (by linarith [D.T_lower_bound])).trans D.beta_ratio_le
    have tau_eval_bound : m = D.a₂ := by
      simp only [hm, place_weight_algebraic_independence_transformed_family, if_neg hP, if_pos hQ]; exact min_eq_left D.a2_le_gbeta_t
    have key : norm_from_origin (D.place_scaled_matrix X p) ^ 2 ≤ (m * Real.sqrt (Fintype.card κ * D.N * D.z)) ^ 2 := by
      rw [hsq]
      simp only [place_scaled_matrix, if_neg hP]
      rw [normed_smul_metric_space.norm_smul_nnreal, mul_pow, build_matrix_field, norm_sq_W_eq_H (D.base_derivative_is_loc hX), Real.coe_toNNReal _ ha₂, tau_eval_bound]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      calc H (fun o i => D.pair_with_residue_construction X i o) ≤ H (fun o i => X i o) := entropy_deterministic_map (hX.1) D.base_derivative_preserves_relation
        _ = (Fintype.card (κ × Fin D.N) : ℝ) * Real.log (Fintype.card (vec_mod_q w.D rho_image_in_ball_2)) := by
            rw [hX.H, Fintype.card_fun, Nat.cast_pow, Real.log_pow]
        _ ≤ (Fintype.card (κ × Fin D.N) : ℝ) * D.z :=
            mul_le_mul_of_nonneg_left D.log_cardinality_of_selected_set_bounded_by_D_z (Nat.cast_nonneg _)
        _ = Fintype.card κ * D.N * D.z := by rw [hcard]
    exact (pow_le_pow_iff_left₀ (dist_nonneg) (by rw [tau_eval_bound]; positivity) two_ne_zero).1 key

open Classical in
theorem weight_bound_by_primes (hX : uniform_random_variable fun o i => X i o) :
    w.weighted_log_distance (D.ν X) ≤ ∑ p ∈ D.Ps ∪ D.P₂, w.normalized_log_norm_field_ext_galois_submodule p * (min (D.place_weight_algebraic_independence_transformed_family p) (D.g.β * D.sc.T) *
      Real.sqrt (Fintype.card κ * D.N * D.z)) :=
  weight_bound_sum_log_M (D.place_scaled_matrix X) _ fun p hp => by
    rw [zero_coboundary_is_identity (D.transformed_family_has_property hX p).step_mean]
    exact D.transformed_family_main_bound hX hp

open Classical in
theorem product_equals_local_invariant (hX : uniform_random_variable fun o i => X i o) {p : place_type_measure_minkowski_constructions L} (hp : p ∈ D.Ps ∪ D.P₂) :
    span_of_finset_pairwise Finset.univ (fun i : κ × Fin D.N => (D.weight_function_algebraic_independence_transformed_family i.1 p).toNNReal • kernel_quotient_path_construction w.W (fun o =>
      (Ideal.Quotient.mk (D.place_ideal p) (w.twisted_module_map 1 (fun o => reduce_mod_n (bounding_function_computation_height_and_lattice_definitions i.1) (X i o)) o),
        quotient_by_omega (D.Ω i.1) (reduce_mod_n (bounding_function_computation_height_and_lattice_definitions i.1) (X i o)), quotient_mod_v (bounding_function_computation_height_and_lattice_definitions i.1) (D.v' i.1) (X i o)))) = D.place_scaled_matrix X p :=
  kernel_decomposition_product.weighted_sum_equals_target D hX hp

open Classical in
theorem product_equals_local_invariant_variant (hX : uniform_random_variable fun o i => X i o) {p : place_type_measure_minkowski_constructions L} (hp : p ∈ D.Ps ∪ D.P₂) :
    span_of_finset_pairwise Finset.univ (fun i : κ × Fin D.N => (D.weight_function_algebraic_independence_transformed_family i.1 p).toNNReal • kernel_quotient_path_construction w.W (fun o =>
      (Ideal.Quotient.mk (D.place_ideal p) (w.twisted_module_map D.σ (X i) o), quotient_by_omega (D.Ω i.1) (X i o), ()))) = D.place_scaled_matrix X p :=
  weighted_indicator_integral.product_decomposition_eq_target D hX hp

open Classical in
theorem log_sum_bound_by_entropy (hX : uniform_random_variable fun o i => X i o) :
    ∑ p ∈ D.Ps ∪ D.P₂, w.normalized_log_norm_field_ext_galois_submodule p * ∑ i : κ × Fin D.N, D.weight_function_algebraic_independence_transformed_family i.1 p * Real.log (Nat.card (D.ne_pair_subtype i.1)) ≤
      field_element_sum (D.ν X) (kernel_quotient_path_construction w.W fun o i => quotient_mod_v (bounding_function_computation_height_and_lattice_definitions i.1) (D.v' i.1) (X i o)) +
        field_element_sum (D.ν X) (kernel_quotient_path_construction w.W fun o i => split_with_pre_reduce w.m0 (D.M i.1) D.v₁ (bounding_function_computation_height_and_lattice_definitions i.1) (X i o)) :=
  field_nonzero_log_bound.log_card_sum_bound D hX

end large_construction_data
end additive_combinatorics_sieve.Field.field_galois_approximation
