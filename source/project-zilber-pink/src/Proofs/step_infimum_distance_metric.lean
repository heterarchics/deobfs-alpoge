module
public import Proofs.step_submodule_rank_defects
import Proofs.filtration_chain_maps
import Proofs.binary_form_coefficients

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace matrix_step_filtration_foundations
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

namespace matrix_step_function_data_structure
variable {k : ℕ} (D : matrix_step_function_data_structure M k)

private theorem step_sequence_is_monotone (v : Fin k) : Monotone fun j : ℕ => (D.z v).step (D.R v - j) :=
  fun _ _ h => (D.z v).anti (sub_le_sub_left (Nat.cast_le.2 h) _)

private theorem as_infimum_of_steps (e : ℕ) :
    D.atom_collection e = ⨅ v, submodule_filtration_coefficient_maps.negated_fin_embedding (D.g v) (fun j : ℕ => (D.z v).step (D.R v - j)) e := rfl

theorem distance_function_infimum_formula (e : ℕ) : D.atom_collection e = ⨅ v, (reverse_window_sequence (D.z v) (D.R v)).preimage_2 (trunc_times_inverse (D.g v) (2 * D.R v) e) := by
  rw [as_infimum_of_steps]
  refine iInf_congr fun v => submodule_filtration_coefficient_maps.transformed_filtration_truncation (D.det v) (D.step_sequence_is_monotone v) ?_ e
  rw [← (D.int v).2.1]
  congr 1
  push_cast
  ring

theorem distance_function_is_metric : compatible_family_truncated_gauge_approximation.is_stable_under_polynomials D.atom_collection := fun α β e =>
  le_iInf fun v => (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ (iInf_le _ v)).trans (submodule_filtration_coefficient_maps.is_monotone_submodule_filtration_coefficient_maps (D.det v) (D.step_sequence_is_monotone v) α β e)

private theorem distance_increment_step {α β : K} (h : ∀ v, D.g v 0 0 * β - D.g v 0 1 * α ≠ 0) (e : ℕ) :
    (D.atom_collection (e + 1)).preimage_2 (bidiagonal_matrix α β e) = D.atom_collection e := by
  rw [as_infimum_of_steps, as_infimum_of_steps, finite_strict_complete_distance.comap_inf_commutes]
  exact iInf_congr fun v => submodule_filtration_coefficient_maps.transformed_filtration_step_identity (D.det v) (D.step_sequence_is_monotone v) (h v) e

theorem distance_increment_step_pair {α β : K} (h : D.bounded_prime_predicate (β, -α)) (e : ℕ) : (D.atom_collection (e + 1)).preimage_2 (bidiagonal_matrix α β e) = D.atom_collection e :=
  D.distance_increment_step (fun v h0 => h.2 v (by simp only [linear_combination_of_evaluations]; linear_combination h0)) e

private theorem distance_increment_step_product {p : K × K} (hp : D.bounded_prime_predicate p) (e : ℕ) :
    (D.atom_collection (e + 1)).preimage_2 (bidiagonal_matrix p.2 (-p.1) e) = D.atom_collection e :=
  D.distance_increment_step (fun v h0 => hp.2 v (by simp only [linear_combination_of_evaluations]; linear_combination -h0)) e

private theorem total_radius_double_sum : 2 * D.is_real_vector = ∑ v, 2 * D.R v := by rw [is_real_vector, Finset.mul_sum]

private theorem natDegree_bound_step_submodule_rank_defects : D.product_degree_multiplicative.natDegree ≤ 2 * D.is_real_vector := by
  rw [total_radius_double_sum]
  exact (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun v _ => charpoly_coeff_vector_truncation.matrix_entry_polynomial_power_degree_bound _ _ _)

private theorem submodule_bottom_trivial (e : ℕ) : matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (M := M.tomatroid_structure_entropy_decomposition_determinant_4) (poly_coeff_matrix_matrix_step_filtration_foundations D.product_degree_multiplicative e (e + 2 * D.is_real_vector)) ⊥ = ⊥ :=
  companion_matrix_kernel_trivial (cocycle_rotation_degree_bounds.weighted_homogeneous_prod_nonvanishing (fun v => 2 * D.R v) D.det) e _ D.natDegree_bound_step_submodule_rank_defects

private theorem submodule_top_and_bottom_structure (e : ℕ) :
    matroid_structure_entropy_decomposition_determinant_4.Sub.map (M := M.tomatroid_structure_entropy_decomposition_determinant_4) (cocycle_rotation_degree_bounds.block_matrix_entry_definition D.g (fun v => 2 * D.R v) (e + 2 * D.is_real_vector)) ⊤ = ⊤ ∧
      matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (M := M.tomatroid_structure_entropy_decomposition_determinant_4) (cocycle_rotation_degree_bounds.block_matrix_entry_definition D.g (fun v => 2 * D.R v) (e + 2 * D.is_real_vector)) ⊥ =
        matroid_structure_entropy_decomposition_determinant_4.Sub.map (poly_coeff_matrix_matrix_step_filtration_foundations D.product_degree_multiplicative e (e + 2 * D.is_real_vector)) ⊤ := by
  rw [total_radius_double_sum]
  exact pairwise_distinct_eigenvalue_matrix_construction D.g D.det D.reduced_matrix_construction _ e

private theorem as_of (e : ℕ) : D.atom_collection e = (cocycle_rotation_degree_bounds.sigma_submodule_lift (fun v => 2 * D.R v) fun v =>
    reverse_window_sequence (D.z v) (D.R v)).preimage_2 (cocycle_rotation_degree_bounds.block_matrix_entry_definition D.g (fun v => 2 * D.R v) e) := by
  rw [cocycle_rotation_degree_bounds.product_infimum_decomposition, distance_function_infimum_formula]

theorem sub_map_shifted_le_divisor (e : ℕ) :
    matroid_structure_entropy_decomposition_determinant_4.Sub.map (M := M.tomatroid_structure_entropy_decomposition_determinant_4) (poly_coeff_matrix_matrix_step_filtration_foundations D.product_degree_multiplicative e (e + 2 * D.is_real_vector)) ⊤ ≤ D.atom_collection (e + 2 * D.is_real_vector) := by
  rw [← (D.submodule_top_and_bottom_structure e).2, as_of]
  exact matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_mono _ bot_le

private theorem valuation_at_shifted_level_is_top (e : ℕ) : (D.atom_collection (e + 2 * D.is_real_vector)).preimage_2 (poly_coeff_matrix_matrix_step_filtration_foundations D.product_degree_multiplicative e (e + 2 * D.is_real_vector)) = ⊤ :=
  eq_top_iff.2 (matroid_structure_entropy_decomposition_determinant_4.Sub.map_le_iff_le_comap_2.1 (D.sub_map_shifted_le_divisor e))

private theorem cong_app_zero (p : K × K) (A : M.Sub (Fin 0)) : A.map (row_vector_from_pair p 0) = ⊥ := by
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_eq_of_isEmpty A ⊥, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_bot_submodule_lattice_operations_3]

theorem degree_of_module_equals_linear_plus_sum (e : ℕ) :
    finite_strict_complete_distance.theta_log_map (D.atom_collection (e + 2 * D.is_real_vector)) = e * M.lift_sum_formula + ∑ v, ((D.z v).step_mean + D.R v * M.lift_sum_formula) := by
  rw [cocycle_rotation_degree_bounds.rank_decomposition_via_kernel_image (D.submodule_bottom_trivial e) (D.submodule_top_and_bottom_structure e).2, valuation_at_shifted_level_is_top, finite_strict_complete_distance.rank_top_formula,
    as_of, matroid_structure_entropy_decomposition_determinant_4.Sub.comap_map_of_le_pow, (D.submodule_top_and_bottom_structure e).1, top_inf_eq, cocycle_rotation_degree_bounds.card_product_eq_sum, Fintype.card_fin, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [reverse_window_sequence, card_pi_unit_eq_sum, (D.int v).eq_integral_step]
  exact Fin.sum_univ_eq_sum_range (fun i => finite_strict_complete_distance.theta_log_map ((D.z v).step (D.R v - i))) _

private theorem invariant_large_e_equals_base_degree {e : ℕ} (he : 2 * D.is_real_vector < e) : D.t_pow_r_eq e = M.lift_sum_formula := by
  obtain ⟨n, rfl⟩ : ∃ n, e = n + 1 + 2 * D.is_real_vector := ⟨e - 1 - 2 * D.is_real_vector, by omega⟩
  rw [t_pow_r_eq, show n + 1 + 2 * D.is_real_vector - 1 = n + 2 * D.is_real_vector by omega, degree_of_module_equals_linear_plus_sum, degree_of_module_equals_linear_plus_sum]
  push_cast
  ring

theorem eval_odd_identity_via_good_point {p : K × K} (hp : D.bounded_prime_predicate p) (e : ℕ) :
    finite_strict_complete_distance.theta_log_map (M := M) ((D.atom_collection e).map (row_vector_from_pair p e)) = D.t_pow_r_eq e := by
  cases e with
  | zero => simp [cong_app_zero, t_pow_r_eq, finite_strict_complete_distance.rank_bot_zero]
  | succ e =>
    rw [t_pow_r_eq, linear_product_factorization_valuations.decomposition_linear_product_factorization_valuations hp.1 (D.atom_collection (e + 1)), D.distance_increment_step_product hp e, Nat.add_sub_cancel]
    ring

theorem map_divisor_monotone {p : K × K} (hp : p ≠ 0) : Monotone fun e => (D.atom_collection e).map (row_vector_from_pair p e) :=
  linear_product_factorization_valuations.evaluation_mono D.distance_function_is_metric hp

theorem mapped_module_is_top_large_e {p : K × K} (hp : D.bounded_prime_predicate p) {e : ℕ} (he : 2 * D.is_real_vector < e) : (D.atom_collection e).map (row_vector_from_pair p e) = ⊤ :=
  finite_strict_complete_distance.rank_antisymm_matroid_filtration_valuation_3 le_top (by simp [D.eval_odd_identity_via_good_point hp, D.invariant_large_e_equals_base_degree he, finite_strict_complete_distance.rank_top_formula])

private theorem conductor_function_antitone : Antitone D.property_R_monotone_with_params := fun a b h =>
  Int.toNat_le_toNat (by have := Int.ceil_mono h; omega)

private theorem conductor_function_locally_constant (a : ℝ) : ∃ ε > 0, ∀ s ∈ Set.Ioc (a - ε) a, D.property_R_monotone_with_params s = D.property_R_monotone_with_params a :=
  ⟨a - (⌈a⌉ - 1), by linarith [Int.ceil_lt_add_one a], fun s hs => by
    have h : ⌈s⌉ = ⌈a⌉ := Int.ceil_eq_iff.2 ⟨by linarith [hs.1], hs.2.trans (Int.le_ceil a)⟩
    simp only [property_R_monotone_with_params, h]⟩

private theorem conductor_bound_at_neg_conductor : 2 * D.is_real_vector < D.property_R_monotone_with_params (-D.is_real_vector) := by
  simp only [property_R_monotone_with_params, Int.ceil_neg, Int.floor_natCast]
  omega

private theorem conductor_function_at_conductor_plus_one_is_zero : D.property_R_monotone_with_params (D.is_real_vector + 1) = 0 := by
  simp [property_R_monotone_with_params]

theorem step_is (p : K × K) (hp : D.bounded_prime_predicate p) : step_function_props fun a => (D.atom_collection (D.property_R_monotone_with_params a)).map (row_vector_from_pair p _) :=
  step_function_props.monotone_bounded_in_class (fun _ _ h => D.map_divisor_monotone hp.1 (D.conductor_function_antitone h))
    (fun a => (D.conductor_function_locally_constant a).imp fun _ ⟨hε, h⟩ => ⟨hε, fun s hs => by rw [h s hs]⟩)
    ⟨-D.is_real_vector, D.mapped_module_is_top_large_e hp D.conductor_bound_at_neg_conductor⟩ ⟨D.is_real_vector + 1, D.conductor_function_at_conductor_plus_one_is_zero ▸ cong_app_zero p _⟩
open Classical in
def box_sum_over_finite_set (p : K × K) : M.F := if hp : D.bounded_prime_predicate p then (D.step_is p hp).to_module_map else 0
theorem step_map_divisor_eval {p : K × K} (hp : D.bounded_prime_predicate p) (a : ℝ) : (D.box_sum_over_finite_set p).step a = (D.atom_collection (D.property_R_monotone_with_params a)).map (row_vector_from_pair p _) := by
  simp [box_sum_over_finite_set, hp]

theorem diag_eq_gen (e : ℕ) : D.shifted_supremum_submodule e e = D.atom_collection e := submodule_filtration_coefficient_maps.restriction_of_self_is_self _
theorem submodule_le_module_at_larger_level {e e' : ℕ} (h : e ≤ e') : D.shifted_supremum_submodule e e' ≤ D.atom_collection e' :=
  submodule_filtration_coefficient_maps.restriction_of_element_le_element D.distance_function_is_metric h

private theorem diag_map_eq_gen_map {p : K × K} (hp : p ≠ 0) {e e' : ℕ} (h : e ≤ e') :
    (D.shifted_supremum_submodule e e').map (row_vector_from_pair p e') = (D.atom_collection e).map (row_vector_from_pair p e) := submodule_filtration_coefficient_maps.restriction_map_pair_eq_map hp h

private theorem valuation_nonzero_at_conductor {p : K × K} (hp : D.bounded_prime_predicate p) : charpoly_coeff_vector_truncation.val p (2 * D.is_real_vector) D.product_degree_multiplicative ≠ 0 := by
  have key : ∀ s : Finset (Fin k), charpoly_coeff_vector_truncation.val p (∑ v ∈ s, 2 * D.R v)
      (∏ v ∈ s, matrix_row_to_poly (D.g v) 0 ^ (2 * D.R v)) = ∏ v ∈ s, D.linear_combination_of_evaluations v p ^ (2 * D.R v) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [charpoly_coeff_vector_truncation.val_expansion_charpoly_coeff_vector_truncation]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha, Finset.prod_insert ha, charpoly_coeff_vector_truncation.val_map_mul p
        (charpoly_coeff_vector_truncation.matrix_entry_polynomial_power_degree_bound _ _ _) ((natDegree_prod_le _ _).trans
          (Finset.sum_le_sum fun v _ => charpoly_coeff_vector_truncation.matrix_entry_polynomial_power_degree_bound _ _ _)), ih,
        charpoly_coeff_vector_truncation.val_row_power]; rfl
  rw [total_radius_double_sum, product_degree_multiplicative, key]
  exact Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ (hp.2 v)

private theorem min_bound_with_conductor (e : ℕ) {e' : ℕ} (h : e' ≠ 0) : min e (2 * D.is_real_vector + 1) ≤ e' + 2 * D.is_real_vector := by
  omega

private theorem mapped_submodule_le_mapped_module {p : K × K} (hp : D.bounded_prime_predicate p) (e e' : ℕ) :
    (D.full_convolution_bound e e').map (row_vector_from_pair p e') ≤ (D.atom_collection e).map (row_vector_from_pair p e) := by
  rcases Nat.eq_zero_or_pos e' with rfl | h
  · exact (cong_app_zero p _).trans_le bot_le
  dsimp only [full_convolution_bound]
  rw [← matroid_structure_entropy_decomposition_determinant_4.Sub.map_smul_eq_map (D.valuation_nonzero_at_conductor hp).isUnit (row_vector_from_pair p e'),
    ← submodule_filtration_coefficient_maps.polynomial_eval_jackson_lemma p D.natDegree_bound_step_submodule_rank_defects (e := e') (e' := e' + 2 * D.is_real_vector) rfl, ← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp]
  refine (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ (matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_preimage_map_le _ _)).trans ?_
  rw [D.diag_map_eq_gen_map hp.1 (D.min_bound_with_conductor e h.ne')]
  exact D.map_divisor_monotone hp.1 (min_le_left _ _)

private theorem valuation_transition_identity (α β : K) (e : ℕ) : poly_coeff_matrix_matrix_step_filtration_foundations D.product_degree_multiplicative (e + 1) (e + 2 * D.is_real_vector + 1) * bidiagonal_matrix α β e =
    bidiagonal_matrix α β (e + 2 * D.is_real_vector) * poly_coeff_matrix_matrix_step_filtration_foundations D.product_degree_multiplicative e (e + 2 * D.is_real_vector) := by
  have := D.natDegree_bound_step_submodule_rank_defects
  have := cocycle_rotation_degree_bounds.one_point_poly_degree_le_one α β
  rw [linear_poly_trunc_eq, linear_poly_trunc_eq, cocycle_rotation_degree_bounds.trunc_mul_trunc_eq_trunc_product, cocycle_rotation_degree_bounds.trunc_mul_trunc_eq_trunc_product, mul_comm D.product_degree_multiplicative] <;> omega

variable [Infinite K]

set_option linter.unusedSectionVars false in
theorem submodule_monotone : Monotone D.full_convolution_bound := fun e e₂ h e' => by
  rcases Nat.eq_zero_or_pos e' with rfl | coroot_commutes_with_other_e
  · exact (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_eq_of_isEmpty _ _).le
  have h₁ := min_le_min_right (2 * D.is_real_vector + 1) h
  exact matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_mono _ ((submodule_filtration_coefficient_maps.restriction_transitive_inequality h₁ (D.min_bound_with_conductor e₂ coroot_commutes_with_other_e.ne')).trans
    (submodule_filtration_coefficient_maps.monotone_matrix_sub (D.submodule_le_module_at_larger_level h₁) _))

set_option linter.unusedSectionVars false in
theorem diag_zero_eq_bot (e' : ℕ) : D.full_convolution_bound 0 e' = ⊥ := by
  dsimp only [full_convolution_bound]
  rw [Nat.zero_min]
  simp only [shifted_supremum_submodule, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_eq_of_isEmpty (D.atom_collection 0) ⊥, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_bot_submodule_lattice_operations_3, iSup_bot, D.submodule_bottom_trivial]

set_option linter.unusedSectionVars false in
theorem unit_step_membership {𝒰 : Set (M.Sub Unit)} (h : ∀ v a, matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive 𝒰 Unit ((D.z v).step a)) (e e' : ℕ) :
    matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive 𝒰 (Fin e') (D.full_convolution_bound e e') ∧ matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive 𝒰 (Fin e') (D.atom_collection e') := by
  have hG : ∀ n, matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive 𝒰 (Fin n) (D.atom_collection n) := fun n =>
    submodule_filtration_coefficient_maps.filter_map_iInf fun v => .map _ (submodule_filtration_coefficient_maps.filter_map_iInf fun j => .comap _ (h v _))
  exact ⟨.comap _ (submodule_filtration_coefficient_maps.filter_map_iSup fun i => .map _ (hG _)), hG e'⟩


private theorem exists_nonvanishing_pair {α β : K} (h : (α, β) ≠ 0) : ∃ p, D.bounded_prime_predicate p ∧ α * p.1 + β * p.2 ≠ 0 := by
  have boolean_component_weight : ∀ v, (D.g v 0 0, D.g v 0 1) ≠ 0 := fun v h0 => D.det v (by simp_all [Matrix.det_fin_two])
  obtain ⟨s, hs, hs'⟩ := ((linear_product_factorization_valuations.eventually_nonzero_linear_form h).and
    (Filter.eventually_all.2 fun v => linear_product_factorization_valuations.eventually_nonzero_linear_form (boolean_component_weight v))).exists
  exact ⟨scaled_y0 s, ⟨one_point_coord_nonzero s, hs'⟩, hs⟩

private theorem exists_special_pair : ∃ p, D.bounded_prime_predicate p :=
  (D.exists_nonvanishing_pair (α := 1) (β := 0) (by simp)).imp fun _ h => h.1

theorem inf_map_diag_eq_diag {α β : K} (h : (α, β) ≠ 0) {e e' : ℕ} (he : e ≤ e') :
    D.shifted_supremum_submodule e (e' + 1) ⊓ (D.atom_collection e').map (bidiagonal_matrix α β e') = (D.shifted_supremum_submodule e e').map (bidiagonal_matrix α β e') := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le he
  obtain ⟨q, hq, hq'⟩ := D.exists_nonvanishing_pair h
  have hg : (!![α, β; -q.2, q.1]).det ≠ 0 := by simpa [Matrix.det_fin_two_of] using hq'
  have hs : cocycle_rotation_degree_bounds.IsCompatibleWith D.atom_collection (matrix_row_to_poly !![α, β; -q.2, q.1] 1) 1 := ⟨charpoly_coeff_vector_truncation.matrix_column_poly_degree_le_one _ _, by
    rintro n _ rfl
    rw [show matrix_row_to_poly !![α, β; -q.2, q.1] 1 = C (-q.2) * X + C q.1 from rfl, ← linear_poly_trunc_eq]
    exact D.distance_increment_step_pair (by simpa using hq) n⟩
  refine le_antisymm (submodule_filtration_coefficient_maps.restriction_meet_map_bound hg D.distance_function_is_metric hs e j)
    (le_inf ?_ (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ (D.submodule_le_module_at_larger_level he)))
  rw [linear_poly_trunc_eq]
  exact submodule_filtration_coefficient_maps.restriction_map_polynomial_bound he (by have := cocycle_rotation_degree_bounds.one_point_poly_degree_le_one α β; omega)

private theorem inf_diag_eq_diag {α β : K} (h : (α, β) ≠ 0) {e e' : ℕ} (he : e ≤ e') :
    (D.shifted_supremum_submodule e (e' + 1)).preimage_2 (bidiagonal_matrix α β e') ⊓ D.atom_collection e' = D.shifted_supremum_submodule e e' := by
  refine le_antisymm ?_ (le_inf (matroid_structure_entropy_decomposition_determinant_4.Sub.map_le_iff_le_comap_2.1 (le_inf_iff.1 (D.inf_map_diag_eq_diag h he).ge).1) (D.submodule_le_module_at_larger_level he))
  have h1 := matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_mono (bidiagonal_matrix α β e') (D.inf_map_diag_eq_diag h he).le
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_inf, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_map_eq, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_map_eq, linear_product_factorization_valuations.kernel_trivial h, sup_bot_eq, sup_bot_eq] at h1
  exact h1

private theorem orthogonal_diag {p : K × K} (hp : D.bounded_prime_predicate p) {e e' : ℕ} (he : e ≤ e') :
    (D.shifted_supremum_submodule e (e' + 1)).preimage_2 (bidiagonal_matrix p.2 (-p.1) e') = D.shifted_supremum_submodule e e' := by
  rw [← D.inf_diag_eq_diag (linear_product_factorization_valuations.swap_neg_nonzero hp.1) he, left_eq_inf, ← D.distance_increment_step_product hp e']
  exact matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_mono _ (D.submodule_le_module_at_larger_level (Nat.le_succ_of_le he))

theorem diag_add_j (e j : ℕ) : finite_strict_complete_distance.theta_log_map (D.shifted_supremum_submodule e (e + j)) = finite_strict_complete_distance.theta_log_map (D.atom_collection e) + j * D.t_pow_r_eq e := by
  obtain ⟨p, hp⟩ := D.exists_special_pair
  induction j with
  | zero => simp [diag_eq_gen]
  | succ j ih =>
    rw [← add_assoc, linear_product_factorization_valuations.decomposition_linear_product_factorization_valuations hp.1, D.orthogonal_diag hp (Nat.le_add_right e j), ih,
      D.diag_map_eq_gen_map hp.1 (by omega), D.eval_odd_identity_via_good_point hp]
    push_cast
    ring

private theorem diag_le {e e' : ℕ} (h : e ≤ e') :
    finite_strict_complete_distance.theta_log_map (D.shifted_supremum_submodule e e') = finite_strict_complete_distance.theta_log_map (D.atom_collection e) + (e' - e : ℕ) * D.t_pow_r_eq e := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [diag_add_j, Nat.add_sub_cancel_left]

private theorem diag_eq_full_when_large {e e' : ℕ} (he : 2 * D.is_real_vector < e) (h : e ≤ e') : D.shifted_supremum_submodule e e' = D.atom_collection e' := by
  refine finite_strict_complete_distance.rank_antisymm_matroid_filtration_valuation_3 (D.submodule_le_module_at_larger_level h) ?_
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [diag_add_j, D.invariant_large_e_equals_base_degree he]
  obtain ⟨n, rfl⟩ : ∃ n, e = n + 2 * D.is_real_vector := ⟨e - 2 * D.is_real_vector, by omega⟩
  rw [show n + 2 * D.is_real_vector + j = n + j + 2 * D.is_real_vector by omega, degree_of_module_equals_linear_plus_sum, degree_of_module_equals_linear_plus_sum]
  push_cast
  linarith

theorem diag_step_submodule_rank_defects (e : ℕ) : (D.full_convolution_bound e).truncation_cone_approximation := by
  intro α β e' h
  rcases Nat.eq_zero_or_pos e' with rfl | coroot_commutes_with_other_e
  · exact matroid_structure_entropy_decomposition_determinant_4.Sub.sub_eq_of_isEmpty _ _
  dsimp only [full_convolution_bound]
  rw [show e' + 1 + 2 * D.is_real_vector = e' + 2 * D.is_real_vector + 1 by omega, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_compose, valuation_transition_identity, ← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_compose,
    ← D.inf_diag_eq_diag h (D.min_bound_with_conductor e coroot_commutes_with_other_e.ne'), matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_inf, valuation_at_shifted_level_is_top, inf_top_eq]

theorem diag_eq_top_when_large {e : ℕ} (he : 2 * D.is_real_vector < e) (e' : ℕ) : D.full_convolution_bound e e' = ⊤ := by
  rcases Nat.eq_zero_or_pos e' with rfl | coroot_commutes_with_other_e
  · exact matroid_structure_entropy_decomposition_determinant_4.Sub.sub_eq_of_isEmpty _ _
  dsimp only [full_convolution_bound]
  rw [min_eq_right he, D.diag_eq_full_when_large (by omega) (by omega), valuation_at_shifted_level_is_top]

theorem diag_le_diag {e e' : ℕ} (h : e ≤ e') : D.shifted_supremum_submodule e e' ≤ D.full_convolution_bound e e' := by
  refine matroid_structure_entropy_decomposition_determinant_4.Sub.map_le_iff_le_comap_2.1 ?_
  rcases le_or_gt e (2 * D.is_real_vector + 1) with h2 | h2
  · rw [min_eq_left h2]
    exact submodule_filtration_coefficient_maps.restriction_map_polynomial_bound h (by have := D.natDegree_bound_step_submodule_rank_defects; omega)
  · rw [min_eq_right h2.le, D.diag_eq_full_when_large (e := 2 * D.is_real_vector + 1) (e' := e' + 2 * D.is_real_vector) (by omega) (by omega)]
    exact (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ le_top).trans (D.sub_map_shifted_le_divisor e')

theorem single_lower_le_upper_bound {e e' : ℕ} (h : e' ≤ e) : D.atom_collection e' ≤ D.full_convolution_bound e e' :=
  (D.diag_eq_gen e').ge.trans ((D.diag_le_diag le_rfl).trans (D.submodule_monotone h e'))

def make_bound_element (e : ℕ) : integral_element_structure M := ⟨D.full_convolution_bound e, D.diag_step_submodule_rank_defects e⟩

theorem eq_map_step_submodule_rank_defects (e : ℕ) {p : K × K} (hp : D.bounded_prime_predicate p) : (D.make_bound_element e).box_sum_over_finite_set p = (D.atom_collection e).map (row_vector_from_pair p e) :=
  le_antisymm (iSup_le fun e' => D.mapped_submodule_le_mapped_module hp e e')
    (le_iSup_of_le e (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ (D.single_lower_le_upper_bound le_rfl)))

theorem eq_step_submodule_rank_defects (e : ℕ) : (D.make_bound_element e).rank_in_subset = D.t_pow_r_eq e := by
  obtain ⟨p, hp⟩ := D.exists_special_pair
  rw [← integral_element_structure.norm_of_eq_step_size _ hp.1, D.eq_map_step_submodule_rank_defects e hp, D.eval_odd_identity_via_good_point hp]

theorem unnamed_step_submodule_rank_defects (e : ℕ) : (D.make_bound_element e).bdd_above_condition := by
  have hb : ∀ j, ((e + j : ℕ) : ℝ) * (D.make_bound_element e).rank_in_subset - finite_strict_complete_distance.theta_log_map ((D.make_bound_element e).b (e + j)) ≤
      e * D.t_pow_r_eq e - finite_strict_complete_distance.theta_log_map (D.atom_collection e) := fun j => by
    have := finite_strict_complete_distance.rank_monotone_in_naturals (D.diag_le_diag (Nat.le_add_right e j))
    rw [diag_add_j] at this
    rw [eq_step_submodule_rank_defects]
    show _ - finite_strict_complete_distance.theta_log_map (D.full_convolution_bound e (e + j)) ≤ _
    push_cast
    linarith
  refine ⟨e * D.t_pow_r_eq e - finite_strict_complete_distance.theta_log_map (D.atom_collection e), ?_⟩
  rintro _ ⟨e', rfl⟩
  rcases le_total e' e with h | h
  · exact (integral_element_structure.monotone_e_step_size_minus_norm_b _ h).trans (hb 0)
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
    exact hb j

theorem div_pow_map_eq_map (e : ℕ) {p : K × K} (hp : p ≠ 0) : (D.make_bound_element e).box_sum_over_finite_set p = (D.full_convolution_bound e e).map (row_vector_from_pair p e) := by
  obtain ⟨q, hq⟩ := D.exists_special_pair
  have hlg : ∀ p : K × K, p ≠ 0 → finite_strict_complete_distance.theta_log_map (M := M) ((D.full_convolution_bound e e).map (row_vector_from_pair p e)) =
      finite_strict_complete_distance.theta_log_map (D.full_convolution_bound e e) - finite_strict_complete_distance.theta_log_map (D.full_convolution_bound e (e - 1)) := fun p hp => by
    cases e with
    | zero => simp [cong_app_zero, finite_strict_complete_distance.rank_bot_zero]
    | succ e => exact integral_element_structure.rank_increment_formula (D.make_bound_element (e + 1)) hp e
  have hq' : (D.full_convolution_bound e e).map (row_vector_from_pair q e) = (D.atom_collection e).map (row_vector_from_pair q e) :=
    le_antisymm (D.mapped_submodule_le_mapped_module hq e e) (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ (D.single_lower_le_upper_bound le_rfl))
  refine (finite_strict_complete_distance.rank_antisymm_matroid_filtration_valuation_3 (le_iSup_of_le e le_rfl) ?_).symm
  show finite_strict_complete_distance.theta_log_map ((D.make_bound_element e).box_sum_over_finite_set p) ≤ finite_strict_complete_distance.theta_log_map ((D.full_convolution_bound e e).map (row_vector_from_pair p e))
  rw [integral_element_structure.norm_of_eq_step_size _ hp, eq_step_submodule_rank_defects, hlg p hp, ← hlg q hq.1, hq', D.eval_odd_identity_via_good_point hq]

private theorem divided_power_coe_shift {g : Matrix (Fin 2) (Fin 2) K} (hoff : D.bounded_prime_predicate (matrix_to_pair g)) {e e' : ℕ} (he : e ≤ e')
    (q : ℕ) : (D.shifted_supremum_submodule e (e' + q)).preimage_2 (poly_coeff_matrix_matrix_step_filtration_foundations (matrix_row_to_poly g 0 ^ q) e' (e' + q)) = D.shifted_supremum_submodule e e' := by
  induction q with
  | zero => simp [cocycle_rotation_degree_bounds.trunc_one_diag_eq_one, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_one_eq_self_matrix_split_and_selection]
  | succ q ih =>
    have h := D.orthogonal_diag hoff (he.trans (Nat.le_add_right e' q))
    simp only [matrix_to_pair, neg_neg] at h
    rw [← add_assoc, pow_succ', ← cocycle_rotation_degree_bounds.trunc_mul_trunc_eq_trunc_product (matrix_row_to_poly g 0) (e := e') (e' := e' + q)
      (by have := charpoly_coeff_vector_truncation.matrix_entry_polynomial_power_degree_bound g 0 q; omega), ← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_compose,
      show poly_coeff_matrix_matrix_step_filtration_foundations (matrix_row_to_poly g 0) (e' + q) (e' + q + 1) = bidiagonal_matrix (g 0 0) (g 0 1) (e' + q) by rw [linear_poly_trunc_eq]; rfl, h, ih]

theorem divided_power_map_matrix {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (hoff : D.bounded_prime_predicate (matrix_to_pair g)) (e q j : ℕ) (hj : q ≤ j) :
    (D.shifted_supremum_submodule e (e + j)).map (trunc_times_inverse g q _) = (D.make_bound_element e).cons_vector g q := by
  refine finite_strict_complete_distance.rank_antisymm_matroid_filtration_valuation_3 ?_ ?_
  · rw [cocycle_rotation_degree_bounds.map_composition_trunc hg]
    exact le_iSup_of_le (e + j) (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_mono _ (D.diag_le_diag (Nat.le_add_right e j))))
  obtain ⟨n, hn, lift_zeros_mod_nilpotent⟩ : ∃ n, e + j = n + q ∧ e ≤ n := ⟨e + j - q, by omega, by omega⟩
  rw [integral_element_structure.degree_of_group_action _ hg, eq_step_submodule_rank_defects, hn]
  have h1 := finite_strict_complete_distance.rank_map_decomposition (trunc_times_inverse g q (n + q)) (D.shifted_supremum_submodule e (n + q))
  rw [submodule_filtration_coefficient_maps.submodule_map_coefficient_identity hg, inf_comm, ← matroid_structure_entropy_decomposition_determinant_4.Sub.comap_map_of_le_pow, cocycle_rotation_degree_bounds.rank_map_of_ker_trivial (companion_matrix_kernel_trivial
    (pow_ne_zero _ (charpoly_coeff_vector_truncation.polynomial_power_nonzero hg)) n q (charpoly_coeff_vector_truncation.matrix_entry_polynomial_power_degree_bound g 0 q)),
    D.divided_power_coe_shift hoff lift_zeros_mod_nilpotent, D.diag_le (by omega : e ≤ n + q), D.diag_le lift_zeros_mod_nilpotent,
    show n + q - e = n - e + q by omega] at h1
  push_cast at h1
  linarith

theorem divided_power_le_basis {e : ℕ} {𝔟 : integral_element_structure M} (h : D.atom_collection e ≤ 𝔟.b e) : D.make_bound_element e ≤ 𝔟 := by
  have key : ∀ E i, E + i = e → D.atom_collection E ≤ 𝔟.b E := by
    rintro E i rfl
    rw [← (cocycle_rotation_degree_bounds.IsCompatibleWith.graded_poly_condition_X_pow 𝔟.sat i).comap_eq E (E + i) rfl]
    exact matroid_structure_entropy_decomposition_determinant_4.Sub.map_le_iff_le_comap_2.1 ((cocycle_rotation_degree_bounds.monomial_map_bound D.distance_function_is_metric E i i le_rfl).trans h)
  refine integral_element_structure.le_iff_forall_b_le.2 fun e' => ?_
  rcases Nat.eq_zero_or_pos e' with rfl | coroot_commutes_with_other_e
  · exact (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_eq_of_isEmpty _ _).le
  rw [← (cocycle_rotation_degree_bounds.product_bound_property_cocycle_rotation_degree_bounds 𝔟 (fun v => 2 * D.R v) D.det).comap_eq e' (e' + 2 * D.is_real_vector) (by rw [total_radius_double_sum])]
  exact matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_mono _ ((submodule_filtration_coefficient_maps.monotone_matrix_sub (key _ (e - min e (2 * D.is_real_vector + 1)) (by omega)) _).trans
    (submodule_filtration_coefficient_maps.restriction_of_element_le_element 𝔟.sat.mul (D.min_bound_with_conductor e coroot_commutes_with_other_e.ne')))

theorem divided_power_range_finite : (Set.range fun a => D.make_bound_element (D.property_R_monotone_with_params a)).Finite :=
  ((Set.finite_Iic (2 * D.is_real_vector + 1)).image D.make_bound_element).subset (by
    rintro _ ⟨a, rfl⟩
    refine ⟨min (D.property_R_monotone_with_params a) _, Set.mem_Iic.2 (min_le_right _ _), ?_⟩
    ext1
    funext e'
    simp only [make_bound_element, full_convolution_bound, min_assoc, min_self])
theorem divided_power_antitone : Antitone fun a => D.make_bound_element (D.property_R_monotone_with_params a) :=
  fun _ _ h => integral_element_structure.le_iff_forall_b_le.2 (D.submodule_monotone (D.conductor_function_antitone h))
theorem divided_power_locally_constant (a : ℝ) : ∃ ε > 0, ∀ s ∈ Set.Ioc (a - ε) a, D.make_bound_element (D.property_R_monotone_with_params s) = D.make_bound_element (D.property_R_monotone_with_params a) :=
  (D.conductor_function_locally_constant a).imp fun _ ⟨hε, h⟩ => ⟨hε, fun s hs => by rw [h s hs]⟩
theorem divided_power_reaches_top : ∃ a, D.make_bound_element (D.property_R_monotone_with_params a) = integral_element_structure.const ⊤ :=
  ⟨-D.is_real_vector, integral_element_structure.ext (funext fun e' => (D.diag_eq_top_when_large D.conductor_bound_at_neg_conductor e').trans (integral_element_structure.const_top_eval e').symm)⟩
theorem divided_power_reaches_bot : ∃ a, D.make_bound_element (D.property_R_monotone_with_params a) = integral_element_structure.const ⊥ :=
  ⟨D.is_real_vector + 1, integral_element_structure.ext (funext fun e' => by rw [D.conductor_function_at_conductor_plus_one_is_zero]; exact (D.diag_zero_eq_bot e').trans (integral_element_structure.const_bot_eval_is_bot e').symm)⟩
def prime_power_vanishing : step_function_structure_matrix_step_filtration_foundations M :=
  ⟨fun a => D.make_bound_element (D.property_R_monotone_with_params a), D.divided_power_range_finite, fun _ => D.unnamed_step_submodule_rank_defects _, D.divided_power_antitone, D.divided_power_locally_constant, D.divided_power_reaches_top, D.divided_power_reaches_bot⟩
abbrev h (D : matrix_step_function_data_structure M k) (h_top_val_eq_one : M.lift_sum_formula = 1) : step_function_structure_matrix_step_filtration_foundations M := D.prime_power_vanishing
end matrix_step_function_data_structure
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
