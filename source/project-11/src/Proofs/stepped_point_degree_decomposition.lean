module

public import Proofs.bilinear_sum_valuation
public import Proofs.cross_ratio_lattice_bounds
import Proofs.filtration_step_pairings
import Proofs.filtration_step_bounds
import Proofs.twist_valuation_split
import Proofs.step_function_infimum

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace matrix_step_filtration_foundations
variable {K : Type} [Field K] [Infinite K] {M : finite_strict_complete_distance.{0} K} {k : ℕ}

set_option linter.unusedSectionVars false in
theorem degree_inequality_under_embedding {N : finite_strict_complete_distance.{0} K} (d : finite_strict_complete_distance.submodule_morphism M N) (D : matrix_step_function_data_structure M k) (D' : matrix_step_function_data_structure N k) (hg : D'.g = D.g)
    (hR : D'.R = D.R) (hz : ∀ v, D'.z v = d.to_module_map (D.z v)) (e : ℕ) : d.full_step_window_sub _ (D.step_infimum_submodule e) ≤ D'.step_infimum_submodule e := by
  refine le_iInf (α := N.Sub _) fun v => ((d.full_step_window_sub _).mono (iInf_le (α := M.Sub _) _ v)).trans ?_
  have unit : IsUnit (matrix_to_companion_matrix (D.g v) e).det := (charpoly_det_nonzero (D.det v) e).isUnit
  rw [d.projection_commutes_with_matrix_map (Matrix.mul_nonsing_inv _ unit) (Matrix.nonsing_inv_mul _ unit), hg, hR, hz]
  exact matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_mono _ (le_iInf (α := N.Sub _) fun j =>
    ((d.full_step_window_sub _).mono (iInf_le (α := M.Sub _) _ j)).trans (d.le_comap _ _))
namespace matrix_step_function_data_structure
variable (D : matrix_step_function_data_structure M k)
theorem step_commutes_with_scaling_step_submodule_rank_defects (p : K × K) (a : ℝ) : (D.mk_step_function_data.support_pair p).step a = (D.make_bound_element (D.top_index a)).support_pair p := rfl
private theorem step_at_integer_shift (p : K × K) (j : ℕ) : (D.mk_step_function_data.support_pair p).step (D.total_rank_sum - j) = (D.make_bound_element (j + 1)).support_pair p := by
  rw [step_commutes_with_scaling_step_submodule_rank_defects, filtration_step_bounds_pairings.step_complement_identity]
theorem step_identity_on_valid_points {p : K × K} (hp : D.twisted_all_steps_in_complement p) : D.mk_step_function_data.support_pair p = D.support_pair p :=
  step_function_structure_entropy_decomposition_determinant.ext (funext fun a => by rw [step_commutes_with_scaling_step_submodule_rank_defects, D.bound_element_eval_at_valid_point _ hp, D.step_map_divisor_eval hp])
set_option linter.unusedVariables false in
theorem stepped_point_is_nonzero {p : K × K} (hp : p ≠ 0) : is_step_function_matrix_step_filtration_foundations (D.mk_step_function_data.support_pair p) D.total_rank_sum := by
  refine ⟨fun a => ?_, ?_, ?_⟩
  · simp only [step_commutes_with_scaling_step_submodule_rank_defects, top_index, Int.ceil_intCast]
  · have := D.step_at_integer_shift p (2 * D.total_rank_sum)
    rwa [filtration_step_bounds_pairings.filtration_large_index_is_top D (Nat.lt_succ_self _), integral_element_structure.const_eval_eq,
      show (D.total_rank_sum - (2 * D.total_rank_sum : ℕ) : ℝ) = -D.total_rank_sum by push_cast; ring] at this
  · have : D.top_index (D.total_rank_sum + 1) = 0 := by
      rw [top_index, Int.ceil_add_one, Int.ceil_natCast]
      omega
    rw [step_commutes_with_scaling_step_submodule_rank_defects, this, filtration_step_bounds_pairings.filtration_zero_is_bot, integral_element_structure.const_eval_eq]
theorem degree_as_sum_of_steps_step_submodule_rank_defects {p : K × K} (hp : p ≠ 0) (e : ℕ) :
    finite_strict_complete_distance.log_cubed_bound (D.step_infimum_submodule e) = ∑ j ∈ Finset.range e, finite_strict_complete_distance.log_cubed_bound ((D.mk_step_function_data.support_pair p).step (D.total_rank_sum - j)) := by
  have lipschitz_from_holder : ∀ j, D.density_x (j + 1) = finite_strict_complete_distance.log_cubed_bound (D.step_infimum_submodule (j + 1)) - finite_strict_complete_distance.log_cubed_bound (D.step_infimum_submodule j) := fun _ => rfl
  simp only [step_at_integer_shift, integral_element_structure.pointwise_equals_global_limit _ hp, bound_element_second_component, lipschitz_from_holder]
  rw [Finset.sum_range_sub fun e => finite_strict_complete_distance.log_cubed_bound (D.step_infimum_submodule e), linear_product_factorization_valuations.valuation_empty_zero, sub_zero]
theorem euclidean_sequence_length_sum {p : K × K} (hp : p ≠ 0) : (D.mk_step_function_data.support_pair p).step_mean = ∑ v, (D.z v).step_mean := by
  have hermite := D.norm_divisor_shifted_formula_public 0
  rw [zero_add, D.degree_as_sum_of_steps_step_submodule_rank_defects hp, ← (D.stepped_point_is_nonzero hp).F_image_has_zero_mean, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Nat.cast_sum, Nat.cast_zero, zero_mul, zero_add] at hermite
  exact add_right_cancel hermite
theorem quadratic_sum_formula {p : K × K} (hp : p ≠ 0) : ∑ e ∈ Finset.range (2 * D.total_rank_sum), finite_strict_complete_distance.log_cubed_bound (D.step_infimum_submodule (e + 1)) =
    (norm_from_origin (D.mk_step_function_data.support_pair p) ^ 2 + (2 * D.total_rank_sum + 1) * ∑ v, (D.z v).step_mean + D.total_rank_sum * (D.total_rank_sum + 1) * M.top_val) / 2 := by
  have first := (D.stepped_point_is_nonzero hp).F_image_has_zero_mean
  have split : 2 * ∑ j ∈ Finset.range (2 * D.total_rank_sum), ((2 * D.total_rank_sum : ℕ) - j : ℝ) * finite_strict_complete_distance.log_cubed_bound ((D.mk_step_function_data.support_pair p).step (D.total_rank_sum - j)) =
      ∑ j ∈ Finset.range (2 * D.total_rank_sum), (2 * (D.total_rank_sum - j : ℝ) - 1) * finite_strict_complete_distance.log_cubed_bound ((D.mk_step_function_data.support_pair p).step (D.total_rank_sum - j)) +
        (2 * D.total_rank_sum + 1) * ∑ j ∈ Finset.range (2 * D.total_rank_sum), finite_strict_complete_distance.log_cubed_bound ((D.mk_step_function_data.support_pair p).step (D.total_rank_sum - j)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by push_cast; ring
  simp only [D.degree_as_sum_of_steps_step_submodule_rank_defects hp, filtration_step_bounds_pairings.double_sum_reindex_filtration_step_bounds_pairings_2]
  rw [(D.stepped_point_is_nonzero hp).rep_norm_squared, ← D.euclidean_sequence_length_sum hp]
  linear_combination split / 2 - (2 * D.total_rank_sum + 1) / 2 * first
set_option linter.unusedSectionVars false in
theorem tendsto_infimum_convergence {𝔟 : integral_element_structure M} (h : 𝔟.bdd_above_condition) : Tendsto
    (fun e : ℕ => finite_strict_complete_distance.log_cubed_bound (M := M) (𝔟.b e ⊓ D.step_infimum_submodule e) - (e - D.total_rank_sum) * 𝔟.rank_in_subset) atTop (𝓝 (D.basis_defect_sum 𝔟)) := by
  have construct_jacket_instance := 𝔟.rank_limit_convergence D.g D.det D.reduced_matrix_construction (fun v => 2 * D.R v) fun v => reverse_window_sequence (D.z v) (D.R v)
  have lim := (construct_jacket_instance.sub h.density_is_limit).sub_const (D.total_rank_sum * 𝔟.rank_in_subset)
  rw [← tendsto_add_atTop_iff_nat (∑ v, 2 * D.R v)]
  convert lim using 2 with e
  · rw [as_valuation_composition, ← Finset.mul_sum, total_rank_sum]
    push_cast
    ring
  · simp only [basis_defect_sum, integral_element_structure.local_energy_density, total_rank_sum, Finset.sum_sub_distrib, ← Finset.sum_mul, Nat.cast_sum]
    ring
theorem limit_upper_bound_by_pairing {𝔟 : integral_element_structure M} (h : 𝔟.bdd_above_condition) {p : K × K} (hp : p ≠ 0) :
    D.basis_defect_sum 𝔟 ≤ inner_product_form (step_function_structure_entropy_decomposition_determinant.ite_one_zero (𝔟.support_pair p)) (D.mk_step_function_data.support_pair p) := by
  refine le_of_tendsto (D.tendsto_infimum_convergence h) ((eventually_ge_atTop (2 * D.total_rank_sum)).mono fun e he => ?_)
  have approximating_set := filtration_step_bounds_pairings.step_sum_decomposition_filtration_step_bounds_pairings_2 (D.stepped_point_is_nonzero hp) (𝔟.support_pair p) he
  simp only [step_at_integer_shift, 𝔟.pointwise_equals_global_limit hp] at approximating_set
  linarith [filtration_step_bounds_pairings.filtration_sum_bound D 𝔟 hp e]
private theorem pairing_equals_degree_minus_linear (e : ℕ) {p : K × K} (hp : p ≠ 0) :
    inner_product_form (step_function_structure_entropy_decomposition_determinant.ite_one_zero ((D.make_bound_element e).support_pair p)) (D.mk_step_function_data.support_pair p) = finite_strict_complete_distance.log_cubed_bound (D.step_infimum_submodule e) - (e - D.total_rank_sum) * D.density_x e := by
  have approximating_set := filtration_step_bounds_pairings.step_sum_decomposition_filtration_step_bounds_pairings_2 (D.stepped_point_is_nonzero hp) ((D.make_bound_element e).support_pair p) (Nat.le_add_left (2 * D.total_rank_sum) e)
  have low : ∑ j ∈ Finset.range e, finite_strict_complete_distance.log_cubed_bound (M := M) ((D.make_bound_element e).support_pair p ⊓ (D.mk_step_function_data.support_pair p).step (D.total_rank_sum - j)) =
      finite_strict_complete_distance.log_cubed_bound (D.step_infimum_submodule e) := by
    rw [D.degree_as_sum_of_steps_step_submodule_rank_defects hp]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [inf_eq_right.2 ((D.step_at_integer_shift p j).trans_le (integral_element_structure.valuation_monotone_in_basis (filtration_step_bounds_pairings.filtration_monotone_filtration_step_bounds_pairings D (Finset.mem_range.1 hj)) p))]
  have high : ∀ j : ℕ, (D.make_bound_element e).support_pair p ⊓ (D.mk_step_function_data.support_pair p).step (D.total_rank_sum - (e + j : ℕ)) = (D.make_bound_element e).support_pair p := fun j =>
    inf_eq_left.2 ((integral_element_structure.valuation_monotone_in_basis (filtration_step_bounds_pairings.filtration_monotone_filtration_step_bounds_pairings D (by omega)) p).trans_eq (D.step_at_integer_shift p _).symm)
  simp only [Finset.sum_range_add, low, high, integral_element_structure.pointwise_equals_global_limit _ hp, bound_element_second_component, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at approximating_set
  push_cast at approximating_set
  linarith
theorem eval_degree_bound_step_submodule_rank_defects (e : ℕ) {p : K × K} (hp : p ≠ 0) :
    D.basis_defect_sum (D.make_bound_element e) = inner_product_form (step_function_structure_entropy_decomposition_determinant.ite_one_zero ((D.make_bound_element e).support_pair p)) (D.mk_step_function_data.support_pair p) := by
  refine (D.limit_upper_bound_by_pairing (D.bound_element_property e) hp).antisymm
    (ge_of_tendsto (D.tendsto_infimum_convergence (D.bound_element_property e)) ((eventually_ge_atTop e).mono fun e' he => ?_))
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le he
  have le : finite_strict_complete_distance.log_cubed_bound (D.depth_height_bound e (e + j)) ≤ finite_strict_complete_distance.log_cubed_bound (M := M) ((D.make_bound_element e).b (e + j) ⊓ D.step_infimum_submodule (e + j)) :=
    finite_strict_complete_distance.val_strictMono_x.monotone (le_inf (D.lower_bound_le_upper_bound_step_submodule_rank_defects he) (D.diag_le_gen he))
  rw [degree_of_diag_offset] at le
  rw [D.pairing_equals_degree_minus_linear e hp, bound_element_second_component]
  push_cast
  linarith
theorem submodular_inequality_two_elements {𝔟 approx_extension : integral_element_structure M} (h : 𝔟.bdd_above_condition) (h' : approx_extension.bdd_above_condition) :
    D.basis_defect_sum 𝔟 + D.basis_defect_sum approx_extension ≤ D.basis_defect_sum (𝔟.merge_two_families approx_extension) + D.basis_defect_sum (𝔟.combine_x approx_extension) := by
  refine le_of_tendsto_of_tendsto' ((D.tendsto_infimum_convergence h).add (D.tendsto_infimum_convergence h'))
    ((D.tendsto_infimum_convergence (h.merge_two_families h')).add (D.tendsto_infimum_convergence (h.combine_x h'))) fun e => ?_
  have val_add_lattice := finite_strict_complete_distance.modular_law (M := M) (𝔟.b e ⊓ D.step_infimum_submodule e) (approx_extension.b e ⊓ D.step_infimum_submodule e)
  have join : finite_strict_complete_distance.log_cubed_bound (M := M) (𝔟.b e ⊓ D.step_infimum_submodule e ⊔ approx_extension.b e ⊓ D.step_infimum_submodule e) ≤
      finite_strict_complete_distance.log_cubed_bound (M := M) ((𝔟.merge_two_families approx_extension).b e ⊓ D.step_infimum_submodule e) := finite_strict_complete_distance.val_strictMono_x.monotone
    (sup_le (inf_le_inf_right _ (integral_element_structure.first_le_join e)) (inf_le_inf_right _ (integral_element_structure.second_le_join e)))
  have meet : 𝔟.b e ⊓ D.step_infimum_submodule e ⊓ (approx_extension.b e ⊓ D.step_infimum_submodule e) = (𝔟.combine_x approx_extension).b e ⊓ D.step_infimum_submodule e := (inf_inf_distrib_right ..).symm
  rw [meet] at val_add_lattice
  linear_combination join - val_add_lattice + (e - D.total_rank_sum) * integral_element_structure.join_measure_additivity h h'
theorem norm_monotone_under_map {N : finite_strict_complete_distance.{0} K} (d : finite_strict_complete_distance.submodule_morphism M N) (D' : matrix_step_function_data_structure N k) (hg : D'.g = D.g) (hR : D'.R = D.R)
    (hz : ∀ v, D'.z v = d.to_module_map (D.z v)) {𝔟 : integral_element_structure M} (h : 𝔟.bdd_above_condition) : D.basis_defect_sum 𝔟 ≤ D'.basis_defect_sum (𝔟.map_gen_x d) := by
  obtain ⟨fin, rk, -⟩ := 𝔟.dilation_properties d h
  refine le_of_tendsto_of_tendsto' (D.tendsto_infimum_convergence h) (D'.tendsto_infimum_convergence fin) fun e => ?_
  rw [rk, total_rank_sum, total_rank_sum, hR, ← d.length_preserved_by_graded]
  refine sub_le_sub_right (finite_strict_complete_distance.val_strictMono_x.monotone (((d.full_step_window_sub _).mono.map_inf_le _ _).trans ?_)) _
  exact inf_le_inf (linear_product_factorization_valuations.le_sup_linearProduct (fun e => d.full_step_window_sub (Fin e) (𝔟.b e)) e) (degree_inequality_under_embedding d D D' hg hR hz e)
omit [Infinite K] in
private theorem integral_representation_of_defect (c : step_function_structure_matrix_step_filtration_foundations M) :
    Integrable (fun a => D.basis_defect_sum (c.step a) - if a < 0 then ∑ v, (D.z v).step_mean else 0) ∧
      D.polynomial_dominates c = ∫ a, (D.basis_defect_sum (c.step a) - if a < 0 then ∑ v, (D.z v).step_mean else 0) := by
  have con := fun v => filtration_step_bounds_pairings.integrability_step_minus_step_function c (·.local_energy_density (D.g v) (D.z v) (D.R v))
    (by rw [filtration_step_bounds_pairings.const_action_eq_pairing (D.det v) (D.int v), step_function_structure_entropy_decomposition_determinant.step_fun_bot_equals_zero, inner_zero_right_normed_cone_structure_2])
    ((filtration_step_bounds_pairings.const_action_eq_pairing (D.det v) (D.int v) ⊤).trans (step_function_structure_entropy_decomposition_determinant.inner_top_eq _))
  have dg := filtration_step_bounds_pairings.integrability_step_minus_step_function c integral_element_structure.sup_value (integral_element_structure.const_bounded_density_zero _).2 (integral_element_structure.const_bounded_density_zero _).2
  simp only [ite_self, sub_zero] at dg
  have split : (fun a => D.basis_defect_sum (c.step a) - if a < 0 then ∑ v, (D.z v).step_mean else 0) = fun a =>
      ∑ v, ((c.step a).local_energy_density (D.g v) (D.z v) (D.R v) - if a < 0 then (D.z v).step_mean else 0) - (c.step a).sup_value := by
    funext a
    rw [basis_defect_sum, Finset.sum_sub_distrib]
    split_ifs
    · ring
    · simp
  have sum := integrable_finsetSum Finset.univ fun v _ => con v
  rw [split, integral_sub sum dg, integral_finsetSum _ fun v _ => con v]
  exact ⟨sum.sub dg, rfl⟩
private theorem defect_bounded_by_bilinear (c : step_function_structure_matrix_step_filtration_foundations M) {p : K × K} (hp : p ≠ 0) : D.polynomial_dominates c ≤ inner_product_form (c.support_pair p) (D.mk_step_function_data.support_pair p) := by
  obtain ⟨int, eq⟩ := D.integral_representation_of_defect c
  obtain ⟨pair_snd_has_int_bound, eq'⟩ := filtration_step_bounds_pairings.bilinear_form_integral_formula (c.support_pair p) (D.mk_step_function_data.support_pair p)
  rw [D.euclidean_sequence_length_sum hp] at pair_snd_has_int_bound eq'
  rw [eq, eq']
  exact integral_mono int pair_snd_has_int_bound fun a => sub_le_sub_right (D.limit_upper_bound_by_pairing (c.deg a) hp) _
theorem defect_le_self_pairing (c : step_function_structure_matrix_step_filtration_foundations M) : D.polynomial_dominates c ≤ c.cofinite_limit_distance D.mk_step_function_data :=
  ge_of_tendsto' (c.tendsto_cross_ratio_cofinite D.mk_step_function_data) fun s => D.defect_bounded_by_bilinear c (pair_s_one_ne_zero s)
theorem defect_equals_self_pairing : D.polynomial_dominates D.mk_step_function_data = D.mk_step_function_data.cofinite_limit_distance D.mk_step_function_data := by
  have hp := pair_s_one_ne_zero (K := K) OnePoint.infty
  rw [D.mk_step_function_data.self_cross_ratio_is_square hp, ← inner_self_eq_norm_sq_normed_cone_structure_2, (filtration_step_bounds_pairings.bilinear_form_integral_formula _ _).2, D.euclidean_sequence_length_sum hp, (D.integral_representation_of_defect _).2]
  exact integral_congr_ae (.of_forall fun a => congrArg (· - _) (D.eval_degree_bound_step_submodule_rank_defects _ hp))
end matrix_step_function_data_structure
theorem pairing_le_sum_of_distances_matrix_step_filtration_foundations_2 (D D' : matrix_step_function_data_structure M k) (hg : D.g = D'.g) : D.mk_step_function_data.sqrt_combined_distance D'.mk_step_function_data ≤ ∑ v, dist (D.z v) (D'.z v) := by
  have deg : ∀ (E : matrix_step_function_data_structure M k) (c : step_function_structure_matrix_step_filtration_foundations M), E.polynomial_dominates c = ∑ v, c.lipschitz_extension (E.g v) (E.z v) - c.sup_value := fun E c => by
    simp only [matrix_step_function_data_structure.polynomial_dominates, fun v => step_function_structure_matrix_step_filtration_foundations.ergodic_avg_eq_finite_c (E.det v) c (E.int v)]
  have h₁ := D.defect_le_self_pairing D'.mk_step_function_data
  have h₂ := D'.defect_le_self_pairing D.mk_step_function_data
  have h₃ := D.defect_equals_self_pairing
  have h₄ := D'.defect_equals_self_pairing
  have product_upper_set := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) =>
    step_function_structure_matrix_step_filtration_foundations.difference_of_lipschitz (D.det v) D.mk_step_function_data D'.mk_step_function_data (D.z v) (D'.z v)
  simp only [Finset.sum_sub_distrib, ← Finset.sum_mul] at product_upper_set
  rw [filtration_step_bounds_pairings.pairing_symmetry_filtration_step_bounds_pairings] at h₁
  simp only [deg, ← hg] at h₁ h₂ h₃ h₄
  exact filtration_step_bounds_pairings.sqrt_upper_bound_filtration_step_bounds_pairings (Finset.sum_nonneg fun _ _ => dist_nonneg) (le_trans (by linarith) product_upper_set)
theorem eval_distance_le_sum_of_distances (D D' : matrix_step_function_data_structure M k) (hg : D.g = D'.g) (p : K × K) (hp : p ≠ 0) :
    dist (D.mk_step_function_data.support_pair p) (D'.mk_step_function_data.support_pair p) ≤ ∑ v, dist (D.z v) (D'.z v) := by
  refine (Real.le_sqrt_of_sq_le ?_).trans (pairing_le_sum_of_distances_matrix_step_filtration_foundations_2 D D' hg)
  rw [dist_sq_formula_geodesic_square_embedding, D.mk_step_function_data.self_cross_ratio_is_square hp, D'.mk_step_function_data.self_cross_ratio_is_square hp]
  linarith [D.mk_step_function_data.cross_ratio_lower_bound D'.mk_step_function_data hp]
theorem rank_by_counting_less (D : matrix_step_function_data_structure M k) (p : K × K) (hp : p ≠ 0) (y : M.F) :
    ∑ v, inner_product_form (D.z v) y ≤ inner_product_form (D.mk_step_function_data.support_pair p) y := by
  have step : ∀ S, ∑ v, inner_product_form (step_function_structure_entropy_decomposition_determinant.ite_one_zero S) (D.z v) ≤ inner_product_form (step_function_structure_entropy_decomposition_determinant.ite_one_zero S) (D.mk_step_function_data.support_pair p) := fun S => by
    simpa only [matrix_step_function_data_structure.basis_defect_sum, fun v => filtration_step_bounds_pairings.const_action_eq_pairing (D.det v) (D.int v), (integral_element_structure.const_bounded_density_zero S).2, sub_zero,
      integral_element_structure.const_eval_eq] using D.limit_upper_bound_by_pairing (integral_element_structure.const_bounded_density_zero S).1 hp
  simp only [dist_symm_normed_cone_structure _ y, step_function_structure_entropy_decomposition_determinant.bilinear_form_integral_formula y]
  rw [← integral_finsetSum _ fun v _ => y.step_difference_integrable_orthogonal_pair_lattice_steps_2 _]
  refine integral_mono (integrable_finsetSum _ fun v _ => y.step_difference_integrable_orthogonal_pair_lattice_steps_2 _) (y.step_difference_integrable_orthogonal_pair_lattice_steps_2 _) fun a => ?_
  simp only [Finset.sum_sub_distrib, D.euclidean_sequence_length_sum hp, Finset.sum_ite_irrel, Finset.sum_const_zero]
  exact sub_le_sub_right (step _) _
theorem eval_decomposition_dim2 (D : matrix_step_function_data_structure M 2) (p : K × K) (hp : p ≠ 0) : D.mk_step_function_data.support_pair p = D.z 0 ⊞₂ D.z 1 := by
  refine (step_function_structure_entropy_decomposition_determinant.binary_op_characterization (fun a b => ?_) (by rw [D.euclidean_sequence_length_sum hp, Fin.sum_univ_two])).symm
  have := filtration_step_bounds_pairings.inf_step_le_sum_step D ![a, b] p
  rw [Fin.sum_univ_two] at this
  exact (le_iInf (α := M.Sub Unit) (Fin.forall_fin_two.2 ⟨inf_le_left, inf_le_right⟩)).trans this
theorem eval_equals_component_dim1 (D : matrix_step_function_data_structure M 1) (p : K × K) (hp : p ≠ 0) : D.mk_step_function_data.support_pair p = D.z 0 := by
  refine (step_function_structure_entropy_decomposition_determinant.step_determines_element_orthogonal_pair_lattice_steps_2 (fun a => ?_) (by rw [D.euclidean_sequence_length_sum hp, Fin.sum_univ_one])).symm
  have := filtration_step_bounds_pairings.inf_step_le_sum_step D ![a] p
  rw [Fin.sum_univ_one] at this
  exact (le_iInf (α := M.Sub Unit) (Fin.forall_fin_one.2 le_rfl)).trans this
theorem eval_is_zero_dim0 (D : matrix_step_function_data_structure M 0) (p : K × K) (hp : p ≠ 0) : D.mk_step_function_data.support_pair p = 0 := by
  have int : is_step_function_matrix_step_filtration_foundations (D.mk_step_function_data.support_pair p) 0 := D.stepped_point_is_nonzero hp
  refine (step_function_structure_entropy_decomposition_determinant.step_determines_element_orthogonal_pair_lattice_steps_2 (fun a => ?_) (by simp [D.euclidean_sequence_length_sum hp, step_function_structure_entropy_decomposition_determinant.mass_zero])).symm
  rw [step_function_structure_entropy_decomposition_determinant.zero_step_eq_ite]
  split_ifs with ha
  · exact int.2.1.ge.trans ((D.mk_step_function_data.support_pair p).anti (by simpa using ha))
  · exact bot_le

end matrix_step_filtration_foundations
end entropy_decomposition_determinant
