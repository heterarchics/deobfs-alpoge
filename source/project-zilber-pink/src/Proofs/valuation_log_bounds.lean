module
public import Proofs.energy_function_bounds
public import Proofs.log_scaled_upper_bounds
public import Proofs.product_swap_equivalence
public import Proofs.submodule_rank_invariance
public import Proofs.matrix_map_height_identities
public import Proofs.distinguished_poly_submodule
public import Proofs.submodule_lattice_operations_2
public import Proofs.binary_form_coefficients
public import Proofs.submodule_convolution_bound
public import Proofs.entropy_step_convolution

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace additive_combinatorics_sieve.Field.field_error_bound_existence.energy_function_bounds_and_decay.reduction_valuation_and_height_bounds.discriminant_product_coefficient_bounds
open entropy_decomposition_determinant

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : masking_structure L)

namespace valuation_logarithmic_inequality_bounds

theorem elementwise_coloring_property {k : ℕ} (E : h.matrix_family_structure k) (e : ℕ) : h.W.sub_module_closure_inductive (E.atom_collection e) := by
  unfold matrix_step_filtration_foundations.matrix_step_function_data_structure.atom_collection
  exact matrix_step_filtration_foundations.submodule_filtration_coefficient_maps.filter_map_iInf fun v =>
    matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.map _ (matrix_step_filtration_foundations.tensor_product_vandermonde_submodule.fintype_submodule_property fun _ => (E.fin v).2 _)

theorem integer_matrix_bound_transfer {ι κ : Type} (t : Matrix κ ι ℤ) {N : ℝ} (hN : 0 ≤ N) (ht : matrix_bounded_by_entropy_decomposition_determinant (matrix_map_int_to_ring ℚ t) N) :
    matrix_bounded_by_entropy_decomposition_determinant (at_4 h.b (toF (tomain_hypotheses_bundle_automorphic_transfer_framework_2 t : Matrix κ ι (𝓞 L)) : Matrix κ ι L)) N := by
  intro p q
  have e1 : (toF (tomain_hypotheses_bundle_automorphic_transfer_framework_2 t : Matrix κ ι (𝓞 L)) : Matrix κ ι L) p.1 q.1 = ((t p.1 q.1 : ℤ) : L) := by
    simp [toF, tomain_hypotheses_bundle_automorphic_transfer_framework_2]
  simp only [at_4, e1]
  rw [← zsmul_eq_mul, map_zsmul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply]
  split_ifs
  · simpa using ht p.1 q.1
  · simpa using hN

theorem valuation_upper_bound_valuation_logarithmic_inequality_bounds {k : ℕ} (E : h.matrix_family_structure k) (e e' : ℕ) :
    h.A.delta_i (at_4 h.ω (tomain_hypotheses_bundle_automorphic_transfer_framework_2 (sieve_approximation_bounds.integral_scaling_preserves_relation e e') : Matrix _ _ (𝓞 L)))
        (h.e _ (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x fun _ : Fin (e' - e + 1) => E.atom_collection e)) / Fintype.card h.D ≤
      ((e' - e + 1 : ℕ) : ℝ) * -h.normalized_degree (E.atom_collection e) +
        (2 * entropy_bound_m (e * (e' - e + 1) + e') +
          2 * (((e * (e' - e + 1) : ℕ) : ℝ) + (e' : ℝ)) * Real.log (Fintype.card h.D)) := by
  have hG := elementwise_coloring_property h E e
  have hS : h.W.sub_module_closure_inductive (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x fun _ : Fin (e' - e + 1) => E.atom_collection e) := sub_preserves h _ fun _ => hG
  have hN := integer_matrix_bound_transfer h (sieve_approximation_bounds.integral_scaling_preserves_relation e e') zero_le_one (sieve_approximation_bounds.denominator_bound_shift e e')
  have boolean_component_weight := h.toExt.height_intersection_inequality _ hS (tomain_hypotheses_bundle_automorphic_transfer_framework_2 (sieve_approximation_bounds.integral_scaling_preserves_relation e e') : Matrix _ _ (𝓞 L)) one_pos hN
  have hk := h.toExt.nonpositive_under_condition _ (matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.inf hS (matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.comap
    (toF (tomain_hypotheses_bundle_automorphic_transfer_framework_2 (sieve_approximation_bounds.integral_scaling_preserves_relation e e') : Matrix _ _ (𝓞 L)) : Matrix _ _ L) (matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.bot _)))
  have hi := h.toExt.nonpositive_under_condition _ (matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.map
    (toF (tomain_hypotheses_bundle_automorphic_transfer_framework_2 (sieve_approximation_bounds.integral_scaling_preserves_relation e e') : Matrix _ _ (𝓞 L)) : Matrix _ _ L) hS)
  have hpi := additive_on_sub h (fun _ : Fin (e' - e + 1) => E.atom_collection e) fun _ => hG
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hpi
  simp only [Real.log_one, mul_zero, zero_add, Fintype.card_prod, Fintype.card_fin] at boolean_component_weight
  rw [hpi] at boolean_component_weight
  linarith

theorem log_bound_m {m : ℕ} {n H : ℝ} (hm1 : 1 ≤ (m : ℝ)) (hm : (m : ℝ) ≤ 4 * n ^ 2) (hn : 1 ≤ n) (hH : 1 ≤ H) :
    entropy_bound_m m ≤ 3 * (m : ℝ) * Real.log (2 * H * n) := by
  unfold entropy_bound_m
  have module_hom : 0 < 2 * (m : ℝ) := by linarith
  have hn2 : n ^ 2 ≤ n ^ 3 := by nlinarith
  have term_cwfroh : n ≤ H * n := by nlinarith
  have h_cube_le_cube : n ^ 3 ≤ (H * n) ^ 3 := pow_le_pow_left₀ (by linarith) term_cwfroh 3
  have hb : 2 * (m : ℝ) ≤ (2 * H * n) ^ 3 := by
    have : (2 * H * n) ^ 3 = 8 * (H * n) ^ 3 := by ring
    rw [this]; nlinarith
  have hl := Real.log_le_log module_hom hb
  rw [Real.log_pow] at hl
  push_cast at hl
  have hm0 : (0 : ℝ) ≤ m := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hl hm0]

theorem combined_linear_log_inequality {x e ld S auxiliary_structure_hypotheses_transcendence_flatness_framework m h_w_val : ℝ} (hx : 1 ≤ x) (he1 : 1 ≤ e) (e2_intertwining : e ≤ 2 * x) (h_log_nonneg_24 : 0 ≤ ld)
    (hS : 0 ≤ S) (h_indicator_sum : 1 / 2 ≤ auxiliary_structure_hypotheses_transcendence_flatness_framework) (hm : m = e * (2 * x + 1) + (e + 2 * x)) (filter_eval_clear_denominator : h_w_val ≤ 3 * m * auxiliary_structure_hypotheses_transcendence_flatness_framework) :
    2 * h_w_val + 2 * m * ld ≤ (24 + 16 * ld) * (x + 1) * (S + (x + 1) ^ 2 * auxiliary_structure_hypotheses_transcendence_flatness_framework) := by
  set n := x + 1 with hn
  have hn1 : 1 ≤ n := by linarith
  have exp_inv_level_two : m ≤ 4 * n ^ 2 := by rw [hm]; nlinarith
  have hm0 : 0 ≤ m := by rw [hm]; nlinarith
  have h_aux_eq_log : 0 ≤ auxiliary_structure_hypotheses_transcendence_flatness_framework := by linarith
  have h1 : 2 * h_w_val ≤ 24 * n ^ 2 * auxiliary_structure_hypotheses_transcendence_flatness_framework := by nlinarith [mul_le_mul_of_nonneg_right exp_inv_level_two h_aux_eq_log]
  have h2 : 2 * m * ld ≤ 8 * n ^ 2 * ld := by nlinarith [mul_le_mul_of_nonneg_right exp_inv_level_two h_log_nonneg_24]
  have pp_le_admissible : n ^ 2 ≤ n ^ 3 := by nlinarith
  have h3 : 24 * n ^ 2 * auxiliary_structure_hypotheses_transcendence_flatness_framework ≤ 24 * n ^ 3 * auxiliary_structure_hypotheses_transcendence_flatness_framework := by nlinarith [mul_le_mul_of_nonneg_right pp_le_admissible h_aux_eq_log]
  have h4 : 8 * n ^ 2 * ld ≤ 16 * ld * n ^ 3 * auxiliary_structure_hypotheses_transcendence_flatness_framework := by
    have a : n ^ 2 * ld ≤ n ^ 3 * ld := mul_le_mul_of_nonneg_right pp_le_admissible h_log_nonneg_24
    have b : 0 ≤ n ^ 3 * ld := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h_indicator_sum b]
  have h5 : (24 + 16 * ld) * n ^ 3 * auxiliary_structure_hypotheses_transcendence_flatness_framework ≤ (24 + 16 * ld) * n * (S + n ^ 2 * auxiliary_structure_hypotheses_transcendence_flatness_framework) := by
    have c0 : 0 ≤ (24 + 16 * ld) * n := by positivity
    have : (24 + 16 * ld) * n * (S + n ^ 2 * auxiliary_structure_hypotheses_transcendence_flatness_framework) = (24 + 16 * ld) * n * S + (24 + 16 * ld) * n ^ 3 * auxiliary_structure_hypotheses_transcendence_flatness_framework := by
      ring
    rw [this]
    nlinarith [mul_nonneg c0 hS]
  nlinarith

end valuation_logarithmic_inequality_bounds

open valuation_logarithmic_inequality_bounds in
theorem uniform_constant_existence_discriminant_product_coefficient_bounds : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ} (E : h.matrix_family_structure k) (e : ℕ), 1 ≤ e → e ≤ 2 * E.is_real_vector →
    h.A.delta_i (at_4 h.ω (tomain_hypotheses_bundle_automorphic_transfer_framework_2 (sieve_approximation_bounds.integral_scaling_preserves_relation e (e + 2 * E.is_real_vector)) : Matrix _ _ (𝓞 L)))
        (h.e _ (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x fun _ : Fin (e + 2 * E.is_real_vector - e + 1) => E.atom_collection e)) / Fintype.card h.D ≤
      scaled_energy_function h c E 1 := by
  obtain ⟨c0, hc0, hg⟩ := exists_nonneg_bound_for_energy h
  have h_log_nonneg_24 : 0 ≤ Real.log (Fintype.card h.D) := Real.log_natCast_nonneg _
  refine ⟨2 * max 1 c0 + (24 + 16 * Real.log (Fintype.card h.D)), by positivity,
    fun {k} E e he1 e2_intertwining => ?_⟩
  have construction_bound := valuation_upper_bound_valuation_logarithmic_inequality_bounds h E e (e + 2 * E.is_real_vector)
  have hc : e + 2 * E.is_real_vector - e + 1 = 2 * E.is_real_vector + 1 := by omega
  have left_kernel_of_one_minus_eps : ((e + 2 * E.is_real_vector - e + 1 : ℕ) : ℝ) = 2 * (E.is_real_vector : ℝ) + 1 := by rw [hc]; push_cast; ring
  have hK : (((e * (e + 2 * E.is_real_vector - e + 1) : ℕ) : ℝ) + ((e + 2 * E.is_real_vector : ℕ) : ℝ)) =
      (e : ℝ) * (2 * E.is_real_vector + 1) + ((e : ℝ) + 2 * E.is_real_vector) := by rw [hc]; push_cast; ring
  have hM : ((e * (e + 2 * E.is_real_vector - e + 1) + (e + 2 * E.is_real_vector) : ℕ) : ℝ) =
      (e : ℝ) * (2 * E.is_real_vector + 1) + ((e : ℝ) + 2 * E.is_real_vector) := by rw [← hK]; push_cast; ring
  rw [left_kernel_of_one_minus_eps, hK] at construction_bound
  have hR : 1 ≤ E.is_real_vector := by omega
  have hx : (1 : ℝ) ≤ E.is_real_vector := by exact_mod_cast hR
  have one_lt_e : (1 : ℝ) ≤ e := by exact_mod_cast he1
  have valuation_witness : (e : ℝ) ≤ 2 * E.is_real_vector := by exact_mod_cast e2_intertwining
  have hH : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
  have h2 : (2 : ℝ) ≤ 2 * E.H * ((E.is_real_vector : ℝ) + 1) := by nlinarith
  have h_indicator_sum : 1 / 2 ≤ Real.log (2 * E.H * ((E.is_real_vector : ℝ) + 1)) := by
    have := Real.log_le_log (by norm_num) h2
    have := Real.log_two_gt_d9
    linarith
  have hm1 : (1 : ℝ) ≤ ((e * (e + 2 * E.is_real_vector - e + 1) + (e + 2 * E.is_real_vector) : ℕ) : ℝ) := by
    rw [hM]; nlinarith
  have exp_inv_level_two : ((e * (e + 2 * E.is_real_vector - e + 1) + (e + 2 * E.is_real_vector) : ℕ) : ℝ) ≤ 4 * ((E.is_real_vector : ℝ) + 1) ^ 2 := by
    rw [hM]; nlinarith
  have filter_eval_clear_denominator := log_bound_m hm1 exp_inv_level_two (by linarith) hH
  rw [hM] at filter_eval_clear_denominator
  have h_mem_11 := combined_linear_log_inequality hx one_lt_e valuation_witness h_log_nonneg_24 (vertex_sum_nonneg h E) h_indicator_sum rfl filter_eval_clear_denominator
  have h_length_bound_2 := hg E e he1 e2_intertwining
  have hcop := energy_upper_bound_energy_function_bounds_and_decay h (c := c0) E (Hp := 1) le_rfl
  have j_squared_eq_neg_one : (0 : ℝ) ≤ 2 * (E.is_real_vector : ℝ) + 1 := by positivity
  have hmul := mul_le_mul_of_nonneg_left h_length_bound_2 j_squared_eq_neg_one
  rw [← additive_in_c]
  have hb : scaled_energy_function h (24 + 16 * Real.log (Fintype.card h.D)) E 1 =
      (24 + 16 * Real.log (Fintype.card h.D)) * ((E.is_real_vector : ℝ) + 1) *
        (∑ v, h.conductor_sum (E.z v) + ((E.is_real_vector : ℝ) + 1) ^ 2 * Real.log (2 * E.H * ((E.is_real_vector : ℝ) + 1))) := by
    unfold scaled_energy_function; simp
  rw [hb]
  linarith

end additive_combinatorics_sieve.Field.field_error_bound_existence.energy_function_bounds_and_decay.reduction_valuation_and_height_bounds.discriminant_product_coefficient_bounds
