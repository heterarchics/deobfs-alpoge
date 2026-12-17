module

public import Proofs.shear_matrix_node_polynomials
public import Proofs.step_function_lipschitz
public import Proofs.lattice_discriminant_bounds
public import Proofs.normed_cone_structure

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.canonical_submodule_pair.diophantine_approximation_main_results

open entropy_decomposition_determinant entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3 entropy_decomposition_determinant.matrix_step_filtration_foundations normed_smul_metric_space

theorem sqrt_error_bound_with_Q {A : matroid_structure_entropy_decomposition_determinant_3} {k : ℕ} (F : arithmetic_geometry_heights.labeled_edge_structure A k) {ϱ : ℝ} (h_kernel_cond : ∀ v, norm_from_origin (F.E.z v) ≤ ϱ) :
    F.main_quantity ≤ (k * ϱ - norm_from_origin (F.E.mk_step_function_data.support_pair ((1 : ℚ), 0))) * norm_from_origin (F.E.mk_step_function_data.support_pair ((1 : ℚ), 0)) +
      (k * ϱ - norm_from_origin (F.E.mk_step_function_data.support_pair ((1 : ℚ), 0))) ^ 2 / (2 * k) := by
  have transfer_prop_a : (2 : ℝ) ≤ k := by exact_mod_cast F.two_le
  have h_k_pos : (0 : ℝ) < k := by linarith
  have last_component_7 : ∀ s : ℚ, norm_from_origin (F.E.mk_step_function_data.support_pair (s, 1)) = norm_from_origin (F.E.mk_step_function_data.support_pair ((1 : ℚ), 0)) := fun s => by
    rw [F.E.mk_step_function_data.norm_of_nonzero_pair_eq_sqrt (p := (s, 1)) (by simp), F.E.mk_step_function_data.norm_of_nonzero_pair_eq_sqrt (p := ((1 : ℚ), 0)) (by simp)]
  have h_cofinite_limit_eq : F.E.mk_step_function_data.cofinite_limit_distance F.E.mk_step_function_data = norm_from_origin (F.E.mk_step_function_data.support_pair ((1 : ℚ), 0)) ^ 2 :=
    F.E.mk_step_function_data.self_discriminant_is_square (p := ((1 : ℚ), 0)) (by simp)
  set η' := norm_from_origin (F.E.mk_step_function_data.support_pair ((1 : ℚ), 0)) with eta_bound
  have h_cc_nonzero : 0 ≤ η' := norm_nonneg_normed_cone_structure_3 _
  have norm_nonneg_z : ∀ v, 0 ≤ norm_from_origin (F.E.z v) := fun v => norm_nonneg_normed_cone_structure_3 _
  have hip : ∀ v, inner_product_form (F.E.z v) (F.E.mk_step_function_data.support_pair ((F.node v : ℚ), 1)) ≤ ϱ * η' := fun v => by
    refine (le_abs_self _).trans ((inner_le_norm_mul_norm_normed_cone_structure_3 _ _).trans ?_)
    rw [last_component_7]
    exact mul_le_mul_of_nonneg_right (h_kernel_cond v) h_cc_nonzero
  have hsq : ∀ v, norm_from_origin (F.E.z v) ^ 2 ≤ ϱ ^ 2 := fun v => pow_le_pow_left₀ (norm_nonneg_z v) (h_kernel_cond v) 2
  have hs1 : ∑ v, inner_product_form (F.E.z v) (F.E.mk_step_function_data.support_pair ((F.node v : ℚ), 1)) ≤ k * (ϱ * η') := by
    refine (Finset.sum_le_sum fun v _ => hip v).trans ?_
    simp
  have pfaffian_as_determinant_of_submatrix : ∑ v, norm_from_origin (F.E.z v) ^ 2 ≤ k * ϱ ^ 2 := by
    refine (Finset.sum_le_sum fun v _ => hsq v).trans ?_
    simp
  have hc : 0 ≤ 1 - 1 / (k : ℝ) := by
    rw [sub_nonneg, div_le_one h_k_pos]
    linarith
  have t1 := mul_le_mul_of_nonneg_left hs1 hc
  have t2 : 1 / 2 * ∑ v, norm_from_origin (F.E.z v) ^ 2 ≤ 1 / 2 * (k * ϱ ^ 2) := by linarith
  have fiber_product_construction : (1 - 1 / (k : ℝ)) * (k * (ϱ * η')) - (1 - 1 / (2 * k : ℝ)) * η' ^ 2 + 1 / 2 * (k * ϱ ^ 2) =
      (k * ϱ - η') * η' + (k * ϱ - η') ^ 2 / (2 * k) := by
    field_simp
    ring
  simp only [arithmetic_geometry_heights.labeled_edge_structure.main_quantity]
  rw [h_cofinite_limit_eq]
  linarith

theorem energy_difference_inequality {k lam P P' E₁ E₂ K η' : ℝ} (hk : 1 ≤ k) (is_homogeneous : 0 ≤ lam) (hP' : 3 / 4 * P ≤ P') (h_closed_ball_prop : P' ≤ P)
    (h_approx_condition : 0 ≤ E₁) (h_prob_indep_bound_5 : 0 ≤ E₂) (h_cc_nonzero : 0 ≤ η') (h_eta_4 : η' ≤ K) (hK : K ≤ lam * P + E₁) (hη : lam * P' - E₂ ≤ η') :
    (K - η') * η' + (K - η') ^ 2 / (2 * k) ≤
      lam ^ 2 * ((P - P') * P' + (P - P') ^ 2 / (2 * k)) + 4 * (E₁ + E₂) * (lam * P + E₁ + E₂) := by
  have hP0 : 0 ≤ P := by linarith
  have p_ne_zero : 0 ≤ P' := by linarith
  have h_root_subfield : 0 ≤ lam * P := mul_nonneg is_homogeneous hP0
  have transition_matrix_existence : 0 < 2 * k := by linarith
  have h_zero_ne_k : (2 * k) ≠ 0 := transition_matrix_existence.ne'
  set E := E₁ + E₂ with hE
  have h_e_eq_zero : 0 ≤ E := by linarith
  have first_map_eq : 0 ≤ lam ^ 2 * ((P - P') * P' + (P - P') ^ 2 / (2 * k)) :=
    mul_nonneg (sq_nonneg lam) (add_nonneg (mul_nonneg (by linarith) p_ne_zero) (div_nonneg (sq_nonneg _) transition_matrix_existence.le))
  have h_conjugation : 0 ≤ E * (lam * P + E₁ + E₂) := mul_nonneg h_e_eq_zero (by linarith)
  by_cases half_r_s_eq : lam * P + E₁ ≤ 2 * (lam * P' - E₂)
  · set m := lam * P' - E₂ with hm
    have hm0 : 0 ≤ m := by linarith
    have term_llixxv : K ≤ 2 * m := hK.trans half_r_s_eq
    have h1 : (η' - m) * (K - η' - m) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    have h2 : 0 ≤ (η' - m) * (2 * K - η' - m) / (2 * k) :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) transition_matrix_existence.le
    have key : (K - η') * η' + (K - η') ^ 2 / (2 * k) - ((K - m) * m + (K - m) ^ 2 / (2 * k)) =
        (η' - m) * (K - η' - m) - (η' - m) * (2 * K - η' - m) / (2 * k) := by
      field_simp
      ring
    have s1 : (K - η') * η' + (K - η') ^ 2 / (2 * k) ≤ (K - m) * m + (K - m) ^ 2 / (2 * k) := by linarith
    set D₀ := lam * (P - P') + E with h_eventually
    have moller_character_formula : 0 ≤ K - m := by linarith
    have h_finrank_pos : K - m ≤ D₀ := by linarith
    have s2 : (K - m) * m ≤ D₀ * m := mul_le_mul_of_nonneg_right h_finrank_pos hm0
    have main_theorem_chain_2_main_implication_chains : (K - m) ^ 2 / (2 * k) ≤ D₀ ^ 2 / (2 * k) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ moller_character_formula h_finrank_pos 2) transition_matrix_existence.le
    have hD0 : 0 ≤ D₀ := moller_character_formula.trans h_finrank_pos
    have main_theorem_chain_3_main_implication_chains : D₀ * m ≤ D₀ * (lam * P') := mul_le_mul_of_nonneg_left (by linarith) hD0
    have hx : 0 ≤ 2 * (lam * (P - P')) * E + E ^ 2 :=
      add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg is_homogeneous (by linarith))) h_e_eq_zero) (sq_nonneg E)
    have hypotheses_implication_chain : D₀ ^ 2 / (2 * k) =
        (lam * (P - P')) ^ 2 / (2 * k) + (2 * (lam * (P - P')) * E + E ^ 2) / (2 * k) := by
      rw [h_eventually]; ring
    have e6_weight_finset : (2 * (lam * (P - P')) * E + E ^ 2) / (2 * k) ≤ (2 * (lam * (P - P')) * E + E ^ 2) / 2 :=
      div_le_div_of_nonneg_left hx (by norm_num) (by linarith)
    have e7_weight_finset : (lam * (P - P')) ^ 2 / (2 * k) = lam ^ 2 * ((P - P') ^ 2 / (2 * k)) := by ring
    have h_combined_bound : D₀ * (lam * P') = lam ^ 2 * ((P - P') * P') + E * (lam * P') := by rw [h_eventually]; ring
    have h_construction_2 : E * (lam * P') + (2 * (lam * (P - P')) * E + E ^ 2) / 2 ≤ E * (lam * P + E₁ + E₂) := by
      have : E ^ 2 = E * E := sq E
      nlinarith
    have h_lam_sq_eq : lam ^ 2 * ((P - P') * P' + (P - P') ^ 2 / (2 * k)) =
        lam ^ 2 * ((P - P') * P') + lam ^ 2 * ((P - P') ^ 2 / (2 * k)) := by ring
    linarith
  · push_neg at half_r_s_eq
    have h_dvd_span : lam * (3 / 4 * P) ≤ lam * P' := mul_le_mul_of_nonneg_left hP' is_homogeneous
    have residue_ring_hom : K ≤ 4 * E := by linarith
    have hK0 : 0 ≤ K := h_cc_nonzero.trans h_eta_4
    have t1 : (K - η') ^ 2 / (2 * k) ≤ (K - η') ^ 2 / 2 :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) (by linarith)
    have t2 : (K - η') * η' + (K - η') ^ 2 / 2 ≤ K ^ 2 / 2 := by nlinarith
    have bound_on_bind_one_pow_lie_lattice_entry_bounds : K ^ 2 ≤ 4 * E * (lam * P + E₁ + E₂) := by nlinarith
    nlinarith

end spectral_character_approximation.canonical_submodule_pair.diophantine_approximation_main_results
