import Proofs.sieve_height_bounds
import Proofs.q_power_monotonicity_3
import Proofs.normed_cone_structure
import Proofs.projection_orth_decomp
import Proofs.riemann_sum_norm_bounds

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms
open entropy_decomposition_determinant normed_smul_metric_space

theorem prop_chain_a_holds : prop_chain_a_sieve_bilinear_intersection_axioms := by
  intro h_intro_116 h_symplectic_invariance h_bound_61 A n S 𝒜 σ _ _ _ _ Z w a b y y' e e' p m m' hF hy hy' hR hR' hlt
  have L := h_intro_116 S
  obtain ⟨P, hP, ⟨h1, h2⟩, -, -, hd, hip⟩ :=
    L.sieve_bilinear_field (L.and (L.and hR hR') (h_symplectic_invariance S y y' hy hy').2.2) hlt
  obtain ⟨E, hE⟩ := hF P hP
  have d1 : dist (A.field_map P y) (S.scaled_y0 w a P E) ≤ e := h1.2 E hE
  have d2 : dist (A.field_map P y') (S.scaled_y0 w b P E) ≤ e' := h2.2 E hE
  have coroot_commutes_with_other_e : 0 ≤ e' := dist_nonneg.trans d2
  have hL := h_bound_61 S P w E hP h1.1 hE.1
  obtain ⟨hdist, hna, integrality_from_condition, h_length_bound_2⟩ := hL.metric a b
  obtain ⟨-, hnb, hmb, -⟩ := hL.metric b a
  have key : ∀ x z : (A.lift_zmod_equidistribution_approximation P).M.F, |p_adic_norm_formula x - p_adic_norm_formula z| ≤ dist x z := fun x z => abs_dist_sub_le x z 0
  have top_val_eq : entropy_decomposition_determinant.lift_sum_formula ((A.lift_zmod_equidistribution_approximation P).M.Sub Unit) = 1 := (A.lift_zmod_equidistribution_approximation P).mass
  have h_red : |p_adic_norm_formula y - h_mu_property S a 0| ≤ e := by
    rw [← A.map_preserves_lattice_configuration_box_element_4 P y, ← hna]
    exact (key _ _).trans d1
  have h_sieve_weight_2 : ∀ (x : A.M.F) (c : ℝ) (u : σ × Fin n → ℝ≥0), (S.scaled_y0 w u P E).step_mean = 0 →
      dist (A.field_map P x) (S.scaled_y0 w u P E) ≤ c → |x.step_mean| ≤ c := fun x c u hu hx => by
    have t := step_function_structure_entropy_decomposition_determinant.abs_val_le_dist top_val_eq (A.field_map P x) (S.scaled_y0 w u P E)
    rw [A.map_preserves_lattice_configuration_box_element_3, hu, sub_zero] at t
    exact t.trans hx
  have integrality_result := h_sieve_weight_2 y e a integrality_from_condition d1
  have eval_result := h_sieve_weight_2 y' e' b hmb d2
  have minimizer_stability : dist (A.field_map P y) (A.field_map P y') ≤ dist y y' := by
    simpa using (A.map_is_lipschitz_one_lattice_configuration_box_element P).dist_le_mul y y'
  refine ⟨?_, ?_, ?_, h_red, integrality_result⟩
  · rw [← hdist]
    have q := dist_dist_dist_le (A.field_map P y) (A.field_map P y') (S.scaled_y0 w a P E) (S.scaled_y0 w b P E)
    rw [Real.dist_eq] at q
    have q' := abs_le.1 q
    rw [abs_le]
    constructor <;> linarith [q'.1, q'.2]
  · have dist_increases := A.integral_monotone_in_distance P y y'
    rw [step_function_structure_entropy_decomposition_determinant.proj_mul_sub (show entropy_decomposition_determinant.lift_sum_formula (A.M.Sub Unit) = 1 from A.lift_sum_formula), ← h_length_bound_2]
    have i_two_ge_one := cross_inner_product_approx (A.field_map P y) (A.field_map P y') (S.scaled_y0 w b P E)
    have inv_gamma_mul_eq_one := cross_inner_product_approx (S.scaled_y0 w b P E) (A.field_map P y) (S.scaled_y0 w a P E)
    rw [hermitian_trace_form_symmetric (S.scaled_y0 w b P E) (A.field_map P y), hermitian_trace_form_symmetric (S.scaled_y0 w b P E) (S.scaled_y0 w a P E), hnb] at inv_gamma_mul_eq_one
    rw [A.map_preserves_lattice_configuration_box_element_4] at i_two_ge_one
    have hg : 0 ≤ h_mu_property S b 0 := Real.sqrt_nonneg _
    have m1 : p_adic_norm_formula y * dist (A.field_map P y') (S.scaled_y0 w b P E) ≤ e' * p_adic_norm_formula y := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right d2 (norm_nonneg_normed_cone_structure_3 _)
    have double_poly_map : h_mu_property S b 0 * dist (A.field_map P y) (S.scaled_y0 w a P E) ≤ e * h_mu_property S b 0 := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right d1 hg
    have ad_J_is_idempotent_cubed : e' * p_adic_norm_formula y ≤ e' * (h_mu_property S a 0 + e) :=
      mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 h_red).2]) coroot_commutes_with_other_e
    have H_product_rule : |y.step_mean * y'.step_mean| ≤ e * e' := by
      rw [abs_mul]
      exact mul_le_mul integrality_result eval_result (abs_nonneg _) ((abs_nonneg _).trans integrality_result)
    have delta_x_expansion_sum := abs_le.1 i_two_ge_one
    have delta_eq_difference := abs_le.1 inv_gamma_mul_eq_one
    have h_main_implication := abs_le.1 H_product_rule
    rw [abs_le]
    constructor <;> nlinarith [delta_x_expansion_sum.1, delta_x_expansion_sum.2, delta_eq_difference.1, delta_eq_difference.2, h_main_implication.1, h_main_implication.2]
  · have hc : A.field_map P y.is_rat_of = (A.field_map P y).is_rat_of := by
      rw [show y.is_rat_of = y.translate_step (-y.step_mean) from rfl, A.proj_translation, ← A.map_preserves_lattice_configuration_box_element_3 P y]
      rfl
    have hz : (S.scaled_y0 w a P E).is_rat_of = S.scaled_y0 w a P E := by
      rw [show (S.scaled_y0 w a P E).is_rat_of = (S.scaled_y0 w a P E).translate_step (-(S.scaled_y0 w a P E).step_mean) from rfl, integrality_from_condition,
        neg_zero]
      simp
    rw [← A.map_preserves_lattice_configuration_box_element_4 P y.is_rat_of, hc, ← hna, ← hz]
    exact (key _ _).trans ((step_function_structure_entropy_decomposition_determinant.proj_dist_le_dist top_val_eq _ _).trans d1)

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms
