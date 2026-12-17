import Proofs.sieve_height_bounds
import Proofs.q_power_monotonicity_3
import Proofs.normed_cone_structure_laws
import Proofs.orthogonal_pair_projection
import Proofs.telescoping_integral_bounds

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms
open entropy_decomposition_determinant normed_smul_metric_space

theorem prop_chain_a_holds : prop_chain_a_sieve_bilinear_intersection_axioms := by
  intro h_intro_124 h_symplectic_invariance h_bound_56 A n S 𝒜 σ _ _ _ _ Z w a b y y' e e' p m m' hF hy hy' hR hR' hlt
  have L := h_intro_124 S
  obtain ⟨P, hP, ⟨h1, h2⟩, -, -, hd, hip⟩ :=
    L.sieve_bilinear_field (L.and (L.and hR hR') (h_symplectic_invariance S y y' hy hy').2.2) hlt
  obtain ⟨E, hE⟩ := hF P hP
  have d1 : dist (A.fiber_map_x P y) (S.scaled_y0 w a P E) ≤ e := h1.2 E hE
  have d2 : dist (A.fiber_map_x P y') (S.scaled_y0 w b P E) ≤ e' := h2.2 E hE
  have coroot_commutes_with_other_e : 0 ≤ e' := dist_nonneg.trans d2
  have hL := h_bound_56 S P w E hP h1.1 hE.1
  obtain ⟨hdist, hna, integrality_from_condition, h_length_bound_2⟩ := hL.metric a b
  obtain ⟨-, hnb, hmb, -⟩ := hL.metric b a
  have key : ∀ x z : (A.residue_map_abbrev P).M.F, |norm_from_origin x - norm_from_origin z| ≤ dist x z := fun x z => abs_dist_sub_le x z 0
  have top_val_eq : entropy_decomposition_determinant.top_val ((A.residue_map_abbrev P).M.Sub Unit) = 1 := (A.residue_map_abbrev P).mass
  have h_red : |norm_from_origin y - kernel_induced_distance S a 0| ≤ e := by
    rw [← A.map_preserves_lattice_configuration_box_element_4 P y, ← hna]
    exact (key _ _).trans d1
  have h_sieve_weight : ∀ (x : A.M.F) (c : ℝ) (u : σ × Fin n → ℝ≥0), (S.scaled_y0 w u P E).step_mean = 0 →
      dist (A.fiber_map_x P x) (S.scaled_y0 w u P E) ≤ c → |x.step_mean| ≤ c := fun x c u hu hx => by
    have t := step_function_structure_entropy_decomposition_determinant.abs_coord_le_dist top_val_eq (A.fiber_map_x P x) (S.scaled_y0 w u P E)
    rw [A.map_preserves_lattice_configuration_box_element_3, hu, sub_zero] at t
    exact t.trans hx
  have integrality_result := h_sieve_weight y e a integrality_from_condition d1
  have eval_result := h_sieve_weight y' e' b hmb d2
  have realized_L_lipschitz : dist (A.fiber_map_x P y) (A.fiber_map_x P y') ≤ dist y y' := by
    simpa using (A.map_is_lipschitz_one_lattice_configuration_box_element P).dist_le_mul y y'
  refine ⟨?_, ?_, ?_, h_red, integrality_result⟩
  · rw [← hdist]
    have q := dist_dist_dist_le (A.fiber_map_x P y) (A.fiber_map_x P y') (S.scaled_y0 w a P E) (S.scaled_y0 w b P E)
    rw [Real.dist_eq] at q
    have q' := abs_le.1 q
    rw [abs_le]
    constructor <;> linarith [q'.1, q'.2]
  · have dist_increases := A.distance_increases_under_map_lattice_configuration_box_element P y y'
    rw [step_function_structure_entropy_decomposition_determinant.proj_bilinear_subtraction (show entropy_decomposition_determinant.top_val (A.M.Sub Unit) = 1 from A.top_val), ← h_length_bound_2]
    have choice_I2_lower_bound := bregman_abs_lipschitz (A.fiber_map_x P y) (A.fiber_map_x P y') (S.scaled_y0 w b P E)
    have choice_alpha_exponential_bound := bregman_abs_lipschitz (S.scaled_y0 w b P E) (A.fiber_map_x P y) (S.scaled_y0 w a P E)
    rw [dist_symm_normed_cone_structure (S.scaled_y0 w b P E) (A.fiber_map_x P y), dist_symm_normed_cone_structure (S.scaled_y0 w b P E) (S.scaled_y0 w a P E), hnb] at choice_alpha_exponential_bound
    rw [A.map_preserves_lattice_configuration_box_element_4] at choice_I2_lower_bound
    have hg : 0 ≤ kernel_induced_distance S b 0 := Real.sqrt_nonneg _
    have m1 : norm_from_origin y * dist (A.fiber_map_x P y') (S.scaled_y0 w b P E) ≤ e' * norm_from_origin y := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right d2 (norm_nonneg_normed_cone_structure_2 _)
    have double_poly_map : kernel_induced_distance S b 0 * dist (A.fiber_map_x P y) (S.scaled_y0 w a P E) ≤ e * kernel_induced_distance S b 0 := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right d1 hg
    have implication_chain_7 : e' * norm_from_origin y ≤ e' * (kernel_induced_distance S a 0 + e) :=
      mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 h_red).2]) coroot_commutes_with_other_e
    have H_product_rule : |y.step_mean * y'.step_mean| ≤ e * e' := by
      rw [abs_mul]
      exact mul_le_mul integrality_result eval_result (abs_nonneg _) ((abs_nonneg _).trans integrality_result)
    have aeval_ring_hom_transcendence_composite_result := abs_le.1 choice_I2_lower_bound
    have j_cusp_form_discriminant_decay := abs_le.1 choice_alpha_exponential_bound
    have h_main_implication := abs_le.1 H_product_rule
    rw [abs_le]
    constructor <;> nlinarith [aeval_ring_hom_transcendence_composite_result.1, aeval_ring_hom_transcendence_composite_result.2, j_cusp_form_discriminant_decay.1, j_cusp_form_discriminant_decay.2, h_main_implication.1, h_main_implication.2]
  · have hc : A.fiber_map_x P y.shift_by_neg_mean = (A.fiber_map_x P y).shift_by_neg_mean := by
      rw [show y.shift_by_neg_mean = y.is_unit_translation (-y.step_mean) from rfl, A.proj_translation, ← A.map_preserves_lattice_configuration_box_element_3 P y]
      rfl
    have hz : (S.scaled_y0 w a P E).shift_by_neg_mean = S.scaled_y0 w a P E := by
      rw [show (S.scaled_y0 w a P E).shift_by_neg_mean = (S.scaled_y0 w a P E).is_unit_translation (-(S.scaled_y0 w a P E).step_mean) from rfl, integrality_from_condition,
        neg_zero]
      simp
    rw [← A.map_preserves_lattice_configuration_box_element_4 P y.shift_by_neg_mean, hc, ← hna, ← hz]
    exact (key _ _).trans ((step_function_structure_entropy_decomposition_determinant.proj_distance_le_distance top_val_eq _ _).trans d1)

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms
