module

public import Proofs.matrix_truncation_gauss_sum
public import Proofs.unipotent_trunc_matrix

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant normed_smul_metric_space matrix_step_filtration_foundations

variable {A : matroid_structure_entropy_decomposition_determinant_3} (P : Nat.Primes)

theorem basis_functional_upper_bound {𝔟 : integral_element_structure A.M} (h : 𝔟.bdd_above_condition) (u : ℤ) {x : A.M.F} {R : ℕ} (hx : is_step_function_matrix_step_filtration_foundations x R) {q : ℕ}
    (hq : 2 * R ≤ q) :
    𝔟.local_energy_density (foldr_update u) x R ≤
      fin_sum_inclusion (step_function_structure_entropy_decomposition_determinant.lift_equiv ((restrict_basis P 𝔟).box_sum_over_finite_set (a1_2 P (u : ZMod P), 1))) (A.field_map P x) + prime_exponent_existence P 𝔟 (u : ZMod P) q := by
  set v : ZMod P := (u : ZMod P) with boolean_component_weight
  have differentiability_of_matrix_determinant : (foldr_update u).det ≠ 0 := by simp [foldr_update, Matrix.det_fin_two]
  have hdet' : (one_point_matrix_matrix_step_filtration_foundations (zmod_to_one_point P v)).det ≠ 0 := by rw [one_point_matrix_det_one_matrix_step_filtration_foundations_3]; exact one_ne_zero
  obtain ⟨hfin, hrk, -, -⟩ := restrict_basis_properties P h
  have hL : A.red P (reverse_window_sequence x R) = reverse_window_sequence (A.field_map P x) R := by
    unfold reverse_window_sequence
    rw [matroid_structure_entropy_decomposition_determinant_3.red_commutes_with_supr]
    congr 1
  have key : ∀ e, finite_strict_complete_distance.theta_log_map (𝔟.cons_vector (foldr_update u) (2 * R) ⊓ reverse_window_sequence x R) ≤
      finite_strict_complete_distance.theta_log_map (𝔟.cons_vector (foldr_update u) (2 * R)) + finite_strict_complete_distance.theta_log_map ((restrict_basis P 𝔟).cons_vector (one_point_matrix_matrix_step_filtration_foundations (zmod_to_one_point P v)) (2 * R) ⊓
        reverse_window_sequence (A.field_map P x) R) - finite_strict_complete_distance.theta_log_map ((basis_to_module_map P 𝔟 e).map (trunc_times_inverse (one_point_matrix_matrix_step_filtration_foundations (zmod_to_one_point P v)) (2 * R) e)) := by
    intro e
    have hj := rational_unipotent_trunc_identity u (2 * R) e
    have h_j_eq_comp := zmod_unipotent_trunc_identity P u (2 * R) e
    have e1 := rank_submodular_identity (trunc_times_inverse (foldr_update u) (2 * R) e) (𝔟.b e) (reverse_window_sequence x R)
    have h_main_bound_2 : A.red P (𝔟.b e ⊓ (reverse_window_sequence x R).preimage_2 (trunc_times_inverse (foldr_update u) (2 * R) e)) ≤
        A.red P (𝔟.b e) ⊓ (reverse_window_sequence (A.field_map P x) R).preimage_2 (trunc_times_inverse (one_point_matrix_matrix_step_filtration_foundations (zmod_to_one_point P v)) (2 * R) e) := by
      rw [hj, h_j_eq_comp, ← hL]
      exact matroid_structure_entropy_decomposition_determinant_3.red_commut_with_map P _ _ _
    have e2 : finite_strict_complete_distance.theta_log_map (𝔟.b e ⊓ (reverse_window_sequence x R).preimage_2 (trunc_times_inverse (foldr_update u) (2 * R) e)) ≤
        finite_strict_complete_distance.theta_log_map (A.red P (𝔟.b e) ⊓ (reverse_window_sequence (A.field_map P x) R).preimage_2 (trunc_times_inverse (one_point_matrix_matrix_step_filtration_foundations (zmod_to_one_point P v)) (2 * R) e)) := by
      rw [← A.preserves_lattice_configuration_box_element P (𝔟.b e ⊓ (reverse_window_sequence x R).preimage_2 (trunc_times_inverse (foldr_update u) (2 * R) e))]
      exact finite_strict_complete_distance.rank_monotone_in_naturals h_main_bound_2
    have g_inverse_lipschitz := rank_submodular_identity (trunc_times_inverse (one_point_matrix_matrix_step_filtration_foundations (zmod_to_one_point P v)) (2 * R) e) (A.red P (𝔟.b e)) (reverse_window_sequence (A.field_map P x) R)
    have hsub : (A.red P (𝔟.b e)).map (trunc_times_inverse (one_point_matrix_matrix_step_filtration_foundations (zmod_to_one_point P v)) (2 * R) e) ≤
        (restrict_basis P 𝔟).cons_vector (one_point_matrix_matrix_step_filtration_foundations (zmod_to_one_point P v)) (2 * R) :=
      (le_iSup (fun e => (basis_to_module_map P 𝔟 e).map (trunc_times_inverse (one_point_matrix_matrix_step_filtration_foundations (zmod_to_one_point P v)) (2 * R) e)) e).trans
        (z_bound_by_sup P h v (2 * R))
    have eventually_property_c_at_top : finite_strict_complete_distance.theta_log_map ((A.red P (𝔟.b e)).map (trunc_times_inverse (one_point_matrix_matrix_step_filtration_foundations (zmod_to_one_point P v)) (2 * R) e) ⊓ reverse_window_sequence (A.field_map P x) R) ≤
        finite_strict_complete_distance.theta_log_map ((restrict_basis P 𝔟).cons_vector (one_point_matrix_matrix_step_filtration_foundations (zmod_to_one_point P v)) (2 * R) ⊓ reverse_window_sequence (A.field_map P x) R) :=
      finite_strict_complete_distance.rank_monotone_in_naturals (inf_le_inf_right _ hsub)
    have bounded_height_and_index_main_implication := A.preserves_lattice_configuration_box_element P (𝔟.b e)
    have hX := basis_map_bound_by_height 𝔟 differentiability_of_matrix_determinant (2 * R) e
    have hm := finite_strict_complete_distance.rank_modular_law_matroid_filtration_valuation ((𝔟.b e).map (trunc_times_inverse (foldr_update u) (2 * R) e)) (𝔟.cons_vector (foldr_update u) (2 * R) ⊓ reverse_window_sequence x R)
    have h7 : (𝔟.b e).map (trunc_times_inverse (foldr_update u) (2 * R) e) ⊓ (𝔟.cons_vector (foldr_update u) (2 * R) ⊓ reverse_window_sequence x R) =
        (𝔟.b e).map (trunc_times_inverse (foldr_update u) (2 * R) e) ⊓ reverse_window_sequence x R := by
      rw [← inf_assoc, inf_eq_left.2 hX]
    have z_sub_x_ne_zero : finite_strict_complete_distance.theta_log_map ((𝔟.b e).map (trunc_times_inverse (foldr_update u) (2 * R) e) ⊔ (𝔟.cons_vector (foldr_update u) (2 * R) ⊓ reverse_window_sequence x R)) ≤
        finite_strict_complete_distance.theta_log_map (𝔟.cons_vector (foldr_update u) (2 * R)) := finite_strict_complete_distance.rank_monotone_in_naturals (sup_le hX inf_le_left)
    rw [h7] at hm
    show _ ≤ _ - finite_strict_complete_distance.theta_log_map ((A.red P (𝔟.b e)).map (trunc_times_inverse (one_point_matrix_matrix_step_filtration_foundations (zmod_to_one_point P v)) (2 * R) e))
    linarith
  have hlim := (tendsto_z_map P 𝔟 v (2 * R)).const_sub
    (finite_strict_complete_distance.theta_log_map (𝔟.cons_vector (foldr_update u) (2 * R)) + finite_strict_complete_distance.theta_log_map ((restrict_basis P 𝔟).cons_vector (one_point_matrix_matrix_step_filtration_foundations (zmod_to_one_point P v)) (2 * R) ⊓
      reverse_window_sequence (A.field_map P x) R))
  have left_kernel_of_one_minus_eps := ge_of_tendsto' hlim key
  have winding_number_lattice := integral_element_structure.degree_of_group_action 𝔟 differentiability_of_matrix_determinant (2 * R)
  have hb := basis_map_bound_by_transformed hfin hdet' (matroid_structure_entropy_decomposition_determinant_3.preserved_under_submodule_elimination_and_entropy_4 P hx)
  have hz := zmod_unipotent_pair_eq P v
  simp only [matrix_to_pair] at hz
  rw [hz] at hb
  have hom : prime_exponent_existence P 𝔟 v (2 * R) ≤ prime_exponent_existence P 𝔟 v q := monotone_scaled_section_coefficient_bounds P h v hq
  unfold integral_element_structure.local_energy_density at hb ⊢
  unfold prime_exponent_existence at hom
  rw [hrk] at hb
  push_cast at winding_number_lattice hom ⊢
  unfold prime_exponent_existence
  linarith

end additive_combinatorics_sieve
