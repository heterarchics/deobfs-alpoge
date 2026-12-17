module

public import Proofs.zmod_sieve_equidistribution
public import Proofs.shear_matrix_equidistribution
public import Proofs.tower_transform_y_functional
public import Proofs.crt_distance_bound
public import Proofs.group_action_independence

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.zmod_equidistribution_main.cross_modular_distance

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {q q' Q Q₂ : ℕ} [NeZero q] [NeZero q'] [NeZero Q] [NeZero Q₂]
  {a : ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}

theorem distance_bound_for_combined_approximants (hT : sieve_condition sc) (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (pair_second_component : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hq : (q' : ℝ) * sc.T ^ 4 ≤ q) (shifted_approximation_cond : w.field_sieve_data sc Q (fun m μ => a m μ - θ))
    {h_seminorm_choice : structure_with_cell_distance_bound w sc q (fun m μ => a m μ - θ)} {h_shifted_approx_struct : structure_with_cell_distance_bound w sc q' (fun m μ => a m μ - θ)} (h_semi_norm : approximation_structure_zmod_equidistribution_main h_seminorm_choice) (h_range_base : approximation_structure_zmod_equidistribution_main h_shifted_approx_struct)
    {Z : product_finite_type → ZMod q} {X' : product_finite_type → ZMod q'} (h_subset_4 : uniform_random_variable fun o => (Z o, X' o)) :
    dist (step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant 1 (h_seminorm_choice.Y (fun o => Z o + ((X' o).val : ZMod q)) ⊞₂
        (1 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant Z ⊞₂ (1 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X')) (h_shifted_approx_struct.Y X') ≤ sieve_decay_power sc 2 := by
  classical
  set P : product_finite_type → ZMod q × ZMod q' := fun o => (Z o, X' o) with hP
  have hloc : Loc P := h_subset_4.1
  have hX' : uniform_random_variable X' := matrix_word_data.composition_preserves_property_predicate_height_bounds matrix_word_data.prod_snd_is_valid P h_subset_4
  have hI : Indep Z X' := uniform_random_variable.indep_2 h_subset_4
  let e : ZMod q × ZMod q' ≃ ZMod q × ZMod q' :=
    { toFun := fun p => (p.1 + ((p.2.val : ℕ) : ZMod q), p.2)
      invFun := fun p => (p.1 - ((p.2.val : ℕ) : ZMod q), p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have hf : ∀ X : product_finite_type → ZMod q × ZMod q', uniform_random_variable X →
      uniform_random_variable fun o => (fun p : ZMod q × ZMod q' => p.1 + ((p.2.val : ℕ) : ZMod q)) (X o) := fun X hX =>
    matrix_word_data.composition_preserves_property_predicate_height_bounds matrix_word_data.prod_fst_is_valid _ (matrix_word_data.composition_preserves_property_predicate_height_bounds (matrix_word_data.equiv_is_valid e) X hX)
  let y : approximation_data_field_sieve_construction w (ZMod q × ZMod q') := h_seminorm_choice.toapproximation_data_field_sieve_construction.preimage_2 (fun p => p.1 + ((p.2.val : ℕ) : ZMod q)) hf
  let y' : approximation_data_field_sieve_construction w (ZMod q × ZMod q') := matrix_word_data.preimage_2 Prod.snd matrix_word_data.prod_snd_is_valid h_shifted_approx_struct.toapproximation_data_field_sieve_construction
  have hu : exists_coloring_stabilizer_probabilistic_independence_bounds_3 ((matrix_word_data.perturbed_element_construction 1 Prod.snd (matrix_word_data.perturbed_element_construction 1 Prod.fst y)).Y P) :=
    stabilizer_of_coloring.coloring_stabilizer_with_local_implies_exists_coloring_stabilizer ((matrix_word_data.perturbed_element_construction 1 Prod.snd (matrix_word_data.perturbed_element_construction 1 Prod.fst y)).fix P h_subset_4) hloc
  have hu' : exists_coloring_stabilizer_probabilistic_independence_bounds_3 ((matrix_word_data.perturbed_element_construction 1 Prod.snd (matrix_word_data.perturbed_element_construction 1 Prod.fst y')).Y P) :=
    stabilizer_of_coloring.coloring_stabilizer_with_local_implies_exists_coloring_stabilizer ((matrix_word_data.perturbed_element_construction 1 Prod.snd (matrix_word_data.perturbed_element_construction 1 Prod.fst y')).fix P h_subset_4) hloc
  have hsplit := matrix_word_data.transform_Y_invariant_under_indep_decomp (w := w) (1 : ℝ≥0) (φ := Prod.fst) (ψ := Prod.snd)
    (fun a b h => by simpa using h) y' P h_subset_4 hI (x := 0) (x' := h_shifted_approx_struct.Y X')
    (matrix_word_data.zero_fixes_every_X _) (h_shifted_approx_struct.fix X' hX') matrix_word_data.zero_mean_is_zero (h_shifted_approx_struct.mean X' hX')
    (by rw [entropy_decomposition_determinant.normed_smul_metric_space.midpoint_zero_left]; rfl)
  have hR : step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant 1 (h_shifted_approx_struct.Y X' ⊞₂ (1 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant Z ⊞₂
      (1 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X') = h_shifted_approx_struct.Y X' := hsplit
  rw [← hR]
  have hc := zmod_equidistribution_main.dist_bound_crt hq hQ pair_second_component hT shifted_approximation_cond h_semi_norm h_range_base h_subset_4
  calc _ ≤ dist (h_seminorm_choice.Y (fun o => Z o + ((X' o).val : ZMod q)) ⊞₂ (1 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant Z ⊞₂
          (1 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X')
        (h_shifted_approx_struct.Y X' ⊞₂ (1 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant Z ⊞₂ (1 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X') :=
        flow_is_contraction hu hu' 1
    _ ≤ dist (h_seminorm_choice.Y (fun o => Z o + ((X' o).val : ZMod q)) ⊞₂ (1 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant Z)
        (h_shifted_approx_struct.Y X' ⊞₂ (1 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant Z) := weighted_triple_approximation.binary_op_lipschitz_left _ _ _
    _ ≤ sieve_decay_power sc 2 := by simpa only [one_smul] using hc

end spectral_character_approximation.zmod_equidistribution_main.cross_modular_distance
