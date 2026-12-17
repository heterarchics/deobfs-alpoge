module

public import Proofs.shear_matrix_equidistribution
import Proofs.convolution_measurable_entropy
import Proofs.probabilistic_independence_bounds_4
import Proofs.vojta_zmod_two_decomposition
import Proofs.convex_cone_partial_sums
import Proofs.kernel_equivariance_local
import Proofs.approximation_independence
import Proofs.finset_sum_pair_ops
import Proofs.equidistribution_independence
import Proofs.projection_renaming_subgroup
import Proofs.antipodal_normed_cone
import Proofs.normed_cone_structure
import Proofs.step_function_integration

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

namespace matrix_word_data

variable {Γ Θ tiling_type : Type} [Fintype Γ] [Fintype Θ] [Fintype tiling_type]

private theorem integral_smul_homogeneous (Z : product_finite_type → Γ) (c : ℝ≥0) (z : w.A.M.F) : preserves_truncation Z (c • z) = c • preserves_truncation Z z := by
  have hp := projection_properties_probabilistic_independence_bounds_3 (fixed_set_of_cocycle_nonempty_closed Z).1 (fixed_set_of_cocycle_nonempty_closed Z).2 z
  have hp1 : stabilizer_of_coloring Z (preserves_truncation Z z) := hp.1
  have hp2 : inner_product_form z (preserves_truncation Z z) = norm_from_origin (preserves_truncation Z z) ^ 2 := hp.2.1
  have hp3 : ∀ u, stabilizer_of_coloring Z u → inner_product_form z u ≤ inner_product_form (preserves_truncation Z z) u := fun u hu => hp.2.2.1 u hu
  refine renaming_stabilizer_and_projections.projection_uniqueness (fixed_set_of_cocycle_nonempty_closed Z).1 (fixed_set_of_cocycle_nonempty_closed Z).2 ((fixed_set_of_cocycle_nonempty_closed Z).1.smul c _ hp1)
    (fun v boolean_component_weight => ?_) ?_
  · rw [normed_smul_metric_space.inner_smul_left_nnreal, normed_smul_metric_space.inner_smul_left_nnreal]
    exact mul_le_mul_of_nonneg_left (hp3 v boolean_component_weight) (NNReal.coe_nonneg c)
  · rw [normed_smul_metric_space.norm_smul_nnreal, normed_smul_metric_space.smul_invariant_dist, hp2]
    exact le_of_eq (by ring)

private theorem tower_transform_smul {X : product_finite_type → Γ} (hX : uniform_random_variable X) {u : w.A.M.F} (hu : stabilizer_of_coloring X u) (θ c : ℝ≥0) :
    step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant (c * θ) (c • u) = c • step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant θ u := by
  obtain ⟨B, hB⟩ := convex_finset_sum_and_digit_independence.exists_basis_x hX
  have hcu : stabilizer_of_coloring X (c • u) := (fixed_set_of_cocycle_nonempty_closed X).1.smul c _ hu
  rw [eq_G_minus hB hcu (c * θ), eq_G_minus hB hu θ, mul_smul, ← normed_smul_metric_space.smul_dist_add, integral_smul_homogeneous]

private theorem tower_transform_inverse (θ : ℝ≥0) {X : product_finite_type → Γ} (hX : uniform_random_variable X) {v : w.A.M.F} (boolean_component_weight : stabilizer_of_coloring X v) :
    step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant θ (v ⊞₂ θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X) = v := by
  obtain ⟨B, hB⟩ := convex_finset_sum_and_digit_independence.exists_basis_x hX
  have in_tsch_eval : stabilizer_of_coloring X (θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X) := (fixed_set_of_cocycle_nonempty_closed X).1.smul θ _ (W_Z_satisfies_predicate hX.1)
  have hu : stabilizer_of_coloring X (v ⊞₂ θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X) := (fixed_set_of_cocycle_nonempty_closed X).1.box _ boolean_component_weight _ in_tsch_eval
  rw [eq_G_minus hB hu θ, ← partition_block.Is.top (W := w.A.toadmissible_structure_entropy_decomposition_determinant) hB]
  have base_result_concludes_main_package : B.top w.A.toadmissible_structure_entropy_decomposition_determinant ⊞₂ B.tag_negate w.A.toadmissible_structure_entropy_decomposition_determinant = 0 := partition_block.top_relation B
  have hp : valid_params_probabilistic_independence_bounds (B.top w.A.toadmissible_structure_entropy_decomposition_determinant) (B.tag_negate w.A.toadmissible_structure_entropy_decomposition_determinant) v :=
    modular_pair_constructions.top_apply_eq (modular_pair_constructions.is_implies_measurable hB boolean_component_weight)
  have h1 := (valid_params_probabilistic_independence_bounds.scalar_multiple_compatibility base_result_concludes_main_package hp 0 θ).2
  rw [zero_add, normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3, normed_smul_metric_space.op_zero_right] at h1
  rw [h1]
  exact renaming_stabilizer_and_projections.projection_uniqueness (fixed_set_of_cocycle_nonempty_closed X).1 (fixed_set_of_cocycle_nonempty_closed X).2 boolean_component_weight (fun v _ => le_rfl) (norm_sq_eq_sq_norm _).ge

private theorem indep_pair_decomposition {φ : Γ → Θ} {ψ : Γ → tiling_type} (hinj : Function.Injective fun a => (φ a, ψ a))
    (X : product_finite_type → Γ) (hI : Indep (fun o => φ (X o)) (fun o => ψ (X o))) :
    kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => φ (X o)) ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => ψ (X o)) =
      kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X := by
  rw [← (indep_pair_map_add_and_orthogonal (W := w.A.toadmissible_structure_entropy_decomposition_determinant) hI).1]
  exact W_eq_of_mutual_equiv
    (fun ω ω' e => by
      show (φ (X ω), ψ (X ω)) = (φ (X ω'), ψ (X ω'))
      rw [e])
    (fun ω ω' e => hinj e)

theorem transform_Y_invariant_under_indep_decomp (ρ : ℝ≥0) {φ : Γ → Θ} {ψ : Γ → tiling_type} (hinj : Function.Injective fun a => (φ a, ψ a))
    (y : approximation_data_field_sieve_construction w Γ) (X : product_finite_type → Γ) (hX : uniform_random_variable X) (hI : Indep (fun o => φ (X o)) (fun o => ψ (X o)))
    {x x' : w.A.M.F} (hx : stabilizer_of_coloring (fun o => φ (X o)) x) (hx' : stabilizer_of_coloring (fun o => ψ (X o)) x') (hm : x.step_mean = 0)
    (hm' : x'.step_mean = 0) (hy : y.Y X = x ⊞₂ x') : (single_step ρ φ ψ y).Y X = y.Y X := by
  have one_point_weighted_sum_probabilistic_independence_bounds := hI.1
  have hZ' := hI.2.1
  have hF : stabilizer_of_coloring (fun o => φ (X o)) (ρ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => φ (X o)) :=
    (fixed_set_of_cocycle_nonempty_closed _).1.smul ρ _ (W_Z_satisfies_predicate one_point_weighted_sum_probabilistic_independence_bounds)
  have hF' : stabilizer_of_coloring (fun o => ψ (X o)) (ρ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => ψ (X o)) :=
    (fixed_set_of_cocycle_nonempty_closed _).1.smul ρ _ (W_Z_satisfies_predicate hZ')
  have isderm_implies_homogeneity : is_nonpositive_on_special_set (ρ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => φ (X o)) :=
    (zero_implies_vanishing_under_hypothesis w.A.prod (tow_mean_of_local_zero _ one_point_weighted_sum_probabilistic_independence_bounds)).smul ρ
  have hnx : is_nonpositive_on_special_set x := zero_implies_vanishing_under_hypothesis w.A.prod hm
  have nonpos_on_special_set_2 : is_nonpositive_on_special_set (x ⊞₂ ρ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => φ (X o)) :=
    zero_implies_vanishing_under_hypothesis w.A.prod (by rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, hm, isderm_implies_homogeneity.step_mean, add_zero])
  have quadratic_form_real_part_nonnegativity : is_nonpositive_on_special_set (0 : w.A.M.F) := zero_implies_vanishing_under_hypothesis w.A.prod zero_mean_is_zero
  have h_nonpos_shift : is_nonpositive_on_special_set ((x ⊞₂ ρ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => φ (X o)) ⊞₂ 0) := by
    rw [normed_smul_metric_space.op_zero_right]; exact nonpos_on_special_set_2
  have e1 := (pythagorean_indep_families hI hnx isderm_implies_homogeneity nonpos_on_special_set_2 hx hF hx' (fixed_set_of_cocycle_nonempty_closed _).1.zero).2.2
  simp only [normed_smul_metric_space.op_zero_right] at e1
  have e2 := (pythagorean_indep_families hI nonpos_on_special_set_2 quadratic_form_real_part_nonnegativity h_nonpos_shift ((fixed_set_of_cocycle_nonempty_closed _).1.box _ hx _ hF) (fixed_set_of_cocycle_nonempty_closed _).1.zero hx'
    hF').2.2
  simp only [normed_smul_metric_space.midpoint_zero_left, normed_smul_metric_space.op_zero_right] at e2
  have eval_rename_sum_inr_eq_aeval_map := (pythagorean_indep_families hI hnx isderm_implies_homogeneity nonpos_on_special_set_2 hx hF hx' hF').2.2
  have boolean_component_weight : stabilizer_of_coloring X (x ⊞₂ x') := by rw [← hy]; exact y.fix X hX
  show step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant ρ ((y.Y X ⊞₂ ρ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => φ (X o)) ⊞₂
    ρ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => ψ (X o)) = y.Y X
  rw [hy, e1, e2, ← eval_rename_sum_inr_eq_aeval_map, ← normed_smul_metric_space.smul_dist_add, indep_pair_decomposition hinj X hI]
  exact tower_transform_inverse ρ hX boolean_component_weight

theorem transform_Y_of_zero_element (ρ : ℝ≥0) (φ : Γ → Θ) (ψ : Γ → tiling_type) (hinj : Function.Injective fun a => (φ a, ψ a))
    (X : product_finite_type → Γ) (hX : uniform_random_variable X) (hI : Indep (fun o => φ (X o)) (fun o => ψ (X o))) :
    (single_step ρ φ ψ (zero_2 : approximation_data_field_sieve_construction w Γ)).Y X = 0 := by
  show step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant ρ (((0 : w.A.M.F) ⊞₂ ρ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => φ (X o)) ⊞₂
    ρ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => ψ (X o)) = 0
  rw [normed_smul_metric_space.midpoint_zero_left, ← normed_smul_metric_space.smul_dist_add, indep_pair_decomposition hinj X hI]
  have h := tower_transform_inverse ρ hX ((fixed_set_of_cocycle_nonempty_closed X).1.zero : stabilizer_of_coloring X (0 : w.A.M.F))
  rwa [normed_smul_metric_space.midpoint_zero_left] at h

theorem transform_Y_norm_bound (ρ : ℝ≥0) (φ : Γ → Θ) (ψ : Γ → tiling_type) (hinj : Function.Injective fun a => (φ a, ψ a))
    (y : approximation_data_field_sieve_construction w Γ) (X : product_finite_type → Γ) (hX : uniform_random_variable X) (hI : Indep (fun o => φ (X o)) (fun o => ψ (X o))) :
    norm_from_origin ((single_step ρ φ ψ y).Y X) ≤ norm_from_origin (y.Y X) := by
  set a := ρ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => φ (X o)
  set b := ρ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => ψ (X o)
  have hu : stabilizer_of_coloring X ((y.Y X ⊞₂ a) ⊞₂ b) := (perturbed_element_construction ρ ψ (perturbed_element_construction ρ φ y)).fix X hX
  have hu0 : stabilizer_of_coloring X (((0 : w.A.M.F) ⊞₂ a) ⊞₂ b) := (perturbed_element_construction ρ ψ (perturbed_element_construction ρ φ (zero_2 : approximation_data_field_sieve_construction w Γ))).fix X hX
  have h0 : step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant ρ (((0 : w.A.M.F) ⊞₂ a) ⊞₂ b) = 0 := transform_Y_of_zero_element ρ φ ψ hinj X hX hI
  have hl := flow_is_contraction (W := w.A.toadmissible_structure_entropy_decomposition_determinant) (hu.coloring_stabilizer_with_local_implies_exists_coloring_stabilizer hX.1) (hu0.coloring_stabilizer_with_local_implies_exists_coloring_stabilizer hX.1) ρ
  rw [h0] at hl
  have moller_column_decomposition := normed_smul_metric_space.op_lipschitz (y.Y X ⊞₂ a) b ((0 : w.A.M.F) ⊞₂ a) b
  have modular_difference_expression_derivative := normed_smul_metric_space.op_lipschitz (y.Y X) a 0 a
  rw [dist_self, add_zero] at moller_column_decomposition modular_difference_expression_derivative
  exact hl.trans (moller_column_decomposition.trans modular_difference_expression_derivative)

theorem transform_Y_smul_compat (ρ c : ℝ≥0) (hc : 0 < c) (φ : Γ → Θ) (ψ : Γ → tiling_type) (y : approximation_data_field_sieve_construction w Γ) (X : product_finite_type → Γ)
    (hX : uniform_random_variable X) : (single_step (c * ρ) φ ψ (y.smul c)).Y X = c • (single_step ρ φ ψ y).Y X := by
  show step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant (c * ρ) ((c • y.Y X ⊞₂ (c * ρ) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => φ (X o)) ⊞₂
      (c * ρ) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => ψ (X o)) =
    c • step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant ρ ((y.Y X ⊞₂ ρ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => φ (X o)) ⊞₂
      ρ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => ψ (X o))
  rw [mul_smul, mul_smul, ← normed_smul_metric_space.smul_dist_add, ← normed_smul_metric_space.smul_dist_add]
  exact tower_transform_smul hX ((perturbed_element_construction ρ ψ (perturbed_element_construction ρ φ y)).fix X hX) ρ c

end matrix_word_data

end spectral_character_approximation
