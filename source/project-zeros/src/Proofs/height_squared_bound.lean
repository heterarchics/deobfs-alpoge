module
public import Proofs.zmod_tuple_bijections
public import Proofs.shear_matrix_equidistribution
public import Proofs.norm_associativity_bounds
import Proofs.probabilistic_independence_bounds_5
import Proofs.convolution_measurable_entropy
import Proofs.probabilistic_independence_bounds_4
import Proofs.vojta_zmod_two_decomposition
import Proofs.equidistribution_independence
import Proofs.finset_sum_pair_ops
import Proofs.approximation_independence

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Filter.height_pairing_bound

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter spectral_character_approximation.matrix_word_data

theorem height_squared_bound {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {Γ : Type} [Fintype Γ] (y : approximation_data_field_sieve_construction w Γ) (X : product_finite_type → Γ) (hX : uniform_random_variable X) :
    norm_from_origin ((matrix_word_data.scale_tower 1 y).Y X) ^ 2 ≤ inner_product_form (y.Y X) ((matrix_word_data.scale_tower 1 y).Y X) := by
  show norm_from_origin (step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant 1 (y.Y X)) ^ 2 ≤ inner_product_form (y.Y X) (step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant 1 (y.Y X))
  have hfX : stabilizer_of_coloring X (y.Y X) := y.fix X hX
  obtain ⟨B, hB⟩ := convex_finset_sum_and_digit_independence.exists_basis_x hX
  have hfw : stabilizer_of_coloring X (step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant 1 (y.Y X)) := flow_preserves_measurability hX.1 hfX 1
  have periodic_implies : exists_coloring_stabilizer_probabilistic_independence_bounds_3 (step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant 1 (y.Y X)) := stabilizer_of_coloring.coloring_stabilizer_with_local_implies_exists_coloring_stabilizer hfw hX.1
  have hpc := projection_properties_probabilistic_independence_bounds_3 (fixed_set_of_cocycle_nonempty_closed X).1 (fixed_set_of_cocycle_nonempty_closed X).2 (y.Y X ⊞₂ (1 : ℝ≥0) • B.tag_negate w.A.toadmissible_structure_entropy_decomposition_determinant)
  have exists_lift_with_decomposition : inner_product_form (y.Y X ⊞₂ (1 : ℝ≥0) • B.tag_negate w.A.toadmissible_structure_entropy_decomposition_determinant) (step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant 1 (y.Y X)) =
      norm_from_origin (step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant 1 (y.Y X)) ^ 2 := by
    rw [eq_G_minus hB hfX 1]
    exact hpc.2.1
  have base_result_concludes_main_package : B.tag_negate w.A.toadmissible_structure_entropy_decomposition_determinant ⊞₂ B.top w.A.toadmissible_structure_entropy_decomposition_determinant = 0 := by
    rw [op_commutativity]
    exact partition_block.top_relation B
  have hp : valid_params_probabilistic_independence_bounds (B.tag_negate w.A.toadmissible_structure_entropy_decomposition_determinant) (B.top w.A.toadmissible_structure_entropy_decomposition_determinant) (y.Y X) := by
    have h := modular_pair_constructions.top_apply_eq (W := w.A.toadmissible_structure_entropy_decomposition_determinant) (modular_pair_constructions.is_implies_measurable hB hfX)
    show _ + _ = 0
    exact (add_comm _ _).trans h
  have hsplit := (valid_params_probabilistic_independence_bounds.scalar_multiple_compatibility base_result_concludes_main_package hp 0 1).2
  rw [zero_add, normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3, normed_smul_metric_space.op_zero_right] at hsplit
  have h_nonneg_56 : 0 ≤ inner_product_form (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X) (step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant 1 (y.Y X)) := by
    haveI : Nonempty Γ := ⟨X (Classical.arbitrary product_finite_type)⟩
    haveI : NeZero (Fintype.card Γ) := ⟨Fintype.card_ne_zero⟩
    let e : Γ ≃ Fin (Fintype.card Γ) := Fintype.equivFin Γ
    have hX' : uniform_random_variable (e ∘ X) := uniform_random_variable.comp hX (probabilistic_independence_bounds.equiv_is_valid e)
    have hF : kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X = kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (e ∘ X) :=
      W_eq_of_mutual_equiv (fun ω ω' h => e.injective h) (fun ω ω' h => by simp only [Function.comp_apply, h])
    rw [hF]
    exact nonneg_pairing_probabilistic_independence_bounds_3 constant_map_is_equimeasurable le_constant_map hX' periodic_implies
  have hb := additive_pairing (step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant 1 (y.Y X)) (y.Y X ⊞₂ (1 : ℝ≥0) • B.tag_negate w.A.toadmissible_structure_entropy_decomposition_determinant)
    ((1 : ℝ≥0) • B.top w.A.toadmissible_structure_entropy_decomposition_determinant)
  rw [hsplit, inner_symm_normed_cone_structure _ (y.Y X ⊞₂ (1 : ℝ≥0) • B.tag_negate w.A.toadmissible_structure_entropy_decomposition_determinant), exists_lift_with_decomposition,
    inner_symm_normed_cone_structure _ ((1 : ℝ≥0) • B.top w.A.toadmissible_structure_entropy_decomposition_determinant), inner_smul_left_nnreal, partition_block.Is.top (W := w.A.toadmissible_structure_entropy_decomposition_determinant) hB,
    inner_symm_normed_cone_structure _ (y.Y X)] at hb
  nlinarith [mul_nonneg (1 : ℝ≥0).coe_nonneg h_nonneg_56]

end spectral_character_approximation.Filter.height_pairing_bound
