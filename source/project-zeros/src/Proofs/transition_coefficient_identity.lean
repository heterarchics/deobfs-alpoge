module
public import Proofs.roots_of_unity_algebraic_integer
public import Proofs.cone_eval_mod_p
public import Proofs.det_truncation_invariance
public import Proofs.cone_measure_telescoping
public import Proofs.witt_vector_frobenius
public import Proofs.witt_vector_unit_product
public import Proofs.binomial_triangular_matrix
public import Proofs.teichmuller_rep_linear_map
public import Proofs.zmod_coeff_map_surjective

@[expose] public section

open MeasureTheory Filter
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.cone_evaluation_bounds.filtration_basis_expansion
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space Matrix spectral_character_approximation.witt_vector_p_adic_framework spectral_character_approximation.cone_evaluation_bounds

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} {X : equivariant_zeta_structure m Ω (inner_product_module_map_teichmuller p (combined_subspace U) (combined_subspace U))}
  {φ : Ω.tomatroid_structure_entropy_decomposition_determinant_4.Hom W.M.tomatroid_structure_entropy_decomposition_determinant_4} (hφ : finite_strict_complete_distance.preserves_length φ)

theorem transition_coefficient_identity (hU : IsOpen U) (hUI : U ⊆ open_interval_one_to_p p) {ξ : encoding_function_type W (m + 1)}
    (hξ : full_level_property S U lam m ξ) {c : Fin (r + 1) → ℕ → ℝ≥0} (hc : antitone_finitely_supported (m + 1) c) :
    cone_with_integer_shift S (m + 1) (scalar_multiple_of_set_sequence c U) (fun ω α => teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds (α : ℕ) : finsupp_zmod_p_pow p m) ω) 1 = ξ (fun l : Fin (r + 1) => teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds (l : ℕ) : finsupp_zmod_p_pow p m)) (binomial_lower_triangular_matrix r (1 : witt_vector_over_Zp p)) (core_morphism_map (m + 1) c) := by
  have one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable fun ω (l : Fin (r + 1)) => teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds (l : ℕ) : finsupp_zmod_p_pow p m) ω := by
    have h := measurable_split_coordinates (p := p) (ι := ι) (1 : transfer_structure_congruence p m) (r + 1)
    have e : (fun ω (l : Fin (r + 1)) => teichmuller_rep_eval ι (probabilistic_independence_bounds.no_bad_pair_up_to_r (1 : transfer_structure_congruence p m) l) ω) =
        fun ω (l : Fin (r + 1)) => teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds (l : ℕ) : finsupp_zmod_p_pow p m) ω := by
      funext ω l
      rw [scaled_grid_lattice.identity_coeff_at_index]
    rwa [e] at h
  have existence_special_eigenvector : ∀ (α : Fin (r + 1)) (ω : product_finite_type),
      binomial_power_matrix ((1 : ℤ) : ZMod (p ^ (m + 1))) (fun l : Fin (r + 1) => teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds (l : ℕ) : finsupp_zmod_p_pow p m) ω) α =
        ∑ β, ((binomial_lower_triangular_matrix r (1 : ℤ) α β : ℤ) : ZMod (p ^ (m + 1))) * teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds (β : ℕ) : finsupp_zmod_p_pow p m) ω := by
    intro α ω
    simp [binomial_power_matrix, binomial_lower_triangular_matrix, Matrix.mulVec, dotProduct]
  have hE := finsupp_weight_graded_submodule.elementary_map_preserves_property one_point_weighted_sum_probabilistic_independence_bounds ((1 : ℤ) : ZMod (p ^ (m + 1)))
  have h_k_exists_2 : uniform_random_variable fun ω (α : Fin (r + 1)) =>
      ∑ β, ((binomial_lower_triangular_matrix r (1 : ℤ) α β : ℤ) : ZMod (p ^ (m + 1))) * teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds (β : ℕ) : finsupp_zmod_p_pow p m) ω := by
    convert hE using 1
    funext ω α
    exact (existence_special_eigenvector α ω).symm
  have hframe : matrix_linear_independent (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (witt_vector_over_Zp p)) := by
    have e : (fun (α l : Fin (r + 1)) => ((1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (witt_vector_over_Zp p)) α l).coeff 0) =
        fun α => Pi.basisFun (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) (Fin (r + 1)) α := by
      funext α l
      rw [Pi.basisFun_apply, Matrix.one_apply, Pi.single_apply]
      by_cases h : α = l
      · subst h
        simp
      · simp [h, Ne.symm h]
    unfold matrix_linear_independent
    rw [e]
    exact (Pi.basisFun (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) (Fin (r + 1))).linearIndependent
  have h_matrix_def_2 : (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (witt_vector_over_Zp p)) * (binomial_lower_triangular_matrix r (1 : ℤ)).map (Int.cast : ℤ → witt_vector_over_Zp p) =
      binomial_lower_triangular_matrix r (1 : witt_vector_over_Zp p) := by
    rw [Matrix.one_mul]
    ext i l
    simp [binomial_lower_triangular_matrix, Matrix.map_apply]
  have pullback_pos_def_instance := hξ.2.pull (fun l : Fin (r + 1) => teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds (l : ℕ) : finsupp_zmod_p_pow p m)) (binomial_lower_triangular_matrix r (1 : ℤ))
    (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (witt_vector_over_Zp p)) (core_morphism_map (m + 1) c) one_point_weighted_sum_probabilistic_independence_bounds h_k_exists_2 hframe
  unfold cone_with_integer_shift
  rw [cone_equality_with_scaled_measure S hc hU hUI hE,
    ← hξ.2.base (fun (α : Fin (r + 1)) ω => binomial_power_matrix ((1 : ℤ) : ZMod (p ^ (m + 1)))
      (fun l : Fin (r + 1) => teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds (l : ℕ) : finsupp_zmod_p_pow p m) ω) α) (core_morphism_map (m + 1) c) hE,
    ← h_matrix_def_2]
  refine (congrArg (fun E : Fin (r + 1) → product_finite_type → ZMod (p ^ (m + 1)) => ξ E 1 (core_morphism_map (m + 1) c))
    (funext fun α => funext fun ω => existence_special_eigenvector α ω)).trans ?_
  convert pullback_pos_def_instance using 1

end spectral_character_approximation.cone_evaluation_bounds.filtration_basis_expansion
