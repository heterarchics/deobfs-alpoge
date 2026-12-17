module

public import Proofs.witt_vector_modular_forms
public import Proofs.gauge_function_additivity
public import Proofs.det_truncation_invariance
public import Proofs.taylor_shift_binomial_matrix

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.cone_evaluation_bounds.entropy_bilinear_form_bounds.compatible_weight_decomposition.sieve_convolution_identities
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space entropy_decomposition_determinant.matrix_step_filtration_foundations Matrix spectral_character_approximation.witt_vector_p_adic_framework spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.cone_evaluation_bounds.witt_vector_modular_form_construction

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} {X : equivariant_zeta_structure m Ω (inner_product_module_map_teichmuller p (combined_subspace U) (combined_subspace U))}
  {φ : Ω.tomatroid_structure_entropy_decomposition_determinant_4.Hom W.M.tomatroid_structure_entropy_decomposition_determinant_4} (hφ : finite_strict_complete_distance.preserves_length φ)

namespace teichmuller_cone_admissibility

theorem teichmuller_map_is_measurable : uniform_random_variable (fun ω α => lift_to_zmod_power (p := p) (m := m) ι r α ω) := by
  have h := measurable_split_coordinates (p := p) (m := m) (ι := ι) (1 : transfer_structure_congruence p m) (r + 1)
  simpa [lift_to_zmod_power, probabilistic_independence_bounds.no_bad_pair_up_to_r] using h

theorem cone_scaled_eq_matrix_transform (k : Fin (r + 1) → ℕ) (n : ℕ) (U : Set ℝ) :
    (fun i => k i • additive_combinatorics_sieve.Cone.truncate_at_j n (combined_subspace U)) =
      scalar_multiple_of_set_sequence (fun i j => if j < n then (k i : ℝ≥0) else 0) U := by
  funext i j μ
  simp only [scalar_multiple_of_set_sequence, additive_combinatorics_sieve.Cone.truncate_at_j, Pi.smul_apply]
  split_ifs <;> simp [nsmul_eq_mul]

theorem matrix_transform_is_admissible (k : Fin (r + 1) → ℕ) (n : ℕ) :
    antitone_finitely_supported n (fun i j => if j < n then (k i : ℝ≥0) else 0) := by
  refine ⟨fun i a b hab => ?_, fun i j hj => by simp [not_lt.2 hj]⟩
  by_cases hb : b < n
  · have ha : a < n := lt_of_le_of_lt hab hb
    simp [ha, hb]
  · simp [hb]

theorem scaled_cone_meets_property (k : Fin (r + 1) → ℕ) (n : ℕ) (hU : MeasurableSet U) (hUI : U ⊆ open_interval_one_to_p p) :
    all_satisfy_predicate n (fun i => k i • additive_combinatorics_sieve.Cone.truncate_at_j n (combined_subspace U)) := by
  rw [cone_scaled_eq_matrix_transform k n U]
  exact binomial_matrix_interpolation_properties.single_term_is_good (matrix_transform_is_admissible _ _) hU hUI

theorem sum_function_rev_decomposition (y : Fin (r + 1) → ℕ → ℝ≥0) (n : ℕ) (U : Set ℝ) :
    scalar_multiple_of_set_sequence y U + decreasing_scalar_cone_sequence r n (combined_subspace U) ∘ Fin.rev = scalar_multiple_of_set_sequence (fun i j => y i j + if j < n then ((i : ℕ) : ℝ≥0) else 0) U := by
  funext i j μ
  have e : r - ((Fin.rev i : Fin (r + 1)) : ℕ) = (i : ℕ) := by
    rw [Fin.val_rev]
    have := i.isLt
    omega
  simp only [scalar_multiple_of_set_sequence, decreasing_scalar_cone_sequence, Pi.add_apply, Function.comp_apply, Pi.smul_apply, additive_combinatorics_sieve.Cone.truncate_at_j, e]
  split_ifs <;> simp [add_smul, nsmul_eq_mul, smul_eq_mul, add_mul]

theorem preserves_condition_under_index_addition {y : Fin (r + 1) → ℕ → ℝ≥0} {n : ℕ} (hy : antitone_finitely_supported n y) :
    antitone_finitely_supported n (fun i j => y i j + if j < n then ((i : ℕ) : ℝ≥0) else 0) := by
  refine ⟨fun i a b hab => add_le_add (hy.1 i hab) ?_, fun i j hj => by simp [hy.2 i j hj, not_lt.2 hj]⟩
  by_cases hb : b < n
  · simp [lt_of_le_of_lt hab hb, hb]
  · simp [hb]

theorem condition_implies_teichmuller_cone_admissibility {y : Fin (r + 1) → ℕ → ℝ≥0} {n : ℕ} (hy : antitone_finitely_supported n y) (hgy : approximate_nondecreasing p (combined_subspace U) (scalar_multiple_of_set_sequence y U)) :
    nonincreasing_in_index p (scalar_multiple_of_set_sequence (fun i j => y i j + if j < n then ((i : ℕ) : ℝ≥0) else 0) U) := by
  intro i j μ hμ
  have h := hgy i j μ hμ
  simp only [scalar_multiple_of_set_sequence, Pi.smul_apply, smul_eq_mul] at h ⊢
  by_cases hj : j < n
  · simp only [hj, if_true, Fin.val_succ, Fin.coe_castSucc, Nat.cast_add, Nat.cast_one]
    calc (y i.castSucc j + ((i : ℕ) : ℝ≥0)) * combined_subspace U μ
          = y i.castSucc j * combined_subspace U μ + ((i : ℕ) : ℝ≥0) * combined_subspace U μ := by ring
      _ ≤ (y i.succ j * combined_subspace U μ + combined_subspace U μ) + ((i : ℕ) : ℝ≥0) * combined_subspace U μ := by gcongr
      _ = (y i.succ j + (((i : ℕ) : ℝ≥0) + 1)) * combined_subspace U μ := by ring
  · have h1 := hy.2 i.castSucc j (not_lt.1 hj)
    have h2 := hy.2 i.succ j (not_lt.1 hj)
    simp [hj, h1, h2]

end teichmuller_cone_admissibility

theorem convolution_identity_open_subset (hU : IsOpen U) (hUI : U ⊆ open_interval_one_to_p p) {y : Fin (r + 1) → ℕ → ℝ≥0} (hy : antitone_finitely_supported (m + 1) y)
    (hfy : modulus_growth_condition_sieve_constructions p (scalar_multiple_of_set_sequence y U)) (hgy : approximate_nondecreasing p (combined_subspace U) (scalar_multiple_of_set_sequence y U)) :
    cone_reversed_coefficients S (m + 1) (scalar_multiple_of_set_sequence y U) (fun ω α => lift_to_zmod_power (m := m) ι r α ω) ⊞₂
        cone_with_integer_shift S (m + 1) (decreasing_scalar_cone_sequence r (m + 1) (combined_subspace U)) (fun ω α => lift_to_zmod_power (m := m) ι r α ω) 0 =
      cone_with_integer_shift S (m + 1) (scalar_multiple_of_set_sequence y U) (fun ω α => lift_to_zmod_power (m := m) ι r α ω) 1 ⊞₂
        cone_with_integer_shift S (m + 1) (decreasing_scalar_cone_sequence r (m + 1) (combined_subspace U)) (fun ω α => lift_to_zmod_power (m := m) ι r α ω) 0 := by
  classical
  set Z : product_finite_type → Fin (r + 1) → ZMod (p ^ (m + 1)) := fun ω α => lift_to_zmod_power (m := m) ι r α ω with z_def_4
  have one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z := teichmuller_cone_admissibility.teichmuller_map_is_measurable ι
  have h_chi_mul : MeasurableSet U := hU.measurableSet
  have h_t_eq_s : all_satisfy_predicate (m + 1) (scalar_multiple_of_set_sequence y U) := binomial_matrix_interpolation_properties.single_term_is_good hy h_chi_mul hUI
  have hUT : all_satisfy_predicate (m + 1) (decreasing_scalar_cone_sequence r (m + 1) (combined_subspace U)) :=
    teichmuller_cone_admissibility.scaled_cone_meets_property (fun i : Fin (r + 1) => r - (i : ℕ)) (m + 1) h_chi_mul hUI
  have hfU : modulus_growth_condition_sieve_constructions p (decreasing_scalar_cone_sequence r (m + 1) (combined_subspace U)) := by
    intro i j μ _
    simp only [decreasing_scalar_cone_sequence, Pi.smul_apply, Fin.val_succ, Fin.coe_castSucc]
    exact nsmul_le_nsmul_left zero_le (Nat.sub_le_sub_left (Nat.le_succ _) r)
  have h_all_satisfy_4 : all_satisfy_predicate (m + 1) (decreasing_scalar_cone_sequence r (m + 1) (combined_subspace U) ∘ Fin.rev) := fun i => hUT (Fin.rev i)
  have h_all_satisfy_6 : all_satisfy_predicate (m + 1) (scalar_multiple_of_set_sequence y U ∘ Fin.rev) := fun i => h_t_eq_s (Fin.rev i)
  have rank_composition_eq := teichmuller_cone_admissibility.sum_function_rev_decomposition y (m + 1) U
  have h_t_upper := binomial_matrix_interpolation_properties.single_term_is_good (teichmuller_cone_admissibility.preserves_condition_under_index_addition hy) h_chi_mul hUI
  have computable_bound_existence_established : nonincreasing_in_index p _ := teichmuller_cone_admissibility.condition_implies_teichmuller_cone_admissibility hy hgy
  obtain ⟨C, T₁, T₂, hC, h1, h2, hT₁, w_hu1_result, hT₂, h_result_11⟩ :=
    taylor_shift_and_binomial_product.taylor_matrix_common_factorization (R := ZMod (p ^ (m + 1))) r 0 1 (by rw [zero_sub]; exact isUnit_one.neg)
  have h_param_14 : uniform_random_variable fun ω => C *ᵥ Z ω := finsupp_weight_graded_submodule.unit_matrix_preserves_nonvanishing one_point_weighted_sum_probabilistic_independence_bounds hC
  have h_rev_composition : (fun ω => Z ω ∘ Fin.rev) = fun ω => T₂ *ᵥ (C *ᵥ Z ω) := by
    funext ω
    rw [Matrix.mulVec_mulVec, ← h2, at_zero_is_one]
    funext i
    simp [Matrix.mulVec, dotProduct, Matrix.submatrix, Matrix.one_apply]
  have kronecker_delta_ge_one : (fun ω => binomial_power_matrix ((1 : ℤ) : ZMod (p ^ (m + 1))) (Z ω)) = fun ω => T₁ *ᵥ (C *ᵥ Z ω) := by
    funext ω
    rw [Matrix.mulVec_mulVec, ← h1]
    simp [binomial_power_matrix]
  have zero_in_roots : (fun ω => binomial_power_matrix ((0 : ℤ) : ZMod (p ^ (m + 1))) (Z ω)) = Z := by
    funext ω
    simp [binomial_power_matrix, at_zero_is_one]
  have hL : cone_reversed_coefficients S (m + 1) (scalar_multiple_of_set_sequence y U) Z ⊞₂ cone_with_integer_shift S (m + 1) (decreasing_scalar_cone_sequence r (m + 1) (combined_subspace U)) Z 0 =
      additive_combinatorics_sieve.Cone.cone_module_from_family S (m + 1) (scalar_multiple_of_set_sequence (fun i j => y i j + if j < m + 1 then ((i : ℕ) : ℝ≥0) else 0) U)
        (fun ω => C *ᵥ Z ω) := by
    unfold cone_reversed_coefficients cone_with_integer_shift
    rw [zero_in_roots, finsupp_weight_graded_submodule.cone_reindex_invariance (S := S) h_all_satisfy_6 one_point_weighted_sum_probabilistic_independence_bounds, finsupp_weight_graded_submodule.cone_reindex_invariance (S := S) hUT one_point_weighted_sum_probabilistic_independence_bounds,
      show (scalar_multiple_of_set_sequence y U ∘ Fin.rev) ∘ Fin.rev = scalar_multiple_of_set_sequence y U by funext i; simp,
      ← additive_combinatorics_sieve.Cone.additive_rational_approximation_construction (S := S) h_t_eq_s h_all_satisfy_4 (finsupp_weight_graded_submodule.reverse_preserves_nonvanishing one_point_weighted_sum_probabilistic_independence_bounds), rank_composition_eq, h_rev_composition]
    exact block_triangular_id_preserves_cone_count (S := S) h_t_upper computable_bound_existence_established hT₂ h_result_11 h_param_14
  have hR : cone_with_integer_shift S (m + 1) (scalar_multiple_of_set_sequence y U) Z 1 ⊞₂ cone_with_integer_shift S (m + 1) (decreasing_scalar_cone_sequence r (m + 1) (combined_subspace U)) Z 0 =
      additive_combinatorics_sieve.Cone.cone_module_from_family S (m + 1) (scalar_multiple_of_set_sequence (fun i j => y i j + if j < m + 1 then ((i : ℕ) : ℝ≥0) else 0) U)
        (fun ω => C *ᵥ Z ω) := by
    unfold cone_with_integer_shift
    rw [zero_in_roots, finsupp_weight_graded_submodule.cone_reindex_invariance (S := S) hUT one_point_weighted_sum_probabilistic_independence_bounds, h_rev_composition,
      block_triangular_id_preserves_cone_count (S := S) h_all_satisfy_4 (finsupp_weight_graded_submodule.reverse_preserves_property hfU) hT₂ h_result_11 h_param_14, kronecker_delta_ge_one,
      block_triangular_unit_preserves_cone_count (S := S) h_t_eq_s hfy hT₁ w_hu1_result h_param_14, ← additive_combinatorics_sieve.Cone.additive_rational_approximation_construction (S := S) h_t_eq_s h_all_satisfy_4 h_param_14, rank_composition_eq]
  rw [hL, hR]

end spectral_character_approximation.cone_evaluation_bounds.entropy_bilinear_form_bounds.compatible_weight_decomposition.sieve_convolution_identities
