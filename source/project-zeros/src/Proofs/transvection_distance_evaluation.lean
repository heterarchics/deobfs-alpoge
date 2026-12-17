module
public import Proofs.abel_summation_truncation
public import Proofs.cone_measure_telescoping
public import Proofs.binomial_triangular_matrix
public import Proofs.good_matrix_transvection
public import Mathlib.LinearAlgebra.Matrix.Transvection

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.cone_evaluation_bounds.entropy_bilinear_form_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space Matrix spectral_character_approximation.witt_vector_p_adic_framework spectral_character_approximation.cone_evaluation_bounds

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} {ξ : encoding_function_type W (m + 1)} {Z : Fin (r + 1) → product_finite_type → ZMod (p ^ (m + 1))}
  {c : Fin (r + 1) → ℕ → ℝ≥0}

private theorem transvection_mul_matrix {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ι) (s : R) (w : Matrix ι ι R) :
    transvection a b s * w = w.updateRow a (w a + s • w b) := by
  ext k l
  by_cases hk : k = a
  · subst hk
    simp [Matrix.updateRow_self, Matrix.transvection_mul_apply_same]
  · rw [Matrix.updateRow_ne hk]
    exact Matrix.transvection_mul_apply_of_ne (i := a) (j := b) k l hk s w

private theorem extract_sequence_from_matrix {n : ℕ} {d : Fin (r + 1) → ℕ → ℝ≥0} (hd : antitone_finitely_supported n d) (i : Fin (r + 1)) (j : ℕ) :
    entropy_decomposition_determinant.measure_minkowski_constructions.tag_of (fun k : Fin n => core_morphism_map n d (i, k)) j = d i j := by
  rw [← filtered_sum_equals_coefficient hd i j, Finset.sum_filter]
  rfl

private theorem xi_evaluation_independence (hξ : full_level_property S U lam m ξ) {d : Fin (r + 1) → ℕ → ℝ≥0}
    (hd : antitone_finitely_supported (m + 1) d) (hrd : ∀ (i : Fin r) (j : ℕ), d i.castSucc j ≤ d i.succ j)
    (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable fun ω α => Z α ω) (x : witt_vector_over_Zp p) :
    ξ Z 1 (core_morphism_map (m + 1) d) = ξ Z (binomial_lower_triangular_matrix r x) (core_morphism_map (m + 1) d) := by
  have hQ := induction_principle_cone_evaluation_bounds_3 r
    (fun M : Matrix (Fin (r + 1)) (Fin (r + 1)) (witt_vector_over_Zp p) =>
      IsUnit M.det → ξ Z (M * binomial_lower_triangular_matrix r x) (core_morphism_map (m + 1) d) = ξ Z (binomial_lower_triangular_matrix r x) (core_morphism_map (m + 1) d))
    (fun _ => by rw [Matrix.one_mul])
    (fun M i s ih det_bound_divisibility => by
      have kernel_nonzero_2 : i.castSucc ≠ i.succ := (Fin.castSucc_lt_succ (i := i)).ne
      have level_dvd_m : IsUnit M.det := by
        rwa [Matrix.det_mul, Matrix.det_transvection_of_ne _ _ kernel_nonzero_2, one_mul] at det_bound_divisibility
      have hfr : matrix_linear_independent (M * binomial_lower_triangular_matrix r x) :=
        spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals.witt_vector_teichmuller_main_properties.diagonal_matrix_scalar_property.unit_det_implies
          (by rw [Matrix.det_mul, elementary_matrix_det_eq_one, mul_one]; exact level_dvd_m)
      have hs := hξ.2.rel_update Z (M * binomial_lower_triangular_matrix r x) (core_morphism_map (m + 1) d) i.castSucc i.succ 0 s kernel_nonzero_2 one_point_weighted_sum_probabilistic_independence_bounds hfr
        (fun j => by rw [Nat.add_zero, extract_sequence_from_matrix hd, extract_sequence_from_matrix hd]; exact hrd i j)
      rw [pow_zero, one_mul] at hs
      rw [Matrix.mul_assoc, transvection_mul_matrix]
      exact hs.trans (ih level_dvd_m)) (-x)
  have h := hQ (by rw [elementary_matrix_det_eq_one]; exact isUnit_one)
  rw [multiplicative_cone_evaluation_bounds_3, neg_add_cancel, at_zero_is_one] at h
  exact h

private theorem distance_evaluation_identity_open (hU : IsOpen U) (hUI : U ⊆ open_interval_one_to_p p) (ok : valid_encoding_structure_conditional_midpoint_protocol p (combined_subspace U) lam)
    (hξ : full_level_property S U lam m ξ) (hc : antitone_finitely_supported (m + 1) c) {y : Fin (r + 1) → ℕ → ℝ≥0}
    (hy : antitone_finitely_supported (m + 1) y) (hyf : ∀ (i : Fin r) (j : ℕ), y i.succ j ≤ y i.castSucc j)
    (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable fun ω α => Z α ω) (x : witt_vector_over_Zp p) :
    inner_product_form (cone_reversed_coefficients S (m + 1) (scalar_multiple_of_set_sequence y U) (fun ω α => Z α ω)) (ξ Z (binomial_lower_triangular_matrix r x) (core_morphism_map (m + 1) c)) =
      cone_pairing_sum_reversed p (m + 1) (scalar_multiple_of_set_sequence y U) (scalar_multiple_of_set_sequence c U) := by
  classical
  have hyr : antitone_finitely_supported (m + 1) (y ∘ Fin.rev) := ⟨fun i => hy.1 _, fun i j hj => hy.2 _ j hj⟩
  have h_r_le_r_prime : ∀ (i : Fin r) (j : ℕ), (y ∘ Fin.rev) i.castSucc j ≤ (y ∘ Fin.rev) i.succ j := by
    intro i j
    simp only [Function.comp_apply, Fin.rev_castSucc, Fin.rev_succ]
    exact hyf (Fin.rev i) j
  have existence_special_eigenvector : cone_reversed_coefficients S (m + 1) (scalar_multiple_of_set_sequence y U) (fun ω α => Z α ω) = ξ Z (binomial_lower_triangular_matrix r x) (core_morphism_map (m + 1) (y ∘ Fin.rev)) := by
    change additive_combinatorics_sieve.Cone.cone_module_from_family S (m + 1) (scalar_multiple_of_set_sequence (y ∘ Fin.rev) U) (fun ω α => Z α ω) = _
    rw [cone_equality_with_scaled_measure S hyr hU hUI one_point_weighted_sum_probabilistic_independence_bounds, ← hξ.2.base Z _ one_point_weighted_sum_probabilistic_independence_bounds]
    exact xi_evaluation_independence S hξ hyr h_r_le_r_prime one_point_weighted_sum_probabilistic_independence_bounds x
  rw [existence_special_eigenvector, inner_product_xi_same_x S hU hUI ok hξ hyr hc one_point_weighted_sum_probabilistic_independence_bounds x]
  unfold cone_pairing_sum_reversed cone_pairing_sum
  have h := Equiv.sum_comp Fin.revPerm fun i => additive_combinatorics_sieve.Cone.cross_sum_p_adic p (m + 1) (scalar_multiple_of_set_sequence y U i) (scalar_multiple_of_set_sequence c U (Fin.rev i))
  simp only [Fin.revPerm_apply, Fin.rev_rev] at h
  exact h

theorem distance_evaluation_identity_full (hU : IsOpen U) (hUI : U ⊆ open_interval_one_to_p p) (ok : valid_encoding_structure_conditional_midpoint_protocol p (combined_subspace U) lam)
    (hξ : full_level_property S U lam m ξ) (hc : antitone_finitely_supported (m + 1) c) (hfc : modulus_growth_condition_sieve_constructions p (scalar_multiple_of_set_sequence c U)) {y : Fin (r + 1) → ℕ → ℝ≥0}
    (hy : antitone_finitely_supported (m + 1) y) (hfy : modulus_growth_condition_sieve_constructions p (scalar_multiple_of_set_sequence y U)) (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable fun ω α => Z α ω) (x : witt_vector_over_Zp p) :
    inner_product_form (cone_reversed_coefficients S (m + 1) (scalar_multiple_of_set_sequence y U) (fun ω α => Z α ω)) (ξ Z (binomial_lower_triangular_matrix r x) (core_morphism_map (m + 1) c)) =
      cone_pairing_sum_reversed p (m + 1) (scalar_multiple_of_set_sequence y U) (scalar_multiple_of_set_sequence c U) := by
  by_cases hg : ∃ μ ∈ open_interval_one_to_p p, entropy_decomposition_determinant.module_map_teichmuller.combined_subspace U μ ≠ 0
  · obtain ⟨μ, hμ, h_disjoint_mem⟩ := hg
    refine distance_evaluation_identity_open S hU hUI ok hξ hc hy (fun i j => ?_) one_point_weighted_sum_probabilistic_independence_bounds x
    have h := hfy i j μ hμ
    simp only [scalar_multiple_of_set_sequence, Pi.smul_apply, smul_eq_mul] at h
    exact le_of_mul_le_mul_right h (pos_iff_ne_zero.2 h_disjoint_mem)
  · push_neg at hg
    have h_length_bound : entropy_decomposition_determinant.module_map_teichmuller.combined_subspace U = 0 := by
      funext μ
      by_cases hμU : μ ∈ U
      · exact hg μ (hUI hμU)
      · simp [entropy_decomposition_determinant.module_map_teichmuller.combined_subspace, Set.indicator_of_notMem hμU]
    have hy0 : scalar_multiple_of_set_sequence y U = scalar_multiple_of_set_sequence (0 : Fin (r + 1) → ℕ → ℝ≥0) U := by
      funext i j
      simp [scalar_multiple_of_set_sequence, h_length_bound]
    rw [hy0]
    exact distance_evaluation_identity_open S hU hUI ok hξ hc ⟨fun _ _ _ _ => le_rfl, fun _ _ _ => rfl⟩
      (fun _ _ => le_rfl) one_point_weighted_sum_probabilistic_independence_bounds x

end spectral_character_approximation.cone_evaluation_bounds.entropy_bilinear_form_bounds
