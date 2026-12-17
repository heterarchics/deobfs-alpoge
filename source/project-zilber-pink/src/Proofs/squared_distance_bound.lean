module
public import Proofs.conditional_expectation_bounds
public import Proofs.perturbation_eval_bound
public import Proofs.convolution_bound_estimate
public import Proofs.boxsum_distance_bound

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve.Cone additive_combinatorics_sieve.sequence_construction_and_weighted_identities additive_combinatorics_sieve.measurable_bounded_integrals

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} {automorphic_data_structure_automorphic_equivariance_bounds : zeta_measure_structure D} {n : ℕ}
  {convolution_arg_2 convolution_arg : saturation_set → ZMod (p ^ n)} {t lam e S : ℝ} {k i₀ : ℕ} {om : ℕ → ℝ → ℝ≥0} {I₀ : Finset pair_index_type_entropy_decomposition_determinant}
  {G : Subgroup equiv_relabeling_as_monodromy_matrix} [Fintype G] {Y N' H' : ℕ} {ε₁ δ' δ M η h_complexity_nn ζ : ℝ}

theorem scaled_dist_squared_upper_bound (F : sieve_hypotheses_structure automorphic_data_structure_automorphic_equivariance_bounds n convolution_arg_2 convolution_arg t lam e S k i₀ om I₀ G Y N' H' ε₁ δ' δ M η h_complexity_nn ζ)
    (x : Fin k → (Bool × Fin H') × G) (hx : injective_classification_in_set (character_evaluation_onepoint p Y H' G) (complement_set_one_point p H' k) x) :
    dist (lam.toNNReal⁻¹ • (weighted_sum_from_classification p (character_evaluation_onepoint p Y H' G) (combined_measure_element automorphic_data_structure_automorphic_equivariance_bounds n om convolution_arg_2 convolution_arg t e Y N' H' I₀ G) x).box_sum_over_finite_set
        ((0 : positive_valuation_set p) : OnePoint (positive_valuation_set p))) (mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (composition_measurable_bounded_integrals t lam e om) convolution_arg_2 ⊞₂ mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (base_error_term e om) convolution_arg) ^ 2 ≤
      2 * lam⁻¹ ^ 2 * (p_adic_norm_formula (weighted_sum_from_classification p (character_evaluation_onepoint p Y H' G) (combined_measure_element automorphic_data_structure_automorphic_equivariance_bounds n om convolution_arg_2 convolution_arg t e Y N' H' I₀ G) x) ^ 2 -
        lam ^ 2 * (inner_product_of_Z_up p n (composition_measurable_bounded_integrals t lam e om) (composition_measurable_bounded_integrals t lam e om) + inner_product_of_Z_up p n (base_error_term e om) (base_error_term e om))) +
      1440 * M ^ 4 * (η + ε₁) := by
  classical
  obtain ⟨hinj, -⟩ := hx
  have k_at_least_three := F.k_at_least_three
  let c : Fin k → OnePoint (ZMod p) := fun j => (((indexing_map_density_and_fiber_bounds.negated_fin_embedding Y H' (x j).1 : ℤ) : ZMod p) : OnePoint (ZMod p))
  have hc : ∀ j, character_evaluation_onepoint p Y H' G (x j) = proportional_entries_from (K := positive_valuation_set p) p (c j) := fun j => rfl
  have c_injective : Function.Injective c := fun i j h => hinj (by simp only [Function.comp, hc, h])
  let N : Finset (OnePoint (ZMod p)) := Finset.univ.image c
  let jx : OnePoint (ZMod p) → Fin k := fun u => if h : ∃ j, c j = u then h.choose else ⟨0, by omega⟩
  have j_eq_x : ∀ j, jx (c j) = j := fun j => by
    have h : ∃ j', c j' = c j := ⟨j, rfl⟩
    simp only [jx, dif_pos h]
    exact c_injective h.choose_spec
  have h_c_left_inv : ∀ u ∈ N, c (jx u) = u := by
    intro u hu
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hu
    rw [j_eq_x]
  let z : OnePoint (ZMod p) → W.M.F := fun u => combined_measure_element automorphic_data_structure_automorphic_equivariance_bounds n om convolution_arg_2 convolution_arg t e Y N' H' I₀ G (x (jx u))
  let L : OnePoint (ZMod p) → saturation_set → ZMod (p ^ n) :=
    fun u o => convolution_arg_2 o + ((indexing_map_density_and_fiber_bounds.negated_fin_embedding Y H' (x (jx u)).1 : ℤ) : ZMod (p ^ n)) * convolution_arg o
  let y : OnePoint (ZMod p) → W.M.F := fun u => (existence_approximation_within_eta F (x (jx u))).choose
  let B : OnePoint (ZMod p) → partition_block := fun u => ⟨((x (jx u)).2 : equiv_relabeling_as_monodromy_matrix), I₀⟩
  have last_component_5 : ∀ s, (weighted_sum_from_classification p (character_evaluation_onepoint p Y H' G) (combined_measure_element automorphic_data_structure_automorphic_equivariance_bounds n om convolution_arg_2 convolution_arg t e Y N' H' I₀ G) x).box_sum_over_finite_set s =
      (cone_element_from_finset N z).box_sum_over_finite_set s := by
    intro s
    unfold weighted_sum_from_classification cone_element_from_finset
    rw [limit_component_identity, limit_component_identity]
    have mem_adjoin_inverse_eval : N.map (proportional_entries_from (K := positive_valuation_set p) p) = Finset.univ.image (character_evaluation_onepoint p Y H' G ∘ x) := by
      rw [Finset.map_eq_image, Finset.image_image]
      rfl
    rw [mem_adjoin_inverse_eval]
    apply sum_congr_probabilistic_independence_bounds
    intro v boolean_component_weight
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp boolean_component_weight
    have h : ∃ j', character_evaluation_onepoint p Y H' G (x j') = (character_evaluation_onepoint p Y H' G ∘ x) j := ⟨j, rfl⟩
    have hj' : h.choose = j := hinj h.choose_spec
    rw [dif_pos h, hj']
    simp only [Function.comp, hc, Function.leftInverse_invFun (proportional_entries_from (K := positive_valuation_set p) p).injective (c j), z, j_eq_x]
  have h_red : p_adic_norm_formula (weighted_sum_from_classification p (character_evaluation_onepoint p Y H' G) (combined_measure_element automorphic_data_structure_automorphic_equivariance_bounds n om convolution_arg_2 convolution_arg t e Y N' H' I₀ G) x) = p_adic_norm_formula (cone_element_from_finset N z) := by
    rw [← martingale_type_via_monotone_linear_growth.evaluation_preserves_invariant_martingale_evaluation_projection_properties_3 _ ((0 : positive_valuation_set p) : OnePoint (positive_valuation_set p)), ← martingale_type_via_monotone_linear_growth.evaluation_preserves_invariant_martingale_evaluation_projection_properties_3 (cone_element_from_finset N z) ((0 : positive_valuation_set p) : OnePoint (positive_valuation_set p)),
      last_component_5]
  have hN : N.card = k := by
    rw [Finset.card_image_of_injective _ c_injective]
    simp
  have p_le_h : p ≤ Y + H' := by
    have h1 : (p : ℝ) ≤ Y + H' := by
      have := mul_le_mul_of_nonneg_right F.hζ (Nat.cast_nonneg (α := ℝ) H')
      linarith [F.p_minus_y_bound]
    exact_mod_cast h1
  have hNN : Disjoint N (finset_to_onepoint_image p H' k) := by
    rw [Finset.disjoint_left]
    intro u hu hu'
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨b, hb, hbe⟩ := Finset.mem_image.mp hu'
    have h_b_e_scaling : b = ((indexing_map_density_and_fiber_bounds.negated_fin_embedding Y H' (x j).1 : ℤ) : ZMod p) := OnePoint.coe_injective hbe
    exact indexing_map_density_and_fiber_bounds.index_avoids_interval_residues F.y_le_p p_le_h F.sieve_size_bound (x j).1 (h_b_e_scaling ▸ hb)
  have hF : ∀ u ∈ N, cone_relation convolution_arg_2 convolution_arg u (L u) ((fun _ => convolution_arg) u) := by
    intro u hu
    have := shift_preserves_nonvanishing convolution_arg_2 convolution_arg (indexing_map_density_and_fiber_bounds.negated_fin_embedding Y H' (x (jx u)).1)
    rwa [show (((indexing_map_density_and_fiber_bounds.negated_fin_embedding Y H' (x (jx u)).1 : ℤ) : ZMod p) : OnePoint (ZMod p)) = u from h_c_left_inv u hu] at this
  have hy : ∀ u ∈ N, exists_coloring_stabilizer_probabilistic_independence_bounds_3 (y u) := fun u _ => (existence_approximation_within_eta F (x (jx u))).choose_spec.1
  have hz : ∀ u ∈ N, dist (z u) (t.toNNReal • (((mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (om_plus_one_truncated om n) (L u) ⊞₂
      mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n om ((fun _ => convolution_arg) u)) ⊞₂ y u) ⊞₂ (langlands_T_sequence_bounds.coefficient_true_branch e).toNNReal • (B u).neg_2 W)) ≤ t * η :=
    fun u _ => (existence_approximation_within_eta F (x (jx u))).choose_spec.2
  have eta_le_one_2 : η ≤ 1 := by linarith [F.sieve_error_bound_3, F.hδ1, F.hη, F.h_nonneg_22, F.delta_nonneg, F.h_delta_prime_bound]
  have hε₀ : 0 ≤ ε₁ := F.delta_nonneg.trans F.h_delta_prime_bound
  have hε₁ : ε₁ ≤ 1 := by linarith [F.sieve_error_bound_3, F.hδ1, F.hη, F.h_nonneg_22]
  have h_matroid_closure_2 : 1 ≤ 36 * M ^ 4 := by have := one_le_pow₀ (n := 4) F.hM; linarith
  have hl := main_estimate_convolution_bound automorphic_data_structure_automorphic_equivariance_bounds F.hyps F.equiv_extension_preserves_injectivity F.T hN hNN L (fun _ => convolution_arg) hF y hy B z F.hη eta_le_one_2 hz (M := 36 * M ^ 4) h_matroid_closure_2
    (pair_sum_fourth_power_bound F) hε₀ hε₁ F.delta_nonneg F.h_delta_prime_bound
  rw [zero_maps_to_zero_one_point, zero_index_decomposition, ← last_component_5, ← h_red] at hl
  have is_homogeneous_2 : 0 < lam := by
    rw [F.hyps.log_sum_expansion]
    have := F.hyps.good_state_pos
    have : (1 : ℝ) ≤ k := by exact_mod_cast F.hyps.k_pos
    positivity
  have h_last_bound_4 : lam.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr is_homogeneous_2).ne'
  have hP : mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (composition_measurable_bounded_integrals t lam e om) convolution_arg_2 ⊞₂ mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (base_error_term e om) convolution_arg =
      lam.toNNReal⁻¹ • (lam.toNNReal • (mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (composition_measurable_bounded_integrals t lam e om) convolution_arg_2 ⊞₂ mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (base_error_term e om) convolution_arg)) := by
    rw [smul_smul, inv_mul_cancel₀ h_last_bound_4, one_smul]
  rw [hP, normed_smul_metric_space.dist_smul_nnreal, NNReal.coe_inv, Real.coe_toNNReal _ is_homogeneous_2.le]
  have linear_le_tower : lam⁻¹ ^ 2 * lam ^ 2 = 1 := by field_simp
  calc (lam⁻¹ * dist _ _) ^ 2 = lam⁻¹ ^ 2 * dist ((weighted_sum_from_classification p (character_evaluation_onepoint p Y H' G)
        (combined_measure_element automorphic_data_structure_automorphic_equivariance_bounds n om convolution_arg_2 convolution_arg t e Y N' H' I₀ G) x).box_sum_over_finite_set ((0 : positive_valuation_set p) : OnePoint (positive_valuation_set p)))
        (lam.toNNReal • (mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (composition_measurable_bounded_integrals t lam e om) convolution_arg_2 ⊞₂ mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (base_error_term e om) convolution_arg)) ^ 2 := by ring
    _ ≤ lam⁻¹ ^ 2 * (2 * (p_adic_norm_formula (weighted_sum_from_classification p (character_evaluation_onepoint p Y H' G) (combined_measure_element automorphic_data_structure_automorphic_equivariance_bounds n om convolution_arg_2 convolution_arg t e Y N' H' I₀ G) x) ^ 2 -
        lam ^ 2 * (inner_product_of_Z_up p n (composition_measurable_bounded_integrals t lam e om) (composition_measurable_bounded_integrals t lam e om) + inner_product_of_Z_up p n (base_error_term e om) (base_error_term e om))) +
        40 * lam ^ 2 * (36 * M ^ 4) * (η + ε₁)) := by gcongr
    _ = _ := by linear_combination (1440 * M ^ 4 * (η + ε₁)) * linear_le_tower

open Classical in
theorem expected_squared_distance_bound [NeZero H'] (F : sieve_hypotheses_structure automorphic_data_structure_automorphic_equivariance_bounds n convolution_arg_2 convolution_arg t lam e S k i₀ om I₀ G Y N' H' ε₁ δ' δ M η h_complexity_nn ζ) :
    (𝔼 x : Fin k → (Bool × Fin H') × G, if injective_classification_in_set (character_evaluation_onepoint p Y H' G) (complement_set_one_point p H' k) x then
        dist (lam.toNNReal⁻¹ • (weighted_sum_from_classification p (character_evaluation_onepoint p Y H' G) (combined_measure_element automorphic_data_structure_automorphic_equivariance_bounds n om convolution_arg_2 convolution_arg t e Y N' H' I₀ G) x).box_sum_over_finite_set ((0 : positive_valuation_set p) : OnePoint (positive_valuation_set p)))
          (mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (composition_measurable_bounded_integrals t lam e om) convolution_arg_2 ⊞₂ mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (base_error_term e om) convolution_arg) ^ 2 else 0) ≤
      10 ^ 6 * M ^ 4 * (δ + ζ + 1 / k + 1 / t + (k : ℝ) ^ 3 / H') := by
  have k_at_least_three := F.k_at_least_three
  have is_homogeneous_2 : 0 < lam := by
    rw [F.hyps.log_sum_expansion]
    have := F.hyps.good_state_pos
    have : (1 : ℝ) ≤ k := by exact_mod_cast F.hyps.k_pos
    positivity
  have zero_character_bounded_denominator : 0 ≤ η + ε₁ := by linarith [F.hη, F.delta_nonneg, F.h_delta_prime_bound]
  have existence_special_eigenvector : ∀ x : Fin k → (Bool × Fin H') × G,
      (if injective_classification_in_set (character_evaluation_onepoint p Y H' G) (complement_set_one_point p H' k) x then
        dist (lam.toNNReal⁻¹ • (weighted_sum_from_classification p (character_evaluation_onepoint p Y H' G) (combined_measure_element automorphic_data_structure_automorphic_equivariance_bounds n om convolution_arg_2 convolution_arg t e Y N' H' I₀ G) x).box_sum_over_finite_set
          ((0 : positive_valuation_set p) : OnePoint (positive_valuation_set p))) (mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (composition_measurable_bounded_integrals t lam e om) convolution_arg_2 ⊞₂ mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (base_error_term e om) convolution_arg) ^ 2
        else 0) ≤
      2 * lam⁻¹ ^ 2 * (if injective_classification_in_set (character_evaluation_onepoint p Y H' G) (complement_set_one_point p H' k) x then
        p_adic_norm_formula (weighted_sum_from_classification p (character_evaluation_onepoint p Y H' G) (combined_measure_element automorphic_data_structure_automorphic_equivariance_bounds n om convolution_arg_2 convolution_arg t e Y N' H' I₀ G) x) ^ 2 -
          lam ^ 2 * (inner_product_of_Z_up p n (composition_measurable_bounded_integrals t lam e om) (composition_measurable_bounded_integrals t lam e om) + inner_product_of_Z_up p n (base_error_term e om) (base_error_term e om)) else 0) +
      1440 * M ^ 4 * (η + ε₁) := by
    intro x
    split_ifs with hx
    · exact scaled_dist_squared_upper_bound F x hx
    · rw [mul_zero, zero_add]
      exact mul_nonneg (by positivity) zero_character_bounded_denominator
  refine (Finset.expect_le_expect fun x _ => existence_special_eigenvector x).trans ?_
  rw [Finset.expect_add_distrib, ← Finset.mul_expect, Finset.expect_const Finset.univ_nonempty]
  have hmn := mul_le_mul_of_nonneg_left (expected_value_squared_bound F) (by positivity : (0 : ℝ) ≤ 2 * lam⁻¹ ^ 2)
  have linear_le_tower : lam⁻¹ ^ 2 * lam ^ 2 = 1 := by field_simp
  have hδ1 : δ ≤ 1 := by nlinarith [F.hδ1, F.h_delta_nonneg_3]
  have eta_eps_le_delta : η + ε₁ ≤ δ := by nlinarith [F.sieve_error_bound_3, F.hη, F.h_nonneg_22, F.h_delta_nonneg_3]
  have hX : δ ≤ δ + ζ + 1 / k + 1 / t + (k : ℝ) ^ 3 / H' := by
    have h1 := F.zeta_nonneg
    have h2 : 0 ≤ 1 / t := by have := F.ht; positivity
    have h3 : 0 ≤ 1 / (k : ℝ) := by positivity
    have h4 : 0 ≤ (k : ℝ) ^ 3 / H' := by positivity
    linarith
  have h_matroid_closure_2 : 0 ≤ M ^ 4 := by positivity
  have subalgebra_from_hypotheses_2 : 0 ≤ M ^ 4 * (δ + ζ + 1 / k + 1 / t + (k : ℝ) ^ 3 / H') :=
    mul_nonneg h_matroid_closure_2 (F.h_delta_nonneg_3.trans hX)
  have he : 2 * lam⁻¹ ^ 2 * (10 ^ 5 * lam ^ 2 * M ^ 4 * (δ + ζ + 1 / k + 1 / t + (k : ℝ) ^ 3 / H')) =
      2 * 10 ^ 5 * (M ^ 4 * (δ + ζ + 1 / k + 1 / t + (k : ℝ) ^ 3 / H')) := by
    linear_combination (2 * 10 ^ 5 * (M ^ 4 * (δ + ζ + 1 / k + 1 / t + (k : ℝ) ^ 3 / H'))) * linear_le_tower
  have hq : M ^ 4 * (η + ε₁) ≤ M ^ 4 * (δ + ζ + 1 / k + 1 / t + (k : ℝ) ^ 3 / H') :=
    mul_le_mul_of_nonneg_left (eta_eps_le_delta.trans hX) h_matroid_closure_2
  nlinarith

theorem dist_bound_20M_sq (F : sieve_hypotheses_structure automorphic_data_structure_automorphic_equivariance_bounds n convolution_arg_2 convolution_arg t lam e S k i₀ om I₀ G Y N' H' ε₁ δ' δ M η h_complexity_nn ζ)
    (x : Fin k → (Bool × Fin H') × G) :
    dist (lam.toNNReal⁻¹ • (weighted_sum_from_classification p (character_evaluation_onepoint p Y H' G) (combined_measure_element automorphic_data_structure_automorphic_equivariance_bounds n om convolution_arg_2 convolution_arg t e Y N' H' I₀ G) x).box_sum_over_finite_set ((0 : positive_valuation_set p) : OnePoint (positive_valuation_set p)))
      (mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (composition_measurable_bounded_integrals t lam e om) convolution_arg_2 ⊞₂ mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (base_error_term e om) convolution_arg) ≤ 20 * M ^ 2 := by
  classical
  have is_homogeneous_2 : 0 < lam := by
    rw [F.hyps.log_sum_expansion]
    have := F.hyps.good_state_pos
    have : (1 : ℝ) ≤ k := by exact_mod_cast F.hyps.k_pos
    positivity
  have ht := F.hyps.good_state_pos
  have hM := F.hM
  have last_component_5 : p_adic_norm_formula ((weighted_sum_from_classification p (character_evaluation_onepoint p Y H' G) (combined_measure_element automorphic_data_structure_automorphic_equivariance_bounds n om convolution_arg_2 convolution_arg t e Y N' H' I₀ G) x).box_sum_over_finite_set
      ((0 : positive_valuation_set p) : OnePoint (positive_valuation_set p))) ≤ k * (8 * t * M ^ 2) := by
    unfold weighted_sum_from_classification
    rw [limit_component_identity]
    refine (norm_sum_le_sum_norm_probabilistic_independence_bounds p _ _ _).trans ((Finset.sum_le_card_nsmul _ _ (8 * t * M ^ 2) fun v _ => ?_).trans ?_)
    · split_ifs
      · exact norm_of_composed_map_bound F _
      · rw [norm_zero_normed_cone_structure_3]
        positivity
    · rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact_mod_cast Finset.card_image_le.trans (by rw [Finset.card_univ, Fintype.card_fin])
  have distance_triangle_ineq := dist_triangle (lam.toNNReal⁻¹ • (weighted_sum_from_classification p (character_evaluation_onepoint p Y H' G)
    (combined_measure_element automorphic_data_structure_automorphic_equivariance_bounds n om convolution_arg_2 convolution_arg t e Y N' H' I₀ G) x).box_sum_over_finite_set ((0 : positive_valuation_set p) : OnePoint (positive_valuation_set p))) 0
    (mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (composition_measurable_bounded_integrals t lam e om) convolution_arg_2 ⊞₂ mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (base_error_term e om) convolution_arg)
  rw [dist_comm 0] at distance_triangle_ineq
  have h1 : dist (lam.toNNReal⁻¹ • (weighted_sum_from_classification p (character_evaluation_onepoint p Y H' G)
      (combined_measure_element automorphic_data_structure_automorphic_equivariance_bounds n om convolution_arg_2 convolution_arg t e Y N' H' I₀ G) x).box_sum_over_finite_set ((0 : positive_valuation_set p) : OnePoint (positive_valuation_set p))) 0 ≤ 8 * M ^ 2 := by
    change p_adic_norm_formula _ ≤ _
    rw [norm_smul_nnreal, NNReal.coe_inv, Real.coe_toNNReal _ is_homogeneous_2.le]
    have z_sub_x_ne_zero : lam⁻¹ * (k * (8 * t * M ^ 2)) = 8 * M ^ 2 := by
      rw [F.hyps.log_sum_expansion]
      have from_membership : (1 : ℝ) ≤ k := by exact_mod_cast F.hyps.k_pos
      have : (k : ℝ) ≠ 0 := by linarith
      field_simp
    calc lam⁻¹ * p_adic_norm_formula _ ≤ lam⁻¹ * (k * (8 * t * M ^ 2)) := by gcongr
      _ = 8 * M ^ 2 := z_sub_x_ne_zero
  have h2 : dist (mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (composition_measurable_bounded_integrals t lam e om) convolution_arg_2 ⊞₂ mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (base_error_term e om) convolution_arg) 0 ≤ 6 * M ^ 2 := boxsum_norm_bound F
  have : 0 ≤ M ^ 2 := by positivity
  linarith

end additive_combinatorics_sieve
