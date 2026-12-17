module
public import Proofs.transformed_element_exists
public import Proofs.cone_approximation_bounds_3
public import Proofs.cone_eval_mod_p
public import Proofs.step_function_approximation_2
public import Proofs.inner_product_identities

@[expose] public section

open MeasureTheory Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.coprime_polynomial_existence
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations spectral_character_approximation.cone_evaluation_bounds

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} {r n : ℕ}
variable (S : zeta_measure_structure D) {Z : product_finite_type → Fin (r + 1) → ZMod (p ^ n)} {σ : mono_data r}

theorem main_inequality_bound_coprime_polynomial_existence (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) (hn : 1 ≤ n) (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) (hσ : all_satisfy_predicate n σ)
    (h_cov_result : nondecreasing_with_shifted_j p σ) (f g : (ZMod p)[X]) (hfg : IsCoprime f g) (hδ : 1 ≤ max_nat_degree f g)
    (N : Finset (OnePoint (ZMod p))) (e : OnePoint (ZMod p) → ℕ)
    (he : ∀ v ∈ N, e v ≠ 0 → lifted_one_point_eval f g (onepoint_embedding_zmodp_to_k p v) = onepoint_embedding_zmodp_to_k p v ∧ e v ≤ lifted_resultant_count f g (onepoint_embedding_zmodp_to_k p v))
    (y y₀ : OnePoint (ZMod p) → mono_data r) (hy : ∀ v, all_satisfy_predicate n (y v)) (hy0 : ∀ v, e v = 0 → y v = 0)
    (hy₀ : ∀ v, all_satisfy_predicate n (y₀ v)) (modulus_growth_2 : ∀ v, modulus_growth_condition_sieve_constructions p (y₀ v))
    (sieve_nonzero_cond : ∀ v (i : Fin r) (l : ℕ), ∀ μ ∈ open_interval_one_to_p p, (∃ i' l', σ i' l' μ ≠ 0) →
      y v i.castSucc l μ ≤ y v i.succ l μ + ((e v : ℝ) * μ).toNNReal)
    (ℓ h_prime : OnePoint (ZMod p) → option_int_type) (hℓ : ∀ v, (ℓ v).mk_word p = v) (ell_i0_ne_zero : ∀ v, (h_prime v).mk_word p = v)
    (h_modulus_growth_3 : ∀ v, ℓ v = none → modulus_growth_condition_sieve_constructions p (y v)) (u : OnePoint (ZMod p) → W.M.F) (hu : ∀ v, exists_coloring_stabilizer_probabilistic_independence_bounds_3 (u v))
    (s t : option_int_type) (ht : onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p (t.mk_word p) = lifted_one_point_eval f g (onepoint_embedding_zmodp_to_k p (s.mk_word p))) :
    ∑ v ∈ N, (cone_pairing_sum p n (y v) σ + cone_pairing_sum_reversed p n (y₀ v) σ) - max_nat_degree f g * weighted_cone_sum_cone_evaluation_bounds_3 p n σ ≤
      inner_product_form (fibonacci_map_zmod_p p N (fun v => cone_family_by_option_int S n (y v) Z (ℓ v) ⊞₂ cone_family_by_option_int S n (y₀ v) Z (h_prime v) ⊞₂ u v) (s.mk_word p))
        (cone_family_by_option_int S n σ Z t) := by
  classical
  set z : OnePoint (ZMod p) → W.M.F :=
    fun v => cone_family_by_option_int S n (y v) Z (ℓ v) ⊞₂ cone_family_by_option_int S n (y₀ v) Z (h_prime v) ⊞₂ u v with hz
  set L : ℝ := ∑ v ∈ N, (cone_pairing_sum p n (y v) σ + cone_pairing_sum_reversed p n (y₀ v) σ) - (max_nat_degree f g : ℝ) * weighted_cone_sum_cone_evaluation_bounds_3 p n σ with hL
  set hh : W.M.F := fibonacci_map_zmod_p p N z (s.mk_word p) with h_shifted_eval
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set E : ℝ := ∑ v ∈ N, ((e v : ℝ) + 1) with hE
  have h_e_eq_zero : 0 ≤ E := Finset.sum_nonneg fun v _ => by positivity
  have h_last_bound_3 : (0 : ℝ) ≤ (max_nat_degree f g : ℝ) := by positivity
  have hK : 0 < E + (max_nat_degree f g : ℝ) + norm_from_origin hh + 1 := by
    have := norm_nonneg_normed_cone_structure_3 hh; linarith
  set δ : ℝ := ε / (E + (max_nat_degree f g : ℝ) + norm_from_origin hh + 1) with h_det_eq_6
  have h_delta_prime_bound : 0 < δ := div_pos hε hK
  have h_symplectic_hypothesis : (E + (max_nat_degree f g : ℝ) + norm_from_origin hh + 1) * δ = ε := by
    rw [h_det_eq_6]; field_simp
  set y' : OnePoint (ZMod p) → mono_data r := fun v => ((e v : ℝ≥0)⁻¹) • y v with hy'
  have sep_vector_exists : ∀ v, all_satisfy_predicate n (y' v) := fun v i => additive_combinatorics_sieve.step_function_approximation.scalar_mul_preserves_bound (hy v i) _
  have hyy' : ∀ v, (e v : ℝ≥0) • y' v = y v := by
    intro v
    show (e v : ℝ≥0) • ((e v : ℝ≥0)⁻¹ • y v) = y v
    by_cases h0 : e v = 0
    · rw [hy0 v h0, h0]; simp
    · rw [smul_smul, mul_inv_cancel₀ (by exact_mod_cast h0), one_smul]
  have h_min_gap : ∀ v (i : Fin r) (l : ℕ), ∀ μ ∈ open_interval_one_to_p p, (∃ i' l', σ i' l' μ ≠ 0) →
      y' v i.castSucc l μ ≤ y' v i.succ l μ + μ.toNNReal := by
    intro v i l μ hμ kernel_nonzero_2
    simp only [hy', Pi.smul_apply, smul_eq_mul]
    by_cases h0 : e v = 0
    · simp [h0]
    · have h := sieve_nonzero_cond v i l μ hμ kernel_nonzero_2
      have hm : ((e v : ℝ) * μ).toNNReal = (e v : ℝ≥0) * μ.toNNReal := by
        rw [Real.toNNReal_mul (Nat.cast_nonneg _)]; simp
      rw [hm] at h
      calc (e v : ℝ≥0)⁻¹ * y v i.castSucc l μ
          ≤ (e v : ℝ≥0)⁻¹ * (y v i.succ l μ + (e v : ℝ≥0) * μ.toNNReal) := by gcongr
        _ = (e v : ℝ≥0)⁻¹ * y v i.succ l μ + μ.toNNReal := by
          rw [mul_add, ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast h0), one_mul]
  have h_modulus_growth : ∀ v, ℓ v = none → modulus_growth_condition_sieve_constructions p (y' v) := by
    intro v boolean_component_weight i j μ hμ
    simp only [hy', Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (h_modulus_growth_3 v boolean_component_weight i j μ hμ) zero_le
  have hgr : ∀ v, cone_pairing_sum p n (y v) σ = (e v : ℝ) * cone_pairing_sum p n (y' v) σ := by
    intro v
    rw [← cross_eval_same_residue S (hy v) hσ one_point_weighted_sum_probabilistic_independence_bounds (some 0), ← hyy' v, linear_in_first_arg S (sep_vector_exists v) _ one_point_weighted_sum_probabilistic_independence_bounds, inner_smul_left_nnreal,
      cross_eval_same_residue S (sep_vector_exists v) hσ one_point_weighted_sum_probabilistic_independence_bounds]
    simp
  let indexed_scalar_family : OnePoint (ZMod p) ⊕ OnePoint (ZMod p) → mono_data r := Sum.elim y' y₀
  have h_eval_pair : ∀ j, all_satisfy_predicate n (indexed_scalar_family j) := by
    rintro (v | v)
    · exact sep_vector_exists v
    · exact hy₀ v
  obtain ⟨c⟩ := approximation_data_nonempty S hW hn one_point_weighted_sum_probabilistic_independence_bounds hσ h_cov_result indexed_scalar_family h_eval_pair h_delta_prime_bound
  obtain ⟨η, h_eta_eq_3, h_poly_evaluation, h_iterate_poly, h_eta_prop_2, h_iteration, -⟩ := exists_transformed_element_with_properties f g hfg hδ c.property_2
  have hinj : Function.Injective (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) := (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p).injective
  have hcon : ∀ v ∈ N, cone_pairing_sum p n (y v) σ - (e v : ℝ) * δ ≤
      martingale_type_via_monotone_linear_growth.lipschitz_extension (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p v) (cone_family_by_option_int S n (y v) Z (ℓ v)) η := by
    intro v boolean_component_weight
    by_cases h0 : e v = 0
    · have house_zero_eq_zero_house_function_and_theta_polynomials : cone_family_by_option_int S n (y v) Z (ℓ v) = 0 := by
        rw [← hyy' v, linear_in_first_arg S (sep_vector_exists v) _ one_point_weighted_sum_probabilistic_independence_bounds, h0, Nat.cast_zero, normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3]
      rw [house_zero_eq_zero_house_function_and_theta_polynomials, martingale_type_via_monotone_linear_growth.eval_at_zero_is_zero_evaluation_continuity_lipschitz, hgr v, h0]; simp
    · obtain ⟨hfix, hle⟩ := he v boolean_component_weight h0
      have r_nonneg : 0 < lifted_resultant_count f g (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p v) := lt_of_lt_of_le (Nat.pos_of_ne_zero h0) hle
      have h1 := c.con (Sum.inl v) (h_min_gap v) (ℓ v) (h_modulus_growth v)
      simp only [indexed_scalar_family, Sum.elim_inl] at h1
      rw [hℓ v] at h1
      have reduction_coordinate_height_dichotomy := h_eta_prop_2 (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p v) (cone_family_by_option_int S n (y' v) Z (ℓ v))
      rw [hfix] at reduction_coordinate_height_dichotomy
      set R : ℕ := lifted_resultant_count f g (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p v) with r_def
      set a : ℝ≥0 := (e v : ℝ≥0) / (R : ℝ≥0) with ha
      have r_exists_2 : (R : ℝ≥0) ≠ 0 := by exact_mod_cast r_nonneg.ne'
      have imaginary_part_inequality : a ≤ 1 := by
        rw [ha]; exact div_le_one_of_le₀ (by exact_mod_cast hle) zero_le
      have h_ceil_bound_11 : a * (R : ℝ≥0) = (e v : ℝ≥0) := by rw [ha, div_mul_cancel₀ _ r_exists_2]
      have ar_eq_ev : (a : ℝ) * (R : ℝ) = (e v : ℝ) := by exact_mod_cast h_ceil_bound_11
      have h_product_result := martingale_type_via_monotone_linear_growth.sup_norm_continuous (ξ := η) (s := onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p v) 0
        ((R : ℝ≥0) • cone_family_by_option_int S n (y' v) Z (ℓ v)) (a : ℝ) ⟨a.2, by exact_mod_cast imaginary_part_inequality⟩
      beta_reduce at h_product_result
      rw [inner_product_identities.geodesic_from_zero _ imaginary_part_inequality, smul_smul, h_ceil_bound_11, martingale_type_via_monotone_linear_growth.eval_at_zero_is_zero_evaluation_continuity_lipschitz,
        ← linear_in_first_arg S (sep_vector_exists v) (e v : ℝ≥0) one_point_weighted_sum_probabilistic_independence_bounds, hyy' v] at h_product_result
      have h7 : (a : ℝ) * ((R : ℝ) * (cone_pairing_sum p n (y' v) σ - δ)) ≤
          (a : ℝ) * martingale_type_via_monotone_linear_growth.lipschitz_extension (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p v) ((R : ℝ≥0) • cone_family_by_option_int S n (y' v) Z (ℓ v)) η :=
        mul_le_mul_of_nonneg_left
          (le_trans (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) reduction_coordinate_height_dichotomy) a.2
      have z_sub_x_ne_zero : (a : ℝ) * ((R : ℝ) * (cone_pairing_sum p n (y' v) σ - δ)) =
          (e v : ℝ) * cone_pairing_sum p n (y' v) σ - (e v : ℝ) * δ := by
        rw [← mul_assoc, ar_eq_ev]; ring
      rw [hgr v]
      linarith
  have extended_node_to_base : ∀ v ∈ N, cone_pairing_sum p n (y v) σ + cone_pairing_sum_reversed p n (y₀ v) σ - ((e v : ℝ) + 1) * δ ≤
      martingale_type_via_monotone_linear_growth.lipschitz_extension (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p v) (z v) η := by
    intro v boolean_component_weight
    have h1 := hcon v boolean_component_weight
    have h2 := c.gen (Sum.inr v) (modulus_growth_2 v) (h_prime v)
    have h3 := c.pos (u v) (hu v)
    simp only [indexed_scalar_family, Sum.elim_inr] at h2
    rw [← h_iteration] at h2 h3
    have h4 := martingale_type_via_monotone_linear_growth.height_subadditivity_limit (ξ := η) (s := onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p v) (z := cone_family_by_option_int S n (y v) Z (ℓ v))
      (z' := cone_family_by_option_int S n (y₀ v) Z (h_prime v))
    have h5 := martingale_type_via_monotone_linear_growth.height_subadditivity_limit (ξ := η) (s := onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p v)
      (z := cone_family_by_option_int S n (y v) Z (ℓ v) ⊞₂ cone_family_by_option_int S n (y₀ v) Z (h_prime v)) (z' := u v)
    simp only [hz]
    linarith
  set N' : Finset (OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) := N.map (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) with hN'
  set z' : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) → W.M.F := fun w => z (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) w) with hz'
  have z_decomposition : ∀ v, z' (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p v) = z v := fun v => by
    simp only [hz']
    rw [Function.leftInverse_invFun hinj v]
  have algebraic_input : L - E * δ - (max_nat_degree f g : ℝ) * δ ≤ martingale_type_via_monotone_linear_growth.divisibility_relation N' z' η := by
    have hsum : ∑ v ∈ N, (cone_pairing_sum p n (y v) σ + cone_pairing_sum_reversed p n (y₀ v) σ - ((e v : ℝ) + 1) * δ) ≤
        ∑ v ∈ N, martingale_type_via_monotone_linear_growth.lipschitz_extension (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p v) (z v) η := Finset.sum_le_sum extended_node_to_base
    have h_sigma_eval_sub : martingale_type_via_monotone_linear_growth.divisibility_relation N' z' η = ∑ v ∈ N, martingale_type_via_monotone_linear_growth.lipschitz_extension (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p v) (z v) η - η.sup_value := by
      simp only [martingale_type_via_monotone_linear_growth.divisibility_relation, hN', Finset.sum_map, z_decomposition]
    have h_witness_2 : ∑ v ∈ N, ((e v : ℝ) + 1) * δ = E * δ := by rw [hE, Finset.sum_mul]
    rw [Finset.sum_sub_distrib, h_witness_2] at hsum
    have main_theorem_assembly_3 : η.sup_value ≤ (max_nat_degree f g : ℝ) * (weighted_cone_sum_cone_evaluation_bounds_3 p n σ + δ) :=
      le_trans h_iterate_poly (mul_le_mul_of_nonneg_left c.error_bound_ratio h_last_bound_3)
    rw [mul_add] at main_theorem_assembly_3
    rw [h_sigma_eval_sub, hL]
    linarith
  have hle := (limit_satisfies_property p N' z').le η h_eta_eq_3
  have last_component_7 := martingale_type_via_monotone_linear_growth.inner_product_monotone_under_evaluation (ξ := η) (η := complex_place_gaussian_factor p N' z') (s := onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p (s.mk_word p))
  have hCf : (complex_place_gaussian_factor p N' z').support_pair (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p (s.mk_word p)) = hh := by
    rw [limit_component_identity]; rfl
  have h_theta_bound_12 : η.support_pair (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p (s.mk_word p)) = c.η.support_pair (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p (t.mk_word p)) := by
    rw [h_poly_evaluation, ← ht]
  rw [hCf, h_theta_bound_12] at last_component_7
  have box_extension_bound := c.h_support_dist t
  have hlip := cross_inner_product_approx hh (c.η.support_pair (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p (t.mk_word p))) (cone_family_by_option_int S n σ Z t)
  rw [inner_symm_normed_cone_structure hh, inner_symm_normed_cone_structure hh] at hlip
  have h_abs_le_lower_2 := (abs_le.1 hlip).2
  have hm : norm_from_origin hh * dist (c.η.support_pair (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p (t.mk_word p))) (cone_family_by_option_int S n σ Z t) ≤ norm_from_origin hh * δ :=
    mul_le_mul_of_nonneg_left box_extension_bound (norm_nonneg_normed_cone_structure_3 _)
  rw [inner_symm_normed_cone_structure]
  nlinarith [h_symplectic_hypothesis]

end spectral_character_approximation.coprime_polynomial_existence
