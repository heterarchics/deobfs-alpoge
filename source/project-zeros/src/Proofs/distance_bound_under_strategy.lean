module

public import Proofs.bounded_admissible_set
public import Proofs.step_finset_invariance
public import Proofs.step_distance_bound
public import Proofs.step_threshold_bounds
public import Proofs.equivariant_lattice_pairing
public import Proofs.support_decomposition_orth
public import Proofs.reduction_map_monotonicity
public import Proofs.reduction_map_commutes
public import Proofs.submodule_measure_validity

@[expose] public section

noncomputable section

namespace spectral_character_approximation.matroid_extension

open entropy_decomposition_determinant entropy_decomposition_determinant.normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds additive_combinatorics_sieve.Field spectral_character_approximation.matroid_extension.ring_like_structure_on_relation
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : masking_structure L} {p : place_type_measure_minkowski_constructions L} {ι : Type}
  {ℓ : ι → h.W.M.F × h.W.M.F} {A : ℝ≥0} {ρ o : ℝ}

namespace mirror_pair_structure

theorem main_inequality_decay (U : mirror_pair_structure h p ℓ A ρ o) {γ : ℝ} (hγ : 2 * ρ * (U.e + 2 * U.θ) ≤ γ) :
    ∀ y u : h.W.M.F, (y, u) ∈ perturbed_pair_set h.toExt ℓ o → ∀ z : h.W.M.F, choice_admissibility h.toExt ρ z →
      approximable_by_cones h.toExt {y} {z} → ∀ o' : ℝ, 0 ≤ o' → approximable_within_error h.toExt ρ o' z →
        inner_product_form (U.s.constructed_extension_data.residual_map y) (U.s.constructed_extension_data.residual_map z) ≤ γ + ρ * o' := by
  intro y u h_y_le_u_sq z hz hap o' ho' place_log_norm_eq
  simp only [perturbed_pair_set, Set.mem_setOf_eq] at h_y_le_u_sq
  obtain ⟨-, -, i, g, h_directed, -⟩ := h_y_le_u_sq
  obtain ⟨z', h_z_prime, h_z_prime_2⟩ := place_log_norm_eq
  have hρ : 0 ≤ ρ := dist_nonneg.trans hz.2
  obtain ⟨k, I, J, j_squared_eq_neg_one, -, hA, hB⟩ := exists_power_r_divisors h.toExt hap g⁻¹ U.I₀
  obtain ⟨aeval_eqns_zero, -⟩ := hA y rfl
  have h_k_lt_z : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 J (k • z) := hB z rfl
  have hnr : ∀ w : h.W.M.F, norm_from_origin (U.s.constructed_extension_data.residual_map w) = norm_from_origin w := fun w => (U.s.constructed_extension_data.res.restriction_preserves_invariants w).2
  have hip : ∀ a b : h.W.M.F,
      inner_product_form (U.s.constructed_extension_data.residual_map (k • a)) (U.s.constructed_extension_data.residual_map (k • b)) = inner_product_form (U.s.constructed_extension_data.residual_map a) (U.s.constructed_extension_data.residual_map b) := by
    intro a b
    have hn : ∀ w : h.W.M.F, norm_from_origin (U.s.constructed_extension_data.residual_map (k • w)) = norm_from_origin (U.s.constructed_extension_data.residual_map w) := fun w => by
      rw [hnr, hnr, spectral_character_approximation.dense_embedding_data.support_decomposition_orthogonality.group_action_preserves_norm_group_action_properties_3]
    unfold inner_product_form
    rw [hn, hn, U.s.constructed_extension_data.projection_commutes_with_group_action, U.s.constructed_extension_data.projection_commutes_with_group_action, _root_.dist_smul]
  have h_dist_le : dist (k • y) (U.mirror_pair_fn i).1 ≤ U.θ := by
    rw [aeval_eqns_zero]
    have h1 : dist (g⁻¹ • y) (ℓ i).1 = dist y (g • (ℓ i).1) := by
      rw [← _root_.dist_smul g, smul_inv_smul]
    have h2 := (U.Z_satisfies_relation i).1
    calc dist (g⁻¹ • y) (U.mirror_pair_fn i).1 ≤ dist (g⁻¹ • y) (ℓ i).1 + dist (ℓ i).1 (U.mirror_pair_fn i).1 :=
          dist_triangle _ _ _
      _ ≤ U.θ := by rw [h1, dist_comm (ℓ i).1]; linarith
  have hnz : norm_from_origin (k • z) ≤ ρ := by rw [spectral_character_approximation.dense_embedding_data.support_decomposition_orthogonality.group_action_preserves_norm_group_action_properties_3]; exact hz.2
  have transitive_from_structure : inner_product_form (U.s.constructed_extension_data.residual_map (k • y)) (U.s.constructed_extension_data.residual_map (k • z)) ≤
      inner_product_form (U.s.constructed_extension_data.residual_map (U.mirror_pair_fn i).1) (U.s.constructed_extension_data.residual_map (k • z)) + ρ * U.θ := by
    have h1 := cross_inner_product_approx (U.s.constructed_extension_data.residual_map (k • z)) (U.s.constructed_extension_data.residual_map (k • y)) (U.s.constructed_extension_data.residual_map (U.mirror_pair_fn i).1)
    rw [inner_symm_normed_cone_structure (U.s.constructed_extension_data.residual_map (k • z)) (U.s.constructed_extension_data.residual_map (k • y)),
      inner_symm_normed_cone_structure (U.s.constructed_extension_data.residual_map (k • z)) (U.s.constructed_extension_data.residual_map (U.mirror_pair_fn i).1), hnr] at h1
    have hd := U.s.constructed_extension_data.res.dist_nonexpanding_under (k • y) (U.mirror_pair_fn i).1
    have h3 : norm_from_origin (k • z) * dist (U.s.constructed_extension_data.residual_map (k • y)) (U.s.constructed_extension_data.residual_map (U.mirror_pair_fn i).1) ≤ ρ * U.θ :=
      mul_le_mul hnz (hd.trans h_dist_le) dist_nonneg hρ
    linarith [le_abs_self (inner_product_form (U.s.constructed_extension_data.residual_map (k • y)) (U.s.constructed_extension_data.residual_map (k • z)) -
      inner_product_form (U.s.constructed_extension_data.residual_map (U.mirror_pair_fn i).1) (U.s.constructed_extension_data.residual_map (k • z)))]
  have hR' : step_function_threshold_probabilistic_independence_bounds (k • z') ((ρ.toNNReal : ℝ≥0) : ℝ) := by
    rw [Real.coe_toNNReal _ hρ]
    exact additive_combinatorics_sieve.Field.submodule_measure_validity.action_preserves_rat_bound h.toExt k h_z_prime
  have modular_difference_expression_derivative : dist (k • z) ((k • z).is_rat_trunc ρ.toNNReal) ≤ o' :=
    calc dist (k • z) ((k • z).is_rat_trunc ρ.toNNReal) ≤ dist (k • z) (k • z') := gaussian_quantile_distance_bound _ _ _ hR'
      _ = dist z z' := _root_.dist_smul k z z'
      _ ≤ o' := h_z_prime_2
  have step_at : inner_product_form (U.s.constructed_extension_data.residual_map (U.mirror_pair_fn i).1) (U.s.constructed_extension_data.residual_map (k • z)) ≤
      inner_product_form (U.s.constructed_extension_data.residual_map (U.mirror_pair_fn i).1) (U.s.constructed_extension_data.residual_map ((k • z).is_rat_trunc ρ.toNNReal)) + ρ * o' := by
    have h1 := inner_lipschitz_in_second_arg (U.s.constructed_extension_data.residual_map (U.mirror_pair_fn i).1) (U.s.constructed_extension_data.residual_map (k • z))
      (U.s.constructed_extension_data.residual_map ((k • z).is_rat_trunc ρ.toNNReal))
    rw [hnr] at h1
    have hd := U.s.constructed_extension_data.res.dist_nonexpanding_under (k • z) ((k • z).is_rat_trunc ρ.toNNReal)
    have h3 : norm_from_origin (U.mirror_pair_fn i).1 * dist (U.s.constructed_extension_data.residual_map (k • z)) (U.s.constructed_extension_data.residual_map ((k • z).is_rat_trunc ρ.toNNReal)) ≤
        ρ * o' := mul_le_mul (U.norm_le i).1 (hd.trans modular_difference_expression_derivative) dist_nonneg hρ
    linarith
  have h_sieve_weight_2 : (U.s.constructed_extension_data.residual_map (U.mirror_pair_fn i).1).step_mean = 0 := by
    rw [(U.s.constructed_extension_data.res.restriction_preserves_invariants _).1]
    exact uniform_exponent_and_approximation_bounds.is_zero_step_finset_membership_invariance U i
  have disjoint_stab_bound : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 J ((k • z).is_rat_trunc ρ.toNNReal) := truncation_preserves_support h_k_lt_z _
  have transitive_over_algebraic_closure : inner_product_form (U.s.constructed_extension_data.residual_map (U.mirror_pair_fn i).1) (U.s.constructed_extension_data.residual_map ((k • z).is_rat_trunc ρ.toNNReal)) ≤
      2 * ρ * U.e := by
    refine uniform_exponent_and_approximation_bounds.step_distance_bound_step_finset_membership_invariance hρ ?_ h_sieve_weight_2 fun a => ?_
    · show step_function_threshold_probabilistic_independence_bounds (U.s.constructed_extension_data.res.field_map ((k • z).is_rat_trunc ρ.toNNReal)) ρ
      rw [U.s.constructed_extension_data.res.proj_dilation]
      have h1 := trunc_satisfies_truncation_predicate ρ.toNNReal (U.s.constructed_extension_data.res.field_map (k • z))
      rwa [Real.coe_toNNReal _ hρ] at h1
    · show inner_product_form _ (step_function_structure_entropy_decomposition_determinant.of_submodule ((U.s.constructed_extension_data.res.field_map ((k • z).is_rat_trunc ρ.toNNReal)).step a)).is_rat_of ≤ _
      rw [U.s.constructed_extension_data.res.red_step_commutes]
      have h1 := uniform_exponent_and_approximation_bounds.step_composition_bounded_by_e U i j_squared_eq_neg_one.symm disjoint_stab_bound a
      rwa [step_function_structure_entropy_decomposition_determinant.is_rat_of, step_function_structure_entropy_decomposition_determinant.mean_shift_linearity, h_sieve_weight_2, neg_zero, zero_mul, add_zero] at h1
  have hθ : 0 ≤ ρ * U.θ := mul_nonneg hρ U.h_theta_pos.le
  calc inner_product_form (U.s.constructed_extension_data.residual_map y) (U.s.constructed_extension_data.residual_map z) = inner_product_form (U.s.constructed_extension_data.residual_map (k • y)) (U.s.constructed_extension_data.residual_map (k • z)) :=
        (hip y z).symm
    _ ≤ 2 * ρ * U.e + ρ * U.θ + ρ * o' := by linarith
    _ ≤ γ + ρ * o' := by nlinarith

end mirror_pair_structure

end spectral_character_approximation.matroid_extension
