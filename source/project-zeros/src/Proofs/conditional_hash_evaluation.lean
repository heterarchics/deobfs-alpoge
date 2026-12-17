module
public import Proofs.binomial_cone_transform
public import Proofs.gamma_bound_majorant
public import Proofs.cone_weight_sieve_shift
public import Proofs.cone_eval_mod_p
public import Proofs.cone_weight_sieve_variance

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.cone_evaluation_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {r n : ℕ}
  {Z : product_finite_type → Fin (r + 1) → ZMod (p ^ n)}

open Classical in
def conditional_hash_construction (U : Set ℝ) (a : mono_data r) (Z : product_finite_type → Fin (r + 1) → ZMod (p ^ n)) (v₁ v₂ : OnePoint (ZMod p))
    (ℓ : OnePoint (ZMod p) → option_int_type) (v : OnePoint (ZMod p)) : W.M.F :=
  if v = v₁ ∨ v = v₂ then cone_family_by_option_int S n (decreasing_scalar_cone_sequence r n (combined_subspace U)) Z (ℓ v) else cone_family_by_option_int S n a Z (ℓ v)

open Classical in
theorem conditional_hash_evaluation_formula (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) (hn : 1 ≤ n) (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) {U : Set ℝ} (hUo : IsOpen U)
    (hUI : U ⊆ open_interval_one_to_p p) {lam : ℝ≥0} (valid_encoding_cond : valid_encoding_structure_conditional_midpoint_protocol p (combined_subspace U) lam) {a : mono_data r} (ha : all_satisfy_predicate n a)
    (haI : nondecreasing_with_shifted_j p a) (h_sum_le_tower : approximate_nondecreasing p (fun μ => μ.toNNReal) a) (haU : ∀ i j, ∀ μ ∉ U, a i j μ = 0)
    {v₁ v₂ : OnePoint (ZMod p)} (h₁₂ : v₁ ≠ v₂) {K : Finset (OnePoint (ZMod p))} (h₁ : v₁ ∉ K)
    (h₂ : v₂ ∉ K) (ℓ : OnePoint (ZMod p) → option_int_type) (hℓ : ∀ v, (ℓ v).mk_word p = v) (s : OnePoint (ZMod p)) :
    fibonacci_map_zmod_p p (insert v₁ (insert v₂ K)) (conditional_hash_construction S U a Z v₁ v₂ ℓ) s =
      (K.card : ℝ≥0) • cone_family_by_option_int S n a Z (ℓ s) ⊞₂ cone_with_integer_shift S n (constant_scalar_cone_sequence r n (combined_subspace U)) Z 0 := by
  set A := cone_family_by_option_int S n a Z (ℓ s) with hA
  set V := cone_with_integer_shift S n (constant_scalar_cone_sequence r n (combined_subspace U)) Z 0 with hV
  set κ : ℝ≥0 := (K.card : ℝ≥0) with hκ
  have h_step_result_3 : (κ : ℝ) = K.card := by simp [hκ]
  have h_red : ∀ u : option_int_type, norm_from_origin (cone_family_by_option_int S n a Z u) = norm_from_origin A := by
    intro u
    have h1 := cross_eval_same_residue S ha ha one_point_weighted_sum_probabilistic_independence_bounds u
    have h2 := cross_eval_same_residue S ha ha one_point_weighted_sum_probabilistic_independence_bounds (ℓ s)
    rw [norm_sq_eq_sq_norm] at h1 h2
    exact (pow_left_inj₀ (norm_nonneg_normed_cone_structure_3 _) (norm_nonneg_normed_cone_structure_3 _) two_ne_zero).mp (h1.trans h2.symm)
  have hm₁ : v₁ ∉ insert v₂ K := by simp [h₁₂, h₁]
  have hd : dist (fibonacci_map_zmod_p p (insert v₁ (insert v₂ K)) (conditional_hash_construction S U a Z v₁ v₂ ℓ) s) V ≤ (κ : ℝ) * norm_from_origin A := by
    have hP := cone_weight_sieve_properties.extended_sum_equals_combined_shift_cone S hW hn one_point_weighted_sum_probabilistic_independence_bounds hUo hUI valid_encoding_cond h₁₂ h₁ h₂ ℓ hℓ s
    rw [← hV] at hP
    rw [← hP]
    refine (entropy_decomposition_determinant.probabilistic_independence_bounds.lipschitz_homomorphism_fiber_function.sum_dist_triangle_ineq _ _).trans ?_
    rw [Finset.sum_insert hm₁, Finset.sum_insert h₂]
    have e1 : dist (conditional_hash_construction S U a Z v₁ v₂ ℓ v₁) (cone_weight_sieve_properties.modular_form_with_two_exceptions S U Z v₁ v₂ ℓ v₁) = 0 := by
      simp [conditional_hash_construction, cone_weight_sieve_properties.modular_form_with_two_exceptions]
    have e2 : dist (conditional_hash_construction S U a Z v₁ v₂ ℓ v₂) (cone_weight_sieve_properties.modular_form_with_two_exceptions S U Z v₁ v₂ ℓ v₂) = 0 := by
      simp [conditional_hash_construction, cone_weight_sieve_properties.modular_form_with_two_exceptions]
    have eval_rename_sum_inr_eq_aeval_map : ∑ v ∈ K, dist (conditional_hash_construction S U a Z v₁ v₂ ℓ v) (cone_weight_sieve_properties.modular_form_with_two_exceptions S U Z v₁ v₂ ℓ v) =
        ∑ _v ∈ K, norm_from_origin A := by
      refine Finset.sum_congr rfl fun v boolean_component_weight => ?_
      have hv1 : v ≠ v₁ := fun e => h₁ (e ▸ boolean_component_weight)
      have global_presentation_existence_conjecture_trivial : v ≠ v₂ := fun e => h₂ (e ▸ boolean_component_weight)
      simp only [conditional_hash_construction, cone_weight_sieve_properties.modular_form_with_two_exceptions, hv1, global_presentation_existence_conjecture_trivial, or_self, if_false]
      exact h_red (ℓ v)
    rw [e1, e2, eval_rename_sum_inr_eq_aeval_map, Finset.sum_const, nsmul_eq_mul, h_step_result_3]
    simp
  have ideal_restriction_norm_bound : (K.card : ℝ) * norm_from_origin A ^ 2 + inner_product_form V A ≤
      inner_product_form (fibonacci_map_zmod_p p (insert v₁ (insert v₂ K)) (conditional_hash_construction S U a Z v₁ v₂ ℓ) s) A :=
    cone_weight_sieve_properties.main_variance_inequality_cone_weight_sieve_properties S hW hn one_point_weighted_sum_probabilistic_independence_bounds hUo hUI valid_encoding_cond ha haI h_sum_le_tower haU h₁₂ h₁ h₂ ℓ hℓ s
  set h := fibonacci_map_zmod_p p (insert v₁ (insert v₂ K)) (conditional_hash_construction S U a Z v₁ v₂ ℓ) s with hh
  have h_inner_bound_5 : (κ : ℝ) * inner_product_form h A + inner_product_form h V ≤ inner_product_form h (κ • A ⊞₂ V) := by
    have h1 := normed_smul_metric_space.additive_pairing h (κ • A) V
    have e : inner_product_form h (κ • A) = κ * inner_product_form h A := by
      have h2 := normed_smul_metric_space.smul_invariant_dist 1 κ h A
      rwa [one_smul, NNReal.coe_one, one_mul] at h2
    linarith
  have mem_v_all : inner_product_form (κ • A) V = κ * inner_product_form A V := by
    have h2 := normed_smul_metric_space.smul_invariant_dist κ 1 A V
    rwa [one_smul, NNReal.coe_one, mul_one] at h2
  have dist_sq_bound_2 : dist h V ^ 2 ≤ ((κ : ℝ) * norm_from_origin A) ^ 2 := pow_le_pow_left₀ dist_nonneg hd 2
  rw [normed_smul_metric_space.dist_sq_expansion_normed_cone_structure] at dist_sq_bound_2
  have hc := normed_smul_metric_space.inner_symm_normed_cone_structure V A
  have h_nonneg_expression : (0 : ℝ) ≤ κ := κ.2
  have hmul := mul_le_mul_of_nonneg_left ideal_restriction_norm_bound h_nonneg_expression
  have hsq : dist h (κ • A ⊞₂ V) ^ 2 ≤ 0 := by
    rw [normed_smul_metric_space.dist_sq_expansion_normed_cone_structure, normed_smul_metric_space.norm_sq_expansion, normed_smul_metric_space.norm_smul_nnreal, mem_v_all]
    rw [h_step_result_3] at h_inner_bound_5 dist_sq_bound_2 hmul ⊢
    nlinarith
  have hle : dist h (κ • A ⊞₂ V) ≤ 0 := by nlinarith [dist_nonneg (x := h) (y := κ • A ⊞₂ V)]
  exact dist_le_zero.mp hle

end spectral_character_approximation.cone_evaluation_bounds
