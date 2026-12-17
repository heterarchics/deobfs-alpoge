module

public import Proofs.one_point_embedding_gl
public import Proofs.euler_factorial_one_point

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M}
open full_equivalence_data
namespace one_point_action_gl_transform
def of_mem_x (X : full_equivalence_data a) (j : ℕ) (c : pair_with_step_bound M) (v : finsupp_zmod_p p) : M.F :=
  (lift_to_probabilistic_independence_bounds fun s => X.F (param_to_point v s)).proj_map_x j (0 : K) c
structure field_sieve_data (X : full_equivalence_data a) (j : ℕ) (c : pair_with_step_bound M) (η : ℝ) : Prop where
  inv : ∀ g, a.to_module_map (reindex_hom_x p nat_succ_embedding g) c.z = c.z ∧ a.to_module_map (reindex_hom_x p nat_succ_embedding g) c.z' = c.z'
  transitive_via : ∀ x, X.pairwise_condition_abbreviation 0 x → step_function_structure_entropy_decomposition_determinant.good_matrix_predicate c.z c.z' x
  Z_satisfies_relation : dist (((chain_threshold_structure.main_conclusion_under_induction K p).Q j)⁻¹ • c.z) (X.f 0) ≤ η
  conjugation_integrality_conclusion : dist (((chain_threshold_structure.main_conclusion_under_induction K p).Q j)⁻¹ • c.z') (X.h 0) ≤ η
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem respects_equivalence_one_point_action_gl_transform {n n' m m' : M.F} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n') (h' : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair m m') (e : n = m)
    (e' : n' = m') (j θ ϱ) : choose_valuation_data p h j θ ϱ = choose_valuation_data p h' j θ ϱ := by subst e e'; rfl
omit [Infinite K] [Algebra (ZMod p) K] in
theorem approximation_data_exists_one_point_action_gl_transform (hM : M.lift_sum_formula = 1) (X : full_equivalence_data a) (j : ℕ) {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1)
    (ϱ : ℕ) : field_sieve_data X j (choose_valuation_data p X.weight_inverse_exists j θ ϱ) (dist (X.f 0) ((X.f 0).is_rat_trunc ϱ) + 2 / p ^ j) := by
  have hQ : (chain_threshold_structure.main_conclusion_under_induction K p).Q j = (p : ℝ≥0) ^ j := Nat.cast_pow p j
  have hd := distance_bound_scaled_components (p := p) X.weight_inverse_exists j θ ϱ hM hθ
  refine ⟨fun g => ?_, fun x => relation_preserved_under_construction_probabilistic_independence_bounds X.weight_inverse_exists j θ ϱ, hQ ▸ hd.1, hQ ▸ hd.2⟩
  have h' := (map_preserves_relation_matroid_filtration_valuation (a.hom (reindex_hom_x p nat_succ_embedding g)) (a.theta_log_map _ Unit)).2 X.weight_inverse_exists
  have hc := homomorphism_commutes_with_construction (p := p) X.weight_inverse_exists j θ ϱ _ _ h'
  rw [respects_equivalence_one_point_action_gl_transform h' X.weight_inverse_exists (embedding_fixes_X_f_zero X g) (embedding_fixes_X_h_zero X g)] at hc
  exact ⟨hc.1.symm, hc.2.symm⟩
variable (X : full_equivalence_data a) (j : ℕ) (c : pair_with_step_bound M)
theorem equals_composition : of_mem_x X j c (e p 0) = (lift_to_probabilistic_independence_bounds fun s => X.F (one_point_to_finsupp s)).proj_map_x j (0 : K) c := by
  rw [of_mem_x, euler_factorial_zero_eval]
theorem weight_sum_identity_one_point_action_gl_transform : p_adic_norm_formula X.compose_with_map = norm_at_infty fun s => X.F (one_point_to_finsupp s) := rfl
theorem invariant_under_scalar_mult {r : ZMod p} (hr : r ≠ 0) (v : finsupp_zmod_p p) : of_mem_x X j c (r • v) = of_mem_x X j c v := by
  obtain ⟨γ, h₁, h₂⟩ := scaling_matrix_fixes_infinity hr
  rw [of_mem_x, of_mem_x, funext (scaling_equivariance_of_X_F X hr h₁ h₂ v), ← embed_zero_teichmuller_lift_aggregation (K := K) (p := p),
    cocycle_gl_action_equivariance (fun s => X.F (param_to_point v s)), h₂, mul_zero]
theorem proj_eq_X_proj : (of_mem_x X j c (e p 0)).measure_m_equals_opaque_constant = X.compose_with_map.measure_m_equals_opaque_constant := by
  rw [equals_composition, cocycle_value_at_infinity]; rfl
theorem norm_eq_X_norm : p_adic_norm_formula (of_mem_x X j c (e p 0)) = p_adic_norm_formula X.compose_with_map := by
  rw [equals_composition, preserves_norm]; rfl
theorem is_zero_one_point_action_gl_transform : (of_mem_x X j c (e p 0)).step_mean = 0 := by
  have hs : X.compose_with_map.step_mean = 0 := by
    change (evaluate_at_infty (fun s => X.F (one_point_to_finsupp s)) OnePoint.infty).step_mean = 0
    rw [valuation_sum_decomposition_one_point_action_gl_transform]
    exact Finset.sum_eq_zero fun s _ => X.F_d_vanishes (one_point_embedding_nonzero s)
  rw [← hs]; simp only [step_function_structure_entropy_decomposition_determinant.step_mean, proj_eq_X_proj]
theorem dist_preserved_under_construction (A : ℝ≥0) : dist (of_mem_x X j c (e p 0)) ((of_mem_x X j c (e p 0)).is_rat_trunc A) =
    dist X.compose_with_map (X.compose_with_map.is_rat_trunc A) := by
  have h₁ := step_function_structure_entropy_decomposition_determinant.soft_threshold_distance_squared A (of_mem_x X j c (e p 0))
  have h₂ := step_function_structure_entropy_decomposition_determinant.soft_threshold_distance_squared A X.compose_with_map
  rw [proj_eq_X_proj] at h₁
  exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).mp (h₁.trans h₂.symm)
theorem sum_bound_under_homomorphism (θ : ℝ) (ϱ : ℕ) (φ : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom N.tomatroid_structure_entropy_decomposition_determinant_4)
    (hφ : ∀ A : M.Sub Unit, finite_strict_complete_distance.theta_log_map (M := N) (φ.app Unit A) = finite_strict_complete_distance.theta_log_map A) {n n' : N.F}
    (hn : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n')
    (hk : ∀ x, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n n' (finite_strict_complete_distance.lift_filter_from_submodule φ hφ x)) : ∑ s, fin_sum_inclusion (finite_strict_complete_distance.lift_filter_from_submodule φ hφ (X.F (one_point_to_finsupp s))) n ≤
      fin_sum_inclusion (finite_strict_complete_distance.lift_filter_from_submodule φ hφ (of_mem_x X j (choose_valuation_data p X.weight_inverse_exists j θ ϱ) (e p 0))) n := by
  obtain ⟨c', hz, hz'⟩ := pair_transport_exists (choose_valuation_data p X.weight_inverse_exists j θ ϱ) φ hφ
  have hc := (relation_symmetric_exchange c'.weight_inverse_exists hn (hz ▸ hk _) (hz' ▸ hk _)).1
  rw [equals_composition, commutes_with_morphism _ j _ _ φ hφ c' hz hz']
  exact sum_norm_bound_via _ j _ hc
namespace field_sieve_data
variable {X j c} {η : ℝ} (h : field_sieve_data X j c η)
include h
theorem action_commutes_with_construction_approximation_error_bounds_2 (g : eventually_basis_fixing_subgroup p) {v : finsupp_zmod_p p} (boolean_component_weight : v ≠ 0) :
    a.to_module_map (reindex_hom_x p nat_succ_embedding g) (of_mem_x X j c v) = of_mem_x X j c (g.1 v) := by
  rw [of_mem_x, of_mem_x, group_action_on_matroid.to_module_map, commutes_with_morphism _ j _ c _ _ c (h.inv g).1.symm (h.inv g).2.symm]
  congr 2
  funext s
  rw [← embedding_commutes_with_action_one_point_action_gl_transform]
  exact X.module_map_equiv _ _ (euler_factorial_nonzero_on_nonzero boolean_component_weight s)
theorem to_nat_primrec {Z : M.F} (one_point_weighted_sum_probabilistic_independence_bounds : X.pairwise_condition_abbreviation 0 Z) :
    ∑ s, fin_sum_inclusion (X.F (one_point_to_finsupp s)) Z ≤ fin_sum_inclusion (of_mem_x X j c (e p 0)) Z := by
  rw [equals_composition]; exact sum_norm_bound_via _ j _ (h.transitive_via Z one_point_weighted_sum_probabilistic_independence_bounds)
theorem weight_additive_on_sum : fin_sum_inclusion (of_mem_x X j c (e p 0)) X.V = (p + 1) * p_adic_norm_formula (X.f 0) ^ 2 ∧
    valid_params_probabilistic_independence_bounds X.V X.V' (of_mem_x X j c (e p 0)) := by
  have hk := eval_sum_decomposition_one_point_action_gl_transform (z := fun s => X.F (one_point_to_finsupp s)) j (0 : K) X.V_V_prime_orthogonal
    (V_Vprime_F_relation X) (h.transitive_via _ (v_is_v X)) (h.transitive_via _ (pairwise_condition_holds_zero_v_prime X))
  rw [equals_composition]
  exact ⟨by rw [hk.1, Finset.sum_congr rfl fun s _ => inner_product_f_s_v_eq_f0_sq X s, one_point_zmod_sum_const], hk.2.2⟩
omit [Infinite K] [Algebra (ZMod p) K] in
theorem approximation_H0_inequality {y : M.F} (hy : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate c.z c.z' y) :
    codimension_irreducible_component_dimension_3 (X.f 0) (X.h 0) y ≤ 2 * η * p_adic_norm_formula y := by
  set q := ((chain_threshold_structure.main_conclusion_under_induction K p).Q j)⁻¹
  have hq : fin_sum_inclusion y (q • c.z) + fin_sum_inclusion y (q • c.z') = 0 := by
    rw [inner_smul_right_normed_cone_structure, inner_smul_right_normed_cone_structure, ← mul_add, (c.weight_inverse_exists.bilinear_form_tau_equivalence y).1 hy, mul_zero]
  have d₁ := (le_abs_self _).trans ((cross_inner_product_approx y (q • c.z) (X.f 0)).trans
    (mul_le_mul_of_nonneg_left h.Z_satisfies_relation (norm_nonneg_normed_cone_structure_3 y)))
  have d₂ := (le_abs_self _).trans ((cross_inner_product_approx y (q • c.z') (X.h 0)).trans
    (mul_le_mul_of_nonneg_left h.conjugation_integrality_conclusion (norm_nonneg_normed_cone_structure_3 y)))
  change -(fin_sum_inclusion y (X.f 0) + fin_sum_inclusion y (X.h 0)) ≤ 2 * η * p_adic_norm_formula y
  linarith
theorem bilinear_bound_at_constructed : codimension_irreducible_component_dimension_3 (X.f 0) (X.h 0) (of_mem_x X j c (e p 0)) ≤ 2 * η * p_adic_norm_formula X.compose_with_map := by
  rw [← norm_eq_X_norm X j c]
  exact h.approximation_H0_inequality (by rw [equals_composition]; exact martingale_type_via_monotone_linear_growth.proj_map_integrality (lift_to_probabilistic_independence_bounds fun s => X.F (one_point_to_finsupp s)) j _ c)
theorem f1_decomposition : fin_sum_inclusion (of_mem_x X j c (e p 0)) (X.f 1) =
    fin_sum_inclusion (of_mem_x X j c (e p 0)) (X.h 0) + (p + 1) * p_adic_norm_formula (X.f 0) ^ 2 := by
  rw [f1_eq_h0_join_v X, valid_params_probabilistic_independence_bounds.additive_pairing X.V_V_prime_orthogonal (opposite_elements_v_v_prime_h0 X) h.weight_additive_on_sum.2, h.weight_additive_on_sum.1]
theorem bilinear_f1_eq_f0 : codimension_irreducible_component_dimension_3 (X.f 1) (X.h 1) (of_mem_x X j c (e p 0)) =
    codimension_irreducible_component_dimension_3 (X.f 0) (X.h 0) (of_mem_x X j c (e p 0)) := by
  have hV := h.weight_additive_on_sum.2
  change -(_ + _) = -(_ + _)
  rw [f1_eq_h0_join_v X, h1_eq_f0_join_v_prime X, valid_params_probabilistic_independence_bounds.additive_pairing X.V_V_prime_orthogonal (opposite_elements_v_v_prime_h0 X) hV,
    valid_params_probabilistic_independence_bounds.additive_pairing ((op_commutativity _ _).trans X.V_V_prime_orthogonal) (opposite_elements_v_v_prime_f0 X).symm hV.symm]
  unfold valid_params_probabilistic_independence_bounds at hV
  linarith
theorem bilinear_f2_nonpositive : codimension_irreducible_component_dimension_3 (X.f 2) (X.h 2) (of_mem_x X j c (e p 0)) ≤ 0 := by
  have hn : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (X.f 2) (X.h 2) := X.F_H_compatibility (basis_vector_is_finite_support 2) (by simp)
  have hk := eval_sum_decomposition_one_point_action_gl_transform (z := fun s => X.F (one_point_to_finsupp s)) j (0 : K) hn
    (fun s => (hn.bilinear_form_tau_equivalence _).2 (by rw [inner_product_f_s_f2_zero, inner_product_f_s_h2_zero, add_zero]))
    (h.transitive_via _ (holds_for_X_f X 2)) (h.transitive_via _ (holds_for_X_h X 2))
  rw [equals_composition]; change -(_ + _) ≤ 0; rw [hk.2.2, neg_zero]
omit [Infinite K] [Algebra (ZMod p) K] in
theorem s_nonneg : 0 ≤ η := dist_nonneg.trans h.Z_satisfies_relation
theorem phi_from_scaled (i : ℕ) (hi : i ≤ 2) :
    codimension_irreducible_component_dimension_3 (X.f i) (X.h i) (of_mem_x X j c (e p 0)) ≤ 2 * η * p_adic_norm_formula X.compose_with_map := by
  interval_cases i
  · exact h.bilinear_bound_at_constructed
  · exact h.bilinear_f1_eq_f0.le.trans h.bilinear_bound_at_constructed
  · exact h.bilinear_f2_nonpositive.trans (mul_nonneg (mul_nonneg zero_le_two h.s_nonneg) (norm_nonneg_normed_cone_structure_3 _))
theorem abs_sum_minus_norm_sq_bound :
    |fin_sum_inclusion (of_mem_x X j c (e p 0)) (X.f 0) + fin_sum_inclusion (of_mem_x X j c (e p 0)) (X.f 1) -
      (p + 1) * p_adic_norm_formula (X.f 0) ^ 2| ≤ 2 * η * p_adic_norm_formula X.compose_with_map := by
  have d₀ := h.bilinear_bound_at_constructed
  unfold codimension_irreducible_component_dimension_3 at d₀
  have hle := X.weight_inverse_exists.determinant_increases_distance (of_mem_x X j c (e p 0))
  rw [h.f1_decomposition, abs_le]; constructor <;> linarith
end field_sieve_data
theorem independent_of_s_one_point_action_gl_transform (Y : full_equivalence_data a) (s : OnePoint (ZMod p)) :
    martingale_type_via_monotone_linear_growth.derivation_image (proportional_entries_from p s) (Y.F (one_point_to_finsupp s)) (lift_to_probabilistic_independence_bounds fun s => X.F (one_point_to_finsupp s)) =
      martingale_type_via_monotone_linear_growth.derivation_image (0 : K) (Y.f 0) (lift_to_probabilistic_independence_bounds fun s => X.F (one_point_to_finsupp s)) := by
  classical
  obtain ⟨g, γ, hγ, alg_hom_result⟩ := exists_gamma_property (a := a) s
  have hY := alg_hom_result Y ((0 : ZMod p) : OnePoint (ZMod p))
  rw [at_zero_is_e0, hγ] at hY
  have h_separation_4 : (lift_to_probabilistic_independence_bounds fun t => X.F (one_point_to_finsupp t)).hom (a.hom g) (a.theta_log_map g Unit) =
      (lift_to_probabilistic_independence_bounds fun t => X.F (one_point_to_finsupp t)).gamma_order_equiv (γ.map (algebraMap (ZMod p) K)) := by
    rw [← aggregation_commutes_with_hom, ← aggregation_gl_action_equivariance]
    exact congrArg lift_to_probabilistic_independence_bounds (funext fun t => alg_hom_result X t)
  rw [← hY, group_action_on_matroid.to_module_map, ← hγ, is_rat_int_smul, ← (martingale_type_via_monotone_linear_growth.gl_action_invariance_martingale_evaluation_projection_properties_3 _
    (lift_to_probabilistic_independence_bounds fun t => X.F (one_point_to_finsupp t)) _ _ _).2.2, ← h_separation_4, martingale_type_via_monotone_linear_growth.beta_homomorphism_invariance, embed_zero_teichmuller_lift_aggregation]
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem dist_eq_of_f_zero_eq {Y : full_equivalence_data a} (hY : X.pairwise_condition_abbreviation 0 (Y.f 0)) (s : OnePoint (ZMod p)) :
    dist (X.F (one_point_to_finsupp s)) (Y.F (one_point_to_finsupp s)) = p_adic_norm_formula (Y.f 0 ⊞₂ X.h 0) := by
  obtain ⟨g, γ, hγ, alg_hom_result⟩ := exists_gamma_property (a := a) s
  rw [← hγ, ← alg_hom_result, ← alg_hom_result, at_zero_is_e0, group_action_on_matroid.to_module_map, group_action_on_matroid.to_module_map, (linear_map_is_isometry _ _).dist_eq]
  have e := valid_params_probabilistic_independence_bounds.shift_preserves_distance_orthogonal_shift_algebra ((op_commutativity _ _).trans X.weight_inverse_exists) (valid_params_probabilistic_independence_bounds.symm ((X.weight_inverse_exists.bilinear_form_tau_equivalence _).1 hY))
    (zero_mem_congruence_set_proved X.weight_inverse_exists).symm
  rw [show X.f 0 ⊞₂ X.h 0 = 0 from X.weight_inverse_exists] at e
  rw [dist_comm, ← e]; rfl
variable {X j c} in
theorem field_sieve_data.projection_2 {η : ℝ} (h : field_sieve_data X j c η) {Y : full_equivalence_data a} (hY : X.pairwise_condition_abbreviation 0 (Y.f 0)) :
    Y.scaled_length ≤ X.scaled_length + 2 * (p + 1) * fin_sum_inclusion (of_mem_x X j c (e p 0)) (Y.f 0 ⊞₂ X.h 0) +
      2 * ((p + 1) * p_adic_norm_formula (Y.f 0 ⊞₂ X.h 0)) ^ 2 + 4 * (p + 1) * η * p_adic_norm_formula X.compose_with_map := by
  have env := ((holds_for_embedding_data fun s => X.F (one_point_to_finsupp s)).S_squared_difference_bound (holds_for_embedding_data fun s => Y.F (one_point_to_finsupp s))).2
  simp only [martingale_type_via_monotone_linear_growth.filtered_ring_structure_witt_verschiebung_filtration, sum_over_one_point_K_via_embedding, embedding_eval_at_s, independent_of_s_one_point_action_gl_transform, dist_eq_of_f_zero_eq X hY, one_point_zmod_sum_const, of_eq_one_point_action_gl_transform,
    ← weight_sum_identity_one_point_action_gl_transform] at env
  have g₁ := martingale_type_via_monotone_linear_growth.main_potential_bound (ξ := lift_to_probabilistic_independence_bounds fun s => X.F (one_point_to_finsupp s)) (j := j)
    (s := (0 : K)) (c := c) (Y.f 0)
  rw [projection_fixes_agreement_point c (h.transitive_via _ hY), ← equals_composition, hermitian_trace_form_symmetric] at g₁
  have g₂ := (martingale_type_via_monotone_linear_growth.sup_norm_lipschitz_z (lift_to_probabilistic_independence_bounds fun s => X.F (one_point_to_finsupp s)) (0 : K)
    (((chain_threshold_structure.main_conclusion_under_induction K p).Q j)⁻¹ • c.z) (X.f 0)).trans (mul_le_mul_of_nonneg_right h.Z_satisfies_relation (norm_nonneg_normed_cone_structure_3 _))
  rw [of_eq_one_point_action_gl_transform, ← weight_sum_identity_one_point_action_gl_transform] at g₂
  have g₃ := (le_abs_self _).trans ((cross_inner_product_approx (of_mem_x X j c (e p 0))
    (Y.f 0 ⊞₂ ((chain_threshold_structure.main_conclusion_under_induction K p).Q j)⁻¹ • c.z') (Y.f 0 ⊞₂ X.h 0)).trans
    (mul_le_mul_of_nonneg_left ((shift_preserves_distance_orthogonal_shift_algebra _ _ _ _).trans (by simpa using h.conjugation_integrality_conclusion))
      (norm_nonneg_normed_cone_structure_3 _)))
  rw [norm_eq_X_norm] at g₃
  have hp : (0 : ℝ) ≤ p + 1 := by positivity
  change p_adic_norm_formula Y.compose_with_map ^ 2 ≤ p_adic_norm_formula X.compose_with_map ^ 2 + _ + _ + _
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add (add_le_add g₁ g₂) g₃) hp]
end one_point_action_gl_transform
end entropy_decomposition_determinant.probabilistic_independence_bounds
