module

public import Proofs.one_point_gauss_lift

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space
open matrix_step_filtration_foundations
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
variable {M : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M}
open full_equivalence_data
namespace one_point_action_gl_transform
def onepoint_action (u w : finsupp_zmod_p p) (s : OnePoint (ZMod p)) : finsupp_zmod_p p := s.elim w fun t => u + t • w
theorem euler_factorial_mod_p_valuation (v : finsupp_zmod_p p) : param_to_point v = onepoint_action (e p 0) (lmap_domain_finsupp nat_succ_embedding v) := by
  funext s; cases s <;> rfl
theorem one_point_to_sequence : one_point_to_finsupp = onepoint_action (e p 0) (e p 1) := by funext s; cases s <;> rfl
theorem euler_factorial_zero_eval : param_to_point (e p 0) = one_point_to_finsupp := by funext s; cases s <;> simp [param_to_point, one_point_to_finsupp]
theorem at_zero_is_e0 : one_point_to_finsupp ((0 : ZMod p) : OnePoint (ZMod p)) = e p 0 := by simp [one_point_to_finsupp]
theorem galois_commutes_with_one_point_action_gl_transform (g : eventually_basis_fixing_subgroup p) (u w : finsupp_zmod_p p) (s) :
    g.1 (onepoint_action u w s) = onepoint_action (g.1 u) (g.1 w) s := by
  cases s <;> simp [onepoint_action]
theorem valuation_of_euler_factorial_zero (v : finsupp_zmod_p p) : dual_eval_map p 0 (lmap_domain_finsupp nat_succ_embedding v) = 0 := by
  simp only [dual_eval_map, lmap_domain_finsupp, Finsupp.lapply_apply, Finsupp.lmapDomain_apply]
  exact Finsupp.mapDomain_of_notMem_range _ _ (by simp [nat_succ_embedding])
theorem euler_factorial_nonzero_on_nonzero {v : finsupp_zmod_p p} (boolean_component_weight : v ≠ 0) (s) : param_to_point v s ≠ 0 := by
  cases s with
  | infty => exact fun h => boolean_component_weight (shift_embedding_injective nat_succ_embedding (h.trans (map_zero _).symm))
  | coe t => exact fun h => by simpa [param_to_point, valuation_of_euler_factorial_zero] using congrArg (dual_eval_map p 0) h
theorem galois_element_from_unit_valuation {u : finsupp_zmod_p p} {i : ℕ} (h : dual_eval_map p i u = 1) :
    ∃ g : eventually_basis_fixing_subgroup p, g.1 (e p 0) = u := by
  obtain ⟨g, hg⟩ := eventually_basis_fixing_subgroup.exists_extension_mod_p_pow (n := 1) ![u] ![dual_eval_map p i]
    (fun j => by fin_cases j; exact basis_vector_is_finite_support i)
    (fun j k => by fin_cases j; fin_cases k; simpa using h)
  exact ⟨g, by simpa using (hg 0).1⟩
theorem galois_element_at_one_point (s : OnePoint (ZMod p)) : ∃ g : eventually_basis_fixing_subgroup p, g.1 (e p 0) = one_point_to_finsupp s := by
  cases s with
  | infty => exact galois_element_from_unit_valuation (i := 1) (by simp [one_point_to_finsupp])
  | coe t => exact galois_element_from_unit_valuation (i := 0) (by simp [one_point_to_finsupp])
theorem galois_element_two_points {u w : finsupp_zmod_p p} {i k : ℕ} (h₁ : dual_eval_map p i u = 1) (h₂ : dual_eval_map p i w = 0)
    (h₃ : dual_eval_map p k u = 0) (h₄ : dual_eval_map p k w = 1) :
    ∃ g : eventually_basis_fixing_subgroup p, g.1 (e p 0) = u ∧ g.1 (e p 1) = w := by
  obtain ⟨g, hg⟩ := eventually_basis_fixing_subgroup.exists_extension_mod_p_pow (n := 2) ![u, w] ![dual_eval_map p i, dual_eval_map p k]
    (fun j => by fin_cases j <;> exact basis_vector_is_finite_support _)
    (fun j l => by fin_cases j <;> fin_cases l <;> simp [h₁, h₂, h₃, h₄])
  exact ⟨g, by simpa using (hg 0).1, by simpa using (hg 1).1⟩
private theorem zero_not_in_range_of_embedding : (0 : ℕ) ∉ Set.range nat_succ_embedding := by
  rintro ⟨n, hn⟩; simp at hn
theorem embedding_commutes_with_action_one_point_action_gl_transform (g : eventually_basis_fixing_subgroup p) (v : finsupp_zmod_p p) (s) :
    (reindex_hom_x p nat_succ_embedding g).1 (param_to_point v s) = param_to_point (g.1 v) s := by
  cases s <;> simp [param_to_point, reindex_hom_intertwines_embed, restriction_fixes_outside nat_succ_embedding g zero_not_in_range_of_embedding]
theorem one_point_has_three_distinct_elements (s : OnePoint (ZMod p)) : ∃ t u, s ≠ t ∧ s ≠ u ∧ t ≠ u := by
  cases s with
  | infty => exact ⟨(0 : ZMod p), (1 : ZMod p), by simp, by simp, by simp⟩
  | coe r => exact ⟨OnePoint.infty, (r + 1 : ZMod p), by simp, by simp, by simp⟩
theorem scaling_matrix_fixes_infinity {r : ZMod p} (hr : r ≠ 0) : ∃ γ : GL (Fin 2) (ZMod p),
    γ • (OnePoint.infty : OnePoint (ZMod p)) = OnePoint.infty ∧
      ∀ s : ZMod p, γ • (s : OnePoint (ZMod p)) = (r * s : ZMod p) := by
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![r, 0; 0, 1] (by simpa using hr), ?_,
    fun s => ?_⟩ <;> simp [OnePoint.smul_infty_eq_ite, OnePoint.smul_some_eq_ite,
      Matrix.GeneralLinearGroup.mkOfDetNeZero]
theorem inversion_matrix_exists : ∃ γ : GL (Fin 2) (ZMod p),
    γ • (OnePoint.infty : OnePoint (ZMod p)) = (0 : ZMod p) ∧
      γ • ((0 : ZMod p) : OnePoint (ZMod p)) = OnePoint.infty ∧
      ∀ s : ZMod p, s ≠ 0 → γ • (s : OnePoint (ZMod p)) = (s⁻¹ : ZMod p) := by
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, 1; 1, 0] (by simp), ?_, ?_,
    fun s hs => ?_⟩ <;> simp [OnePoint.smul_infty_eq_ite, OnePoint.smul_some_eq_ite,
      Matrix.GeneralLinearGroup.mkOfDetNeZero, *]
theorem exists_gamma_property (s : OnePoint (ZMod p)) : ∃ (g : eventually_basis_fixing_subgroup p) (γ : GL (Fin 2) (ZMod p)),
    γ • ((0 : ZMod p) : OnePoint (ZMod p)) = s ∧
      ∀ (Y : full_equivalence_data a) c, a.to_module_map g (Y.F (one_point_to_finsupp c)) = Y.F (one_point_to_finsupp (γ • c)) := by
  obtain ⟨t, u, h₁, h₂, h₃⟩ := one_point_has_three_distinct_elements ((0 : ZMod p) : OnePoint (ZMod p))
  obtain ⟨t', u', h₁', h₂', h₃'⟩ := one_point_has_three_distinct_elements s
  obtain ⟨g, γ, π, hs, -, -, hπ, -, hg⟩ := eventually_basis_fixing_subgroup.projective_triple_transitivity h₁ h₂ h₃ h₁' h₂' h₃'
  refine ⟨g, γ, by rw [← hπ, hs], fun Y c => ?_⟩
  obtain ⟨r, hr, alg_elem_in_bot_over_alg_closed⟩ := (hg c).1
  rw [Y.module_map_equiv g _ (one_point_embedding_nonzero c), alg_elem_in_bot_over_alg_closed, Y.f_map_smul r _ hr, hπ]
variable (X : full_equivalence_data a)
theorem embedding_fixes_X_f_zero (g : eventually_basis_fixing_subgroup p) : a.to_module_map (reindex_hom_x p nat_succ_embedding g) (X.f 0) = X.f 0 := by
  rw [X.module_map_equiv _ _ (basis_ne_zero_x 0), restriction_fixes_outside nat_succ_embedding g zero_not_in_range_of_embedding]
theorem embedding_fixes_X_h_zero (g : eventually_basis_fixing_subgroup p) : a.to_module_map (reindex_hom_x p nat_succ_embedding g) (X.h 0) = X.h 0 :=
  (X.module_map_eq _ _ (basis_vector_is_finite_support 0)).trans (congrArg X.H (restriction_fixes_outside_vector nat_succ_embedding g zero_not_in_range_of_embedding))
theorem swap_action_on_X_f (i k n : ℕ) : a.to_module_map (swap_as_eventually_basis_fixing_element p i k) (X.f n) = X.f (Equiv.swap i k n) :=
  (X.module_map_equiv _ _ (basis_ne_zero_x n)).trans (congrArg X.F (group_element_maps_basis _ _ n))
theorem swap_action_on_h (i k n : ℕ) : a.to_module_map (swap_as_eventually_basis_fixing_element p i k) (X.h n) = X.h (Equiv.swap i k n) :=
  (X.module_map_eq _ _ (basis_vector_is_finite_support n)).trans (congrArg X.H (group_element_maps_dual_basis _ _ n))
theorem scaling_equivariance_of_X_F {r : ZMod p} (hr : r ≠ 0) {γ : GL (Fin 2) (ZMod p)}
    (h₁ : γ • (OnePoint.infty : OnePoint (ZMod p)) = OnePoint.infty)
    (h₂ : ∀ s : ZMod p, γ • (s : OnePoint (ZMod p)) = (r * s : ZMod p)) (v : finsupp_zmod_p p) (s) :
    X.F (param_to_point (r • v) s) = X.F (param_to_point v (γ • s)) := by
  induction s using OnePoint.rec with
  | infty => rw [h₁]; simpa only [param_to_point, map_smul] using X.f_map_smul r _ hr
  | coe t => rw [h₂ t]; simp only [param_to_point, map_smul, _root_.smul_smul, mul_comm t r]
private theorem transposition_negation_identity (s : ZMod p) :
    (swap_as_eventually_basis_fixing_element p 0 1).1 (choose_preimage_of_linear_map (one_point_embedding (s : OnePoint (ZMod p)))) =
      (-1 : ZMod p) • one_point_to_finsupp ((-s : ZMod p) : OnePoint (ZMod p)) := by
  have hw : one_point_embedding (s : OnePoint (ZMod p)) = finsupp_to_character (s • e p 0 + (-1 : ZMod p) • e p 1) := by
    rw [finsupp_to_character_preserves_addition, finsupp_to_character_smul, finsupp_to_character_smul, finsupp_to_character_of_basis, finsupp_to_character_of_basis]
    simp only [one_point_embedding, neg_one_smul, sub_eq_add_neg]
  have kernel_nonzero : s • e p 0 + (-1 : ZMod p) • e p 1 ≠ 0 := fun h => by
    simpa [e] using congrArg (fun v : finsupp_zmod_p p => v 1) h
  rw [hw, choose_preimage_involutive_on_nonzero kernel_nonzero]
  simp only [swap_as_eventually_basis_fixing_element, map_add, map_smul, group_element_maps_basis, Equiv.swap_apply_left, Equiv.swap_apply_right,
    one_point_to_finsupp]
  module
private theorem dual_transposition_negation_identity (s : ZMod p) :
    twist_by_subgroup_element (swap_as_eventually_basis_fixing_element p 0 1) (finsupp_to_character (one_point_to_finsupp (s : OnePoint (ZMod p)))) =
      (-1 : ZMod p) • one_point_embedding ((-s : ZMod p) : OnePoint (ZMod p)) := by
  have boolean_component_weight : finsupp_to_character (one_point_to_finsupp (s : OnePoint (ZMod p))) = dual_eval_map p 0 + s • dual_eval_map p 1 := by
    simp only [one_point_to_finsupp, finsupp_to_character_preserves_addition, finsupp_to_character_smul, finsupp_to_character_of_basis]
  rw [boolean_component_weight]
  simp only [twist_by_subgroup_element, LinearMap.add_comp, LinearMap.smul_comp]
  have h0 := group_element_maps_dual_basis (p := p) (Equiv.swap 0 1) (swap_eventually_identity_probabilistic_independence_bounds_4 0 1) 0
  have h1 := group_element_maps_dual_basis (p := p) (Equiv.swap 0 1) (swap_eventually_identity_probabilistic_independence_bounds_4 0 1) 1
  simp only [twist_by_subgroup_element, Equiv.swap_apply_left, Equiv.swap_apply_right] at h0 h1
  simp only [swap_as_eventually_basis_fixing_element, h0, h1, one_point_embedding]
  module
theorem negation_matrix_action_on_vector {γ : GL (Fin 2) (ZMod p)}
    (h₁ : γ • (OnePoint.infty : OnePoint (ZMod p)) = OnePoint.infty)
    (h₂ : ∀ s : ZMod p, γ • (s : OnePoint (ZMod p)) = (-1 * s : ZMod p)) (s) :
    a.to_module_map (swap_as_eventually_basis_fixing_element p 0 1) (X.dual_rep.half_sum_def s) = X.half_sum_def (γ • s) := by
  have h_filter_eq : ∀ (x y : M.F) (t : ℝ≥0), a.to_module_map (swap_as_eventually_basis_fixing_element p 0 1) (t • (x ⊞₂ y)) =
      t • (a.to_module_map (swap_as_eventually_basis_fixing_element p 0 1) x ⊞₂ a.to_module_map (swap_as_eventually_basis_fixing_element p 0 1) y) := by
    intros; simp only [group_action_on_matroid.to_module_map, map_preserves_smul, map_preserves_addition_matroid_filtration_valuation]
  have h_prod_nonneg_2 : ∀ φ, is_nonzero_vanishing_eventually p φ →
      a.to_module_map (swap_as_eventually_basis_fixing_element p 0 1) (X.H φ) = X.H (twist_by_subgroup_element (swap_as_eventually_basis_fixing_element p 0 1) φ) := fun φ hφ => X.module_map_eq _ φ hφ
  simp only [full_equivalence_data.half_sum_def]
  rw [swap_F_eq X, H_eq_F X (one_point_pairing_finite_support s), h_filter_eq, h_prod_nonneg_2 _ (nonzero_finsupp_gives_nontrivial_character (one_point_embedding_nonzero s)),
    X.module_map_equiv _ _ (nontrivial_character_preimage_nonzero (one_point_pairing_finite_support s)), op_commutativity]
  induction s using OnePoint.rec with
  | infty =>
    simp only [h₁, one_point_embedding, one_point_to_finsupp, inverse_of_pairing_basis, finsupp_to_character_of_basis, swap_as_eventually_basis_fixing_element, group_element_maps_basis, group_element_maps_dual_basis,
      Equiv.swap_apply_left, Equiv.swap_apply_right]
  | coe t =>
    rw [h₂ t, neg_one_mul, transposition_negation_identity, dual_transposition_negation_identity, X.f_map_smul _ _ (by simp),
      X.h_map_smul _ _ (by simp)]
theorem holds_for_X_f (i : ℕ) : X.pairwise_condition_abbreviation 0 (X.f i) := by
  refine X.reflexive_bounded_linear_combination_extremality.equiv_relation_F_H_pairing (basis_vector_is_finite_support 0) (by simp) (basis_ne_zero_x i) ?_
  rcases eq_or_ne i 0 with rfl | hi
  · exact Or.inr ⟨1, by simp⟩
  · exact Or.inl (by simp [basis_eval_at_index_probabilistic_independence_bounds, Ne.symm hi])
theorem holds_for_X_h (i : ℕ) : X.pairwise_condition_abbreviation 0 (X.h i) := by
  refine X.reflexive_bounded_linear_combination_extremality.equiv_relation_H_H_pairing (basis_vector_is_finite_support 0) (by simp) (basis_vector_is_finite_support i) ?_
  rcases eq_or_ne i 0 with rfl | hi
  · exact Or.inr ⟨1, by simp⟩
  · exact Or.inl (by simp [basis_eval_at_index_probabilistic_independence_bounds, hi])
theorem relation_between_f0_h0_and_fi (i : ℕ) : valid_params_probabilistic_independence_bounds (X.f 0) (X.h 0) (X.f i) := X.weight_inverse_exists.witness_equivalence_under_condition.1 (holds_for_X_f X i)
theorem relation_f0_h0_hi (i : ℕ) : valid_params_probabilistic_independence_bounds (X.f 0) (X.h 0) (X.h i) := X.weight_inverse_exists.witness_equivalence_under_condition.1 (holds_for_X_h X i)
theorem v_is_v : X.pairwise_condition_abbreviation 0 X.V := X.weight_inverse_exists.between_add_closed (holds_for_X_f X 0) (holds_for_X_f X 1)
theorem pairwise_condition_holds_zero_v_prime : X.pairwise_condition_abbreviation 0 X.V' := X.weight_inverse_exists.between_add_closed (holds_for_X_h X 0) (holds_for_X_h X 1)
theorem V_Vprime_F_relation (s) : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate X.V X.V' (X.F (one_point_to_finsupp s)) := (X.reflexive_bounded_linear_combination_extremality.equivalent_pair_V_orthogonality s).2.1
theorem opposite_elements_v_v_prime_f0 : valid_params_probabilistic_independence_bounds X.V X.V' (X.f 0) :=
  X.V_V_prime_orthogonal.witness_equivalence_under_condition.1 (by simpa only [at_zero_is_e0] using V_Vprime_F_relation X (0 : ZMod p))
theorem opposite_elements_v_v_prime_h0 : valid_params_probabilistic_independence_bounds X.V X.V' (X.h 0) :=
  X.V_V_prime_orthogonal.witness_equivalence_under_condition.1 (X.reflexive_bounded_linear_combination_extremality.equivalent_pair_V_orthogonality OnePoint.infty).2.2
theorem f1_eq_h0_join_v : X.f 1 = X.h 0 ⊞₂ X.V := by
  have h := X.weight_inverse_exists.between_add_n_identity (holds_for_X_f X 1)
  rw [op_commutativity (X.f 1) (X.f 0), op_commutativity (X.f 0 ⊞₂ X.f 1) (X.h 0)] at h
  exact h.symm
theorem h1_eq_f0_join_v_prime : X.h 1 = X.f 0 ⊞₂ X.V' := by
  have h := X.weight_inverse_exists.symm.between_add_n_identity (holds_for_X_h X 1).symm
  rw [op_commutativity (X.h 1) (X.h 0), op_commutativity (X.h 0 ⊞₂ X.h 1) (X.f 0)] at h
  exact h.symm
private theorem volume_squared_identity : p_adic_norm_formula X.V ^ 2 = 2 * p_adic_norm_formula (X.f 0) ^ 2 := by
  rw [full_equivalence_data.V, norm_sq_expansion, X.F_d_equals_f0 (basis_ne_zero_x 1), X.inner_product_zero]
  ring
theorem inner_product_v_rescale_box_element_zero (s) : fin_sum_inclusion X.V (X.half_sum_def s) = 0 := by
  classical
  have h := congrArg (fun x => p_adic_norm_formula x ^ 2) (X.half_convolution_decomposition s).1
  have hl : fin_sum_inclusion (X.half_sum_def s) (X.half_sum_def s) = f_zero_distance X X / 2 := by simpa using X.reflexive_bounded_linear_combination_extremality.equivalent_pair_inner_product_formula s s
  simp only [norm_sq_expansion, norm_smul_nnreal, X.F_d_equals_f0 (one_point_embedding_nonzero s), inner_smul_right_normed_cone_structure, mul_pow,
    volume_squared_identity] at h
  rw [norm_sq_eq_sq_norm, f_zero_distance, norm_sq_eq_sq_norm] at hl
  rw [hermitian_trace_form_symmetric]
  push_cast at h
  linarith
theorem inner_product_f_s_v_eq_f0_sq (s) : fin_sum_inclusion (X.F (one_point_to_finsupp s)) X.V = p_adic_norm_formula (X.f 0) ^ 2 := by
  have hV := X.V_V_prime_orthogonal.smul (1 / 2 : ℝ≥0)
  have hx := X.V_V_prime_orthogonal.mirror_smul_pair (X.reflexive_bounded_linear_combination_extremality.equivalent_pair_V_orthogonality s).1 (1 / 2 : ℝ≥0)
  have hz := X.V_V_prime_orthogonal.mirror_smul_pair X.V_V_prime_orthogonal.mirror_point_n (1 / 2 : ℝ≥0)
  rw [← (X.half_convolution_decomposition s).1, hermitian_trace_form_symmetric, hV.additive_pairing hx hz, inner_product_v_rescale_box_element_zero, inner_smul_right_normed_cone_structure, norm_sq_eq_sq_norm, volume_squared_identity]
  push_cast
  ring
theorem inner_product_f_s_f2_zero (s) : fin_sum_inclusion (X.F (one_point_to_finsupp s)) (X.f 2) = 0 := by
  refine X.reflexive_bounded_linear_combination_extremality.equiv_F_orthogonality (LinearIndependent.pair_iff.2 fun r t h => ?_)
  have h2 : (r • one_point_to_finsupp s + t • e p 2) 2 = 0 := by rw [h]; rfl
  have hs : one_point_to_finsupp s 2 = 0 := by cases s <;> simp [one_point_to_finsupp, e]
  have ht : t = 0 := by simpa [hs, e] using h2
  subst ht
  exact ⟨by simpa [one_point_embedding_nonzero s] using h, rfl⟩
theorem inner_product_f_s_h2_zero (s) : fin_sum_inclusion (X.F (one_point_to_finsupp s)) (X.h 2) = 0 := by
  rw [X.reflexive_bounded_linear_combination_extremality.f_h_inner_product (basis_vector_is_finite_support 2) (one_point_embedding_nonzero s)]
  have hs : dual_eval_map p 2 (one_point_to_finsupp s) = 0 := by cases s <;> simp [one_point_to_finsupp, basis_eval_at_index_probabilistic_independence_bounds]
  simp [hs]

end one_point_action_gl_transform
end entropy_decomposition_determinant.probabilistic_independence_bounds
