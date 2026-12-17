import Proofs.weight_bounded_vanishing
import Proofs.growth_bound_predicates_2
import Proofs.height_reduction_step
import Proofs.schwarz_lemma_root_of_unity
import Proofs.orthogonality_approximation
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.Sc]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.J
open Matrix Complex Filter Topology Metric automorphic_forms_lie_algebra.B almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.P almost_complex_lattice_automorphic.transfer_structure_congruence.Ab almost_complex_lattice_automorphic.transcendence_flatness_framework.P
open almost_complex_lattice_automorphic.W (prime_span_is_prime derivation_as_end Int is_good_basis irreducibility_and_nonzero theta_functoriality commutant_of_lie_element cartan_matrix_condition embedding_data_automorphic_transfer_framework p_adic_norm_formula section_data compatible_subring_structure symplectic_structure isomorphism_intertwining number_field_height_bounds_2 integrality_conditions_main over_morphism_component_properties denominators_bounded_by)
open almost_complex_lattice_automorphic.group_action_analytic_solution (chart_data_structure)
open almost_complex_lattice_automorphic.transfer_structure_congruence.polynomial_vanishing_transfer (cons_vector_def eval_pair_in)
open almost_complex_lattice_automorphic.N.matrix_regularity_and_sqrt (analytic_at_subalgebra_matrix_regularity_and_sqrt)
open MvPolynomial (eval aeval IsHomogeneous)
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds
open matrix_quadratic_form_bounds (ex)
variable {D : data_bundle_almost_complex_lattice_automorphic} {M k : ℕ} {f : vec_2 D.n ℝ → ℂ} {x y : vec_2 D.n ℝ}
theorem height_bound_inductive_step_bounded_type_annihilators (main_prop_holds_height_reduction : fast_growing_bounds_algebraic.W.height_reduction.main_prop_statement_height_reduction) (cn : image_density_property) (tr : lie_algebra_padic_definitions) (proper_subgroup_existence : isomorphism_existence) (nd : number_field_height_bounds_2) {D₀ : data_bundle_almost_complex_lattice_automorphic} (s₀ : irreducibility_and_nonzero D₀) (n : ℕ) : fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.root_system_parameters ((fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds D₀).tower_le_prod (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds n)) (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.tower_10_pow_100 3) fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds fun (c : ℕ) => ∀ (D : data_bundle_almost_complex_lattice_automorphic) ι (X Z k : ℕ) f, irreducibility_and_nonzero D →
    D.n ≤ n → theta_functoriality D₀ D ι X X → 0 < k → f ∈ D.tempered_analytic_functions → (∀ y ∈ D.X, p_adic_norm_formula D k f y ≤ 1) → ∀ x, section_data D Z x →
      ∃ y, section_data D ((X + 2) ^ c) y ∧ p_adic_norm_formula D k f x ≤ (X + Z + 2) ^ (c * k) * p_adic_norm_formula D k f y := .up (.search_step_with_A (j := 892) (height_reduction_step cn tr proper_subgroup_existence nd s₀ n) fun R _ s =>
  ⟨fast_growing_bounds_algebraic.A 892 R, le_refl (fast_growing_bounds_algebraic.A 892 R), fast_growing_bounds_algebraic.W.height_reduction.height_reduction_step main_prop_holds_height_reduction (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.property_iff.1 s.1) s.2 s₀⟩)
theorem vanishing_set_bound_for_holomorphic_functions (iterate_ack_four_le_ack_six : matrix_quadratic_form_bounds.height_bound_thue_siegel) (n : ℕ) : fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.root_system_parameters (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds n) (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.tower_10_pow_100 3) fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds fun (C : ℕ) => ∀ e ≤ n, ∀ m : ℕ, ∃ E : Finset (Fin e → ℂ), ↑E ⊆ ball (0 : Fin e → ℂ) 1 ∧
    E.card ≤ C * (m + 1) ^ e ∧ ∀ (f : (Fin e → ℂ) → ℂ) (s : ℝ), DifferentiableOn ℂ f (ball 0 1) → (∀ x ∈ E, f x = 0) →
      (∀ x ∈ ball 0 1, ‖f x‖ ≤ s) → ∀ x, ‖x‖ ≤ 1 / 4 → ‖f x‖ ≤ s * (1 / 2) ^ m := ⟨((n + 9) * (n + 9)) ^ n, fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.valuation_growth_bounds_2.vanishing_set_decay_bound n⟩
theorem main_combinatorial_result (main_prop_holds_height_reduction : fast_growing_bounds_algebraic.W.height_reduction.main_prop_statement_height_reduction) (ch : N.arc_relation_property) (lv : F.theta_abelian_variety_heights) (le_H_plus_one_times_pi : F.gram_matrix_determinant) (cn : image_density_property) (block_embed : assignment_family) (extract_witness_from_existential_bounded_field_degree_framework : vanishing_implies_zero_property) (co : graded_finite_generation.covering_condition_graded_module_integrality) (iterate_ack_four_le_ack_six : matrix_quadratic_form_bounds.height_bound_thue_siegel) : main_hypotheses_collect := by
  intro tr norm_le_of_product_norm_le _ nu hl proper_subgroup_existence coefficient_true_branch col_dot_symm nd conditional_select matrix_entry_bound_conjTranspose D₀ s₀ n
  obtain ⟨c₁, H₁⟩ := height_bound_inductive_step_bounded_type_annihilators main_prop_holds_height_reduction cn tr proper_subgroup_existence nd s₀ n
  obtain ⟨c₂, -, H₂⟩ := nu n
  obtain ⟨c₃, p₃, H₃⟩ := hl n
  obtain ⟨c₄, H₄⟩ := coefficient_true_branch n
  obtain ⟨h_witness_32, x_exists_3⟩ := col_dot_symm n
  obtain ⟨c₆, x_def⟩ := conditional_select n
  obtain ⟨c7_nonneg, h_norm_ratio_bound⟩ := matrix_entry_bound_conjTranspose n
  obtain ⟨h_c_3, iterate_bound⟩ := vanishing_set_bound_for_holomorphic_functions iterate_ack_four_le_ack_six n
  obtain ⟨lam_times_minkowski_nonneg, h_rho_structure⟩ : fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.rho_structure fun W => W + (W + 3) ^ h_witness_32 := .of_exists_and_bound <| show rho_structure _ from by pb
  obtain ⟨e, he⟩ : fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.rho_structure fun V => ((V + 1 + (V ^ c₁ + 4 * c₃)) ^ c7_nonneg * h_c_3) ^ 2 * ((lam_times_minkowski_nonneg * c₁ + c₂ + 2) * ((V + (V + 1) ^ c₄) ^ c₆ + 1) *
    (2 * n + 1)) ^ (2 * n) * (2 * (V + ((V + (V + 1) ^ c₄) ^ c₆ + 1))) := .of_exists_and_bound <| show rho_structure _ from by pb
  refine ⟨e, fun D ι X k j f s_iota_equals_s_e_iota hn quarter_min a li => le_trans ?_ (Nat.mul_le_mul_right _ (he (X + 2) (by omega)))⟩
  have dt := quarter_min.2.2.2.2.1
  have i_two_ge_one : D.matroid_isomorphism D 1 := (show int_vec_to_rat (1 : gl_int D.n) = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one) ▸
    (lv D 3).2 1 (group_action_analytic_solution.polynomial_data_structure.membership_implies_condition (D.tag_of 3).one_mem)
  have bounded_of_succ : ∀ B, 0 < B → denominators_bounded_by B (1 : sq_matrix D.n ℚ) := fun B p => ⟨1, one_pos, p, fun i j => by rw [one_apply]; split_ifs <;> simp⟩
  have l1 : filtration_pair D (D.tag_of 3) 1 := ⟨le_rfl, by simp, by simp⟩
  obtain ⟨y₁, -, t₁, -⟩ := H₄ D X hn s_iota_equals_s_e_iota dt 1 1 _ i_two_ge_one (bounded_of_succ 1 one_pos) (X_in_W_level_set.ge zero_mem_V)
  beta_reduce
  obtain ⟨u₀, u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero⟩ := x_def D X hn s_iota_equals_s_e_iota dt _ ((X + 2 + (X + 2 + 1) ^ c₄) ^ c₆ + 1) y₁ 1 0 t₁
    (le_add_right (congrArg (· ^ c₆) (add_right_comm _ _ _)).le) (by simp) (by simp)
  have matrix_right_inverse : 1 < (X + 2 + (X + 2 + 1) ^ c₄) ^ c₆ + 1 := Nat.succ_lt_succ (by positivity)
  generalize (X + 2 + (X + 2 + 1) ^ c₄) ^ c₆ + 1 = k₀ at u1 double_submodule_via_product triple_product_of_t_minus_one_is_zero matrix_right_inverse ⊢
  have u4 : u₀ y₁ ≠ 0 := fun z => by
    have := triple_product_of_t_minus_one_is_zero y₁ ⟨t₁.1, by rw [sub_self, zero_dotProduct]; positivity⟩
    have q := one_lt_pow₀ ((Nat.one_lt_cast (α := ℝ)).2 matrix_right_inverse) three_ne_zero
    simp only [z, zero_mul, zero_div, ContinuousLinearMap.zero_apply, sub_zero, zero_sub, norm_neg, norm_one] at this
    exact this.not_gt ((div_lt_one (one_pos.trans q)).2 q)
  have h_snd_bound := extract_witness_from_existential_bounded_field_degree_framework D k₀ u₀ (by omega) ⟨c₆ ^ 2, fun y m => by
    rw [← Real.sq_sqrt (show 0 ≤ inner_product_of_Z_up D y ^ k₀ from pow_nonneg (norm_nonneg _) _), ← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)) (double_submodule_via_product y m) 2⟩
  obtain ⟨s, s1, s2⟩ := h_norm_ratio_bound D X hn s_iota_equals_s_e_iota dt _ 1 ((X + 2) ^ c₁ + 4 * c₃) l1
  have : ∀ p ∈ D.X, ∃ β χ, matrix_inverse_data c₃ D 1 p (d := derivation_as_end D) β χ := fun p m => by
    obtain ⟨d, -, e, h⟩ := H₃ D hn 1 p ⟨⟨⟨by simp, by simp⟩, by simp⟩, mul_one _, one_mulVec _, m⟩
    obtain rfl := e rfl
    exact h
  choose! β χ hc using this
  have en : derivation_as_end D ≤ n := (Nat.div_le_self _ _).trans ((rank_le_height _).trans hn)
  have w_of_EE_identity := Nat.lt_pow_succ_log_self one_lt_two (X + (k + k₀) + 2)
  have w_of_WEx_identity := Nat.pow_log_le_self 2 (X + (k + k₀) + 1).succ_ne_zero
  generalize Nat.log 2 (X + (k + k₀) + 2) = l at w_of_EE_identity w_of_WEx_identity
  have K0 : 0 < k + k₀ := by omega
  obtain ⟨E, -, e2, g_inverse_lipschitz⟩ := iterate_bound _ en (((l + 1) * lam_times_minkowski_nonneg * c₁ + c₂ + 1) * (k + k₀))
  refine composite_natural_number_bound_bounded_type_annihilators (l := l + 1) en (le_trans (not_lt.1 fun lt => ?_) ((Nat.mul_le_mul (s1.trans_eq (congrArg (· ^ c7_nonneg) (by ring))) e2).trans_eq
    (mul_assoc _ _ _).symm)) (((Nat.add_le_add_left K0 _).trans_eq (add_one_mul _ _).symm).trans ((Nat.mul_le_mul
      (show _ ≤ (lam_times_minkowski_nonneg * c₁ + c₂ + 2) * (l + 1) by nlinarith [Nat.zero_le (c₂ * l)]) (show _ ≤ k₀ * (k + 1) by nlinarith)).trans_eq
        (by ring))) (by rw [pow_succ]; nlinarith [Nat.zero_le (X * k), Nat.zero_le (k₀ * k)])
  obtain ⟨u, hu, i, hi⟩ := Fintype.not_linearIndependent_iff.1 fun q : LinearIndependent ℂ fun i (p : s × E) => f i (χ p.1.1.2 p.2) =>
    lt.not_ge (by simpa using q.fintype_card_le_finrank)
  have g : D.symplectic_change_of_basis 3 k fun x => ∑ i, u i * f i x := equivariant_function_characterization_filtered_ring_approximation.1 (linear_combination_of_bounded_functions (fun i => bounded_type_from_larger_group le_rfl (a i)) u)
  obtain ⟨x₀, m₀, n₀⟩ : ∃ x ∈ D.X, (∑ i, u i * f i x) * u₀ x ≠ 0 := by
    by_contra! z
    exact (divisor_x_is_variable le_H_plus_one_times_pi _ g.1 _ u1.1 z).elim (fun q => hi (Fintype.linearIndependent_iff.1 li u (funext fun x =>
      (Finset.sum_apply _ _ _).trans (q _ x.2)) i)) fun q => u4 (q _ t₁.1)
  obtain ⟨z, f1, f2, x, m, l_fixes_vector_c⟩ := normalize_weight_above_half cn (bounded_fn_mul g u1) (class_from_div3 ch cn block_embed co (bounded_fn_mul g u1) (graded_finite_generation.divisibility_mul_product_graded_module_integrality block_embed three_pos g h_snd_bound)) m₀ n₀
  have v0 : ∀ p ∈ s, ∀ a ∈ E, (z • fun x => (∑ i, u i * f i x) * u₀ x) (χ p.2 a) = 0 := fun p o a o' => mul_eq_zero_of_right _
    (mul_eq_zero_of_left ((Finset.sum_apply _ _ _).symm.trans (congrFun hu (⟨p, o⟩, ⟨a, o'⟩))) _)
  generalize (z • fun x => (∑ i, u i * f i x) * u₀ x) = F at f1 f2 l_fixes_vector_c v0
  obtain ⟨y, t, q⟩ := H₁ D ι X _ _ F s_iota_equals_s_e_iota hn quarter_min K0 f1.1 f2 x (by_contra fun twisted_coeval_term => (l_fixes_vector_c.trans_le (x_exists_3 D X hn s_iota_equals_s_e_iota dt _ 1 1 1 _ 1 F l1 i_two_ge_one
    (mul_one _) (bounded_of_succ 1 one_pos) K0 (bounded_type_from_larger_group le_rfl f1) (fun y m => f2 y m.1) x (X_in_W_level_set.ge m) twisted_coeval_term)).not_gt (by
      rw [Nat.cast_one]; linarith [Real.exp_neg_one_lt_d9]))
  obtain ⟨γ, i, p, hp, -, -, cl⟩ := s2 1 y i_two_ge_one (bounded_of_succ _ (by omega)) (X_in_W_level_set.ge t.1).2 (bound_monotone_standard_approximation_transfer t (Nat.le_add_right _ _))
  have := unit_avoidance_subset cn norm_le_of_product_norm_le (fun x m y m' => let h := H₂ D hn x m y m'; ⟨h.1, h.2.1, h.2.2.1⟩) (hc _ cl.1) f1.1 f2 (fun r d => g_inverse_lipschitz _ r d
    fun a o => by rw [matrix_map_subtype, v0 p hp a o, zero_mul, zero_div]) (group_action_preserves_subset (group_action_analytic_solution.polynomial_data_structure.membership_implies_condition i) t.1)
      ((mul_le_mul_of_nonneg_left cl.2 c₃.cast_nonneg).trans (by
        have : (1 : ℝ) ≤ c₃ := Nat.one_le_cast.2 p₃
        have := Nat.cast_nonneg (α := ℝ) ((X + 2) ^ c₁)
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, div_pow, one_pow, mul_one_div, div_le_iff₀ (by positivity)]
        nlinarith))
  rw [equivariant_value_invariance cn f1 i t.1] at this
  refine (l_fixes_vector_c.trans_le (q.trans (mul_le_mul_of_nonneg_left this (by positivity)))).not_ge (exponential_product_inequality (by positivity) ?_ K0)
  rw [pow_mul]
  exact_mod_cast le_trans (by beta_reduce; rw [show X + (k + k₀) + 2 + 3 = X + 1 + 1 + (k + k₀) + 1 + 2 by ring]; omega)
    ((h_rho_structure (X + (k + k₀) + 2) (by omega)).trans (Nat.pow_le_pow_left w_of_EE_identity.le _))
end almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.J
