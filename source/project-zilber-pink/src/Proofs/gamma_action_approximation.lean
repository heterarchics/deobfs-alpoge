import Proofs.iterated_power_inequalities
import Proofs.level3_conjugation_embedding
import Proofs.equivariant_homomorphism
import Proofs.orthogonality_matrix_construction
import Proofs.scalar_mul_congruence
import Proofs.ad_kernel_subalgebra
import Proofs.lie_algebra_closure_action
import Proofs.lie_algebra_ad_stability
import Proofs.bounded_lattice_approximation_2

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.approximation_valuation_bounds
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation almost_complex_lattice_automorphic.descent_approximation_framework.filtered_ring_approximation gl_scaling_invariance
open W (multiplicative_submultiplicative integrality_conditions_main denominators_bounded_by)

variable {D : data_bundle_almost_complex_lattice_automorphic}

theorem action_preserves_set_approximation_valuation_bounds_2 {γ : gl_int D.n} (h : γ ∈ D.tag_of 3) {y : vec_2 D.n ℝ} (m : y ∈ D.X) : multiplicative_action_instance γ y ∈ D.X :=
  of_equals γ y ▸ (gamma_in_level3_implies h).2.2.2 y m
theorem annihilator_preserved_under_mul_vec_lin {α : sq_matrix D.n ℚ} (a : D.matroid_isomorphism D α) {U : nat_le_mul_class D.n} (h : D.shift_deriv U = ⊥) :
    D.shift_deriv (U.map α.mulVecLin) = ⊥ := by
  refine eq_bot_iff.2 (Submodule.span_le.2 ?_)
  rintro _ ⟨_, ⟨x, m, rfl⟩, _, ⟨x', m', rfl⟩, rfl⟩
  have e : ad D.L ℚ x *ᵥ x' = 0 := (Submodule.mem_bot ℚ).1 (h ▸ Submodule.subset_span ⟨x, m, x', m', rfl⟩)
  change ad D.L ℚ (α *ᵥ x) *ᵥ (α *ᵥ x') ∈ (⊥ : nat_le_mul_class D.n)
  rw [mulVec_mulVec, ← a.2.2.1 x, ← mulVec_mulVec, e, mulVec_zero]
  exact Submodule.zero_mem _
theorem property_preserved_under_gamma_action {γ : gl_int D.n} (h : γ ∈ D.tag_of 3) {x : vec_2 D.n ℝ} (c : D.matrix_entrywise_bounded_analytic x) : D.matrix_entrywise_bounded_analytic (multiplicative_action_instance γ x) := by
  have a := gamma_in_level3_implies h
  obtain ⟨-, -, -, m, -⟩ := f_property D D (map_int_to_rat γ) _ x a (strong_implies_weak_condition (projection_satisfies_relation c.1))
  refine ⟨action_preserves_set_approximation_valuation_bounds_2 h c.1, ?_⟩
  rw [← of_equals]
  change D.shift_deriv (D.minimal_sub_object (map_to_real_x (map_int_to_rat γ) *ᵥ x)) = ⊥
  rw [m]
  exact annihilator_preserved_under_mul_vec_lin a c.2
theorem pairwise_product_vanishes_in_submodule {y : vec_2 D.n ℝ} (c : D.matrix_entrywise_bounded_analytic y) {U : nat_le_mul_class D.n} (a : D.good_sequence_properties U y)
    (hU : ∀ x ∈ U, ∀ x' ∈ U, ad D.L ℚ x *ᵥ x' ∈ D.minimal_sub_object y) : ∀ x ∈ U, ∀ x' ∈ U, ad D.L ℚ x *ᵥ x' = 0 := by
  have le : D.minimal_sub_object y ≤ U := sInf_le ⟨a.2.1, a.2.2⟩
  have monomial_product_foundations : y ∈ real_span_lie (D.minimal_sub_object y) := (projection_satisfies_relation c.1).2.2
  have ad_orthogonality : ∀ b ∈ D.minimal_sub_object y, ∀ b' ∈ D.minimal_sub_object y, ad D.L ℚ b *ᵥ b' = 0 := fun b m b' m' =>
    (Submodule.mem_bot ℚ).1 (c.2 ▸ Submodule.subset_span ⟨b, m, b', m', rfl⟩)
  have z : ∀ b ∈ D.minimal_sub_object y, b ⬝ᵥ transpose_relation D.L ℚ *ᵥ b = 0 → b = 0 := fun b m e =>
    almost_complex_lattice_automorphic.transfer_structure_congruence.adjoint_kernel_and_exponential_coordinate_bounds.norm_zero_implies_element_zero (almost_complex_lattice_automorphic.transfer_structure_congruence.adjoint_kernel_and_exponential_coordinate_bounds.positive_form_kernel_trivial c.1 (trivial_action_on_orthogonal_complement c.2 y monomial_product_foundations _ (coe_mem_real_span m)) (by
      rw [almost_complex_lattice_automorphic.transfer_structure_congruence.fixed_subfield_def, bounded_lattice_approximation.dot_prod_coe_commute, e, Rat.cast_zero]))
  have s1 : ∀ b ∈ D.minimal_sub_object y, ∀ x ∈ U, ad D.L ℚ b *ᵥ x = 0 := fun b m x hx => by
    have graded_alg_hom_iterated := hU b (le m) x hx
    refine z _ graded_alg_hom_iterated ?_
    rw [ad_skew_orthogonality, ad_orthogonality b m _ graded_alg_hom_iterated, mulVec_zero, dotProduct_zero, neg_zero]
  intro x hx x' hx'
  have admissible_from_relation := hU x hx x' hx'
  refine z _ admissible_from_relation ?_
  rw [ad_skew_orthogonality, ad_antisymmetric_simultaneous_diagonalization_lie, s1 _ admissible_from_relation x hx, neg_zero, mulVec_zero, dotProduct_zero, neg_zero]
theorem approximation_property_under_field_map {F : ℕ → ℕ} (g : fast_growing_structure F) {R : ℕ} {y : vec_2 D.n ℝ} (s : bounded_integral_element_bounded_integrality D R) (sp : multiplicative_submultiplicative D R y) {α : sq_matrix D.n ℚ}
    (a : D.matroid_isomorphism D α) (q : neighborhood_structure R α) (q' : neighborhood_structure R α⁻¹) : multiplicative_submultiplicative D (iterate_99 F R) (integrality_conditions_main α y) := by
  have bounded_of_succ : ∀ β : sq_matrix D.n ℚ, neighborhood_structure R β → denominators_bounded_by R.factorial β := fun β h =>
    ⟨R.factorial, Nat.factorial_pos R, le_rfl, fun i j => Nat.dvd_factorial (β i j).den_pos (prop_implies_succ (h i j)).1⟩
  refine descent_approximation_framework.transfer_data_structure_weight_decomposition_proximity.approximation_level_monotone (descent_approximation_framework.transfer_data_structure_weight_decomposition_proximity.scaled_by_alpha_centralizer_extension_3 a (bounded_of_succ α q) (bounded_of_succ _ q') sp) ?_
  have f_preserves_bound := s.1
  have f1 : R.factorial ≤ A 1 R := A_factorial_bound f_preserves_bound le_rfl
  have f2 : R.factorial ^ 2 ≤ A 2 R := nat_poly_bound_growth_bound_predicates f_preserves_bound f1 (ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide))
  have l_fixes_vector_c : R * R.factorial ^ 2 ≤ A 3 R := filter_mul_step f_preserves_bound (base_three_property_automorphism_valuation_transfer le_rfl) (up f2)
  have bracket_mul_vec_commute_phi : R * R.factorial ^ 2 * R.factorial ≤ A 4 R := filter_mul_step f_preserves_bound l_fixes_vector_c (up f1)
  have e : F R ≤ iterate_99 F R := A_compose_function_bound g (j := 0) (by decide)
  exact (up bracket_mul_vec_commute_phi (by decide : 4 ≤ 9)).trans ((g.le R).trans e)
theorem existence_of_gamma_with_approximation {F : ℕ → ℕ} (g : fast_growing_structure F) (red : fast_growing_bounds_algebraic.self_referential_property F) (at_5 : basis_existence_decomposition.separable_element F) (field_special_element_in_closure : almost_complex_lattice_automorphic.F.special_element_in_closure) {R : ℕ} {y : vec_2 D.n ℝ}
    (s : bounded_integral_element_bounded_integrality D R) (sp : multiplicative_submultiplicative D R y) : ∃ γ ∈ D.tag_of 3, irreducible_triple_structure.main_structure_valuation_subgroup_factorization D (iterate_99 F R) (multiplicative_action_instance γ y) := by
  obtain ⟨coefficient_true_branch, zero_is_weight_approximation_proportionality, N, hN, U, hA, hU, den⟩ := sp
  have Y_main : y ∈ D.X := coefficient_true_branch.1
  have c : D.matrix_entrywise_bounded_analytic y := ((field_special_element_in_closure D).2.1 y Y_main).2 zero_is_weight_approximation_proportionality
  have ad_orthogonality := pairwise_product_vanishes_in_submodule c hA hU
  obtain ⟨γ, hγ, gamma_existence_2⟩ := (red D R s).1 y Y_main
  have property_N := gamma_in_level3_implies_L_property hγ
  obtain ⟨h_sqrt_eight, -, -⟩ := bounded_lattice_approximation.transpose_2 field_property_instance f_property property_N (strong_implies_weak_condition hA)
  have den' := bounded_lattice_approximation.map_preserves_dependence property_N den
  choose v boolean_component_weight using fun i => den'.2 (Pi.single i 1)
  have pr : D.projection_structure_step_filtration_projection (U.map (int_vec_to_rat γ).mulVecLin) N (of v)ᵀ :=
    matrix_construction_from_orthogonality den'.1 v fun i => ⟨(boolean_component_weight i).1, fun x m => by simpa only [single_map_id] using (boolean_component_weight i).2 x m⟩
  have monomial_inverse_map := (red D (F R) (monotone_in_rank_bound s (eval_le_constant_bound g R))).2.1 _ (multiplicative_action_instance γ y) N (of v)ᵀ gamma_existence_2 h_sqrt_eight pr
  have K1 : 1 ≤ F (F R) * R ^ 2 := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero
    (Nat.pos_iff_ne_zero.1 (lt_of_lt_of_le (by decide) ((s.1.trans (eval_le_constant_bound g R)).trans (eval_le_constant_bound g _))))
    (pow_ne_zero 2 (Nat.pos_iff_ne_zero.1 (lt_of_lt_of_le (by decide) s.1))))
  have vb : ∀ i j, |(of v)ᵀ i j| ≤ ((F (F R) * R ^ 2 : ℕ) : ℤ) := fun i j => (monomial_inverse_map i j).trans (by
    push_cast; gcongr)
  have scaled_sum_in_span : U.map (int_vec_to_rat γ).mulVecLin ≤ Submodule.span ℚ {w ∈ U.map (int_vec_to_rat γ).mulVecLin | basis_existence_decomposition.vector_weight_support (F (F R) * R ^ 2) w} := by
    intro x m
    have triangular_action_conditions : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 den.1.ne'
    refine (Submodule.smul_mem_iff _ triangular_action_conditions).1 ?_
    have col : ∀ j, cast_vec_int_to_rat ((of v)ᵀ *ᵥ Pi.single j 1) ∈ {w ∈ U.map (int_vec_to_rat γ).mulVecLin | basis_existence_decomposition.vector_weight_support (F (F R) * R ^ 2) w} :=
      fun j => ⟨(pr.2 _).1, fun i => tower_exp_and_integral_bounds.alpha_k_is_integer (by simpa using vb i j) K1⟩
    have e : (N : ℚ) • x = ∑ j, x j • cast_vec_int_to_rat ((of v)ᵀ *ᵥ Pi.single j 1) := by
      refine sub_eq_zero.1 (bounded_lattice_approximation.lie_module_property h_sqrt_eight (sub_mem (Submodule.smul_mem _ _ m)
        (sum_mem fun j _ => Submodule.smul_mem _ _ (pr.2 _).1)) fun z u => ?_)
      rw [show (N : ℚ) • x = ∑ j, x j • (N : ℚ) • cast_vec_int_to_rat (Pi.single j 1 : vec_2 D.n ℤ) by
        simp only [single_map_id, smul_comm (x _), ← Finset.smul_sum, ← pi_eq_sum_univ'], ← Finset.sum_sub_distrib, sum_dotProduct]
      exact Finset.sum_eq_zero fun j _ => by rw [← smul_sub, smul_dotProduct, (pr.2 _).2 z u, smul_zero]
    rw [e]
    exact sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span (col j))
  have sl : basis_existence_decomposition.bounded_by_s_class (F (F R) * R ^ 2 + R) D.L := ⟨s.1.trans le_add_self,
    ⟨s.2.1.1.trans le_add_self, fun i k m => (s.2.1.2 i k m).trans (Nat.cast_le.2 le_add_self)⟩⟩
  have bounded_sum_ind : basis_existence_decomposition.bounded_sum_inductive (F (F R) * R ^ 2 + R) (U.map (int_vec_to_rat γ).mulVecLin) :=
    scaled_sum_in_span.trans (Submodule.span_mono fun w h => ⟨h.1, fun i => tower_exp_and_integral_bounds.denominator_monotone (h.2 i) le_self_add⟩)
  have h_obtain : D.good_sequence_properties (U.map (int_vec_to_rat γ).mulVecLin) (multiplicative_action_instance γ y) := ⟨h_sqrt_eight.1, h_sqrt_eight.2.1, bounded_lattice_approximation.span_membership_under_map hA.2.2⟩
  have hom : ∀ x, int_vec_to_rat γ * ad D.L ℚ x = ad D.L ℚ (int_vec_to_rat γ *ᵥ x) * int_vec_to_rat γ := (gamma_in_level3_implies hγ).2.2.1
  have ad_projection : U.map (int_vec_to_rat γ).mulVecLin ≤ D.exists_commute (U.map (int_vec_to_rat γ).mulVecLin) := by
    rintro _ ⟨w, hw, rfl⟩
    refine mem_iff_ad_zero.2 ?_
    rintro _ ⟨u, hu, rfl⟩
    change ad D.L ℚ (int_vec_to_rat γ *ᵥ u) *ᵥ (int_vec_to_rat γ *ᵥ w) = 0
    rw [mulVec_mulVec, ← hom u, ← mulVec_mulVec, ad_orthogonality u hu w hw, mulVec_zero]
  have e2_matrix_product := ((at_5 D _ (U.map (int_vec_to_rat γ).mulVecLin) (U.map (int_vec_to_rat γ).mulVecLin) sl).2.2.2 bounded_sum_ind).2.2.2.2.1 _ h_obtain ad_projection
  have Q : growth_param_conditions (F (F R)) := (s.1.trans (eval_le_constant_bound g R)).trans (eval_le_constant_bound g _)
  have height_zero_real : R ≤ A 0 (F (F R)) := (eval_le_constant_bound g R).trans (eval_le_constant_bound g _)
  have r2 : R ^ 2 ≤ A 1 (F (F R)) := nat_poly_bound_growth_bound_predicates Q height_zero_real (ring_hom_agreement_on_vanishing_elements Q (by decide))
  have minimum_exponential_sum_implies_zero_derivative : F (F R) * R ^ 2 ≤ A 2 (F (F R)) := filter_mul_step Q (base_three_property_automorphism_valuation_transfer le_rfl) (up r2)
  have fin24_to_fin4_integer_table : F (F R) * R ^ 2 + R ≤ A 3 (F (F R)) := ad Q minimum_exponential_sum_implies_zero_derivative (up height_zero_real)
  have etale_lifting_2 : F (F (F R) * R ^ 2 + R) ≤ F (F (F (F R))) := g.mono ((up fin24_to_fin4_integer_table (by decide : 3 ≤ 9)).trans (g.le _))
  have invariant_poly_extension : F (F (F (F R))) ≤ iterate_99 F R := bound_witness g (i := 4) (j := 0) le_rfl
  exact ⟨γ, hγ, property_preserved_under_gamma_action hγ c, fun j => tower_exp_and_integral_bounds.denominator_monotone (e2_matrix_product j.1) (etale_lifting_2.trans invariant_poly_extension)⟩
theorem main_result_with_hypothesis_approximation_valuation_bounds_2 (field_special_element_in_closure : almost_complex_lattice_automorphic.F.special_element_in_closure) : conditional_property_c := fun F g red at_5 D R y s sp =>
  ⟨existence_of_gamma_with_approximation g red at_5 field_special_element_in_closure s sp, fun _ a q q' => approximation_property_under_field_map g s sp a q q'⟩
theorem main_result_unconditional_approximation_valuation_bounds_2 : conditional_property_c := main_result_with_hypothesis_approximation_valuation_bounds_2 (f_property_from_hypotheses lie_algebra_property_instance lie_instance)
end fast_growing_bounds_algebraic.approximation_valuation_bounds
