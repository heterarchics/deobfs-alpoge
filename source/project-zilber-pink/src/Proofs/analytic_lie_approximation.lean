import Proofs.lie_algebra_growth_bounds
import Proofs.commutator_identity_transfer
import Proofs.compatible_pair_action
import Proofs.good_pair_theta_series
set_option autoImplicit false
noncomputable section
section
namespace theta_series_lie_algebra.height_bounds_and_theta_series_approximation.growth_bound_def
open Matrix Complex matrix_quadratic_form_bounds Filter Topology Metric
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (upper_triangle_function sym transcendence_flatness_framework extend_action upper_to_real_block coord_is_special conjugate_by_gamma_group_action_analytic_solution)
open matrix_quadratic_form_bounds.number_theoretic_transfer (shift_le_out bounded_by_iterated relation_path_of_length weight_split_data compatible_family_truncated_gauge_approximation sub_module_closure_inductive Eqv conjugated_representation)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open matrix_quadratic_form_bounds.number_theoretic_transfer.G
theorem integral_point_approximation_diophantine_bounded_span (delta_eq_difference : good_uniformization_hypotheses.s_unit_equation_bound) (choice_cp_log_q_bound : analytic_coordinate_subalgebra) (le_H_plus_one_times_pi : gram_matrix_determinant) (lie_algebra_decomp : axiom_dimension_formula) (existence_bound_lie_auxiliary : gaussian_sum_period_domain.lie_algebra_growth_bound_property) (sum_bounded_by_next_growth : number_theoretic_transfer.lie_algebra_invariant_vector_bound) (paired_weight_bracket_h_e_op_o : number_theoretic_transfer.analytic_bound_property)
    (main_hypothesis_set_four_conjunction : number_theoretic_transfer.submonoid_closure_vanishing) : group_action_T_set_property := by
  intro g r R₀ hF₀
  obtain ⟨κ, k₁, hκ⟩ := existence_bound_lie_auxiliary g 1 one_pos R₀ hF₀.tower_one_lower_bound hF₀.b_matrix_equality_from_gamma (by
    rw [inv_one]; exact Nat.one_le_cast.2 (le_trans (by norm_num) hF₀.tower_one_lower_bound))
  obtain ⟨C, k₂, hC, hT⟩ := sum_bounded_by_next_growth g R₀ hF₀.tower_one_lower_bound hF₀.b_matrix_equality_from_gamma
  obtain ⟨cF, k₃, hF⟩ := paired_weight_bracket_h_e_op_o g R₀ hF₀.tower_one_lower_bound hF₀.b_matrix_equality_from_gamma
  obtain ⟨c₂, k₄, h₂⟩ := main_hypothesis_set_four_conjunction g R₀ hF₀.tower_one_lower_bound hF₀.b_matrix_equality_from_gamma
  obtain ⟨e, h5_witness, he⟩ := approximation_growth_bounds.exists_nat_ceil_dominates_power C (2 * κ + 4)
  refine ⟨(e + 1) * (2 * cF + 1 + c₂), (by
    have index_three := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.up (k := 13) k₁)
    have bound_iterated := fun j => approximation_growth_bounds.abs_le_iterated_F.le_of_le_R (j := j) (zero_le_one.trans hC) (approximation_growth_bounds.le_E_up_real (k := 13) k₂)
    have k_leq_R_bound := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.up (k := 13) k₃)
    have card_le_two_pow_T := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.up (k := 13) k₄)
    refine approximation_growth_bounds.up (approximation_growth_bounds.approximate_function (k := 13) hF₀.tower_one_lower_bound ?_)
    rw [h5_witness]
    repeat' first
      | with_reducible exact index_three _
      | with_reducible exact bound_iterated _
      | with_reducible exact k_leq_R_bound _
      | with_reducible exact card_le_two_pow_T _
      | with_reducible apply approximation_growth_bounds.Le.add
      | with_reducible apply approximation_growth_bounds.Le.mul
      | with_reducible apply approximation_growth_bounds.Le.pow
      | with_reducible apply approximation_growth_bounds.Le.le_factorial
      | with_reducible apply approximation_growth_bounds.Le.max
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.nat_ceil_bound_bounded_arithmetic_instances_3
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.bounded_of_le
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.add
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.mul
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.pow
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.max
      | (apply approximation_growth_bounds.Le.self_2; decide)
      | (apply approximation_growth_bounds.abs_le_iterated_F.self_2; norm_num; done)), ?_⟩
  clear k₁ k₂ k₃ k₄ h5_witness hF₀
  intro Γ _ ρ π 𝒯 A B ε N 𝔥 𝔮 T₀ F hA hB hN hS exists_integer_valued_element_sharing_kernel hq h0 hm hb hact adic_complete_add_hom_zero hε P_holds_for_algebra_map
  have top_divides_y0 : ∀ τ, matrix_quadratic_form_bounds.good_sequence_properties 𝔥 τ → matrix_quadratic_form_bounds.compatible_tau_lie 𝔥 τ := fun τ h => ((lie_algebra_decomp g τ).2.1 𝔥 h).1
  have a0 := hq _ h0
  obtain ⟨N', hD, hN'⟩ := (hκ 𝔥 _ (top_divides_y0 _ a0)).2 N (by positivity) fun x hx => Submodule.span_mono (by
    rintro y ⟨h1, z, h2, h3⟩
    exact ⟨h1, z, h3.symm, fun i j => by exact_mod_cast h2 i j⟩) (exists_integer_valued_element_sharing_kernel hx)
  obtain ⟨v, boolean_component_weight⟩ := ((le_H_plus_one_times_pi g 𝔥 _ (top_divides_y0 _ a0)).2.2.2.1 N').1 hD
  have x1 : B ≤ B ^ (e + 1) := le_self_pow₀ (by linarith) (Nat.succ_ne_zero _)
  have card_le_two_pow_T : shift_le_out (B ^ (e + 1)) v := by
    refine bound_mono_real ((hT 𝔥 _ N' v (top_divides_y0 _ a0) boolean_component_weight).2.2.1 B (by linarith) hb.2.2.1)
      (le_trans ?_ ((he B hB).trans (pow_le_pow_right₀ (by linarith) (Nat.le_succ _))))
    have : (N' : ℝ) ≤ B ^ (2 * κ) := by
      rw [pow_mul]; exact hN'.trans (pow_le_pow_left₀ (by positivity) (by nlinarith) κ)
    rw [pow_add, ← mul_assoc]
    gcongr
  rw [pow_mul] at P_holds_for_algebra_map
  generalize B ^ (e + 1) = X at x1 card_le_two_pow_T P_holds_for_algebra_map
  have hX : 2 ≤ X := hB.trans x1
  obtain ⟨Φ, hΦ, field_element_property_2⟩ := hF (number_theoretic_transfer.int_to_real_matrix v)
  have hw : ∀ T ∈ extended_siegel_domain g r, good_uniformization_hypotheses.restrict_upper (delta_i T) ∈ transcendence_flatness_framework g ∧ upper_to_real_block (good_uniformization_hypotheses.restrict_upper (delta_i T)) = cast_to_complex (delta_i T) := fun T hT => by
    have e1 := (delta_eq_difference g).1 (delta_i T) hT.2
    exact ⟨by change sym _ ∈ symm_implies g; rw [e1]; exact hT.2, congrArg cast_to_complex e1⟩
  have key := h₂ Γ (fun _ => π) 𝒯 A X (X ^ cF * (X ^ cF * X * ε)) v F hA hX
    (fun γ hγ => ⟨bound_mono_real (hS γ hγ).1 x1, bound_mono_real (hS γ hγ).2 x1⟩) card_le_two_pow_T _ hm (bound_mono_real hb.2.2.1 x1)
    (hT 𝔥 _ N' v (top_divides_y0 _ a0) boolean_component_weight).1 (le_trans (le_of_eq (by ring)) P_holds_for_algebra_map) fun γ ⟨L, w_of_EE_identity, w_of_WEx_identity⟩ => by
      obtain ⟨bound_iterated, k_leq_R_bound⟩ := adic_complete_add_hom_zero γ ⟨L, w_of_EE_identity.trans (by nlinarith), w_of_WEx_identity⟩
      rw [← hact, ← (hw _ bound_iterated.1).2]
      refine ((field_element_property_2 _ (hw _ bound_iterated.1).1).2 X _ hX (by rw [(hw _ bound_iterated.1).2]; exact bound_mono_real bound_iterated.2.2.1 x1)).2 fun p q => ?_
      refine k_leq_R_bound (fun T => Φ (good_uniformization_hypotheses.restrict_upper (delta_i T)) p q) _
        (fun T hT => (hΦ p q).comp (differentiable_pi.2 fun a => hT _ _))
        (fun T hT => ((field_element_property_2 _ (hw _ hT.1).1).2 X X hX (by rw [(hw _ hT.1).2]; exact bound_mono_real hT.2.2.1 x1)).1
          (entrywise_bound_int_cast_iff.2 card_le_two_pow_T) p q) fun T h => ?_
      rw [(field_element_property_2 _ (hw _ h.1).1).1 (by rw [(hw _ h.1).2]; exact (hT 𝔥 _ N' v (top_divides_y0 _ (hq T h)) boolean_component_weight).1)]
      rfl
  intro τ hτ
  obtain ⟨-, -, d1, d2, -⟩ := (lie_algebra_decomp g _).2.1 𝔥 a0
  exact (d2 _).1 ((d1 _).2 ⟨F.mem τ hτ false, a0.2.1,
    ((choice_cp_log_q_bound g).2.2.1 𝔥 _).1 ((hT 𝔥 _ N' v (top_divides_y0 _ a0) boolean_component_weight).2.2.2.1 _ (key τ hτ))⟩)
end theta_series_lie_algebra.height_bounds_and_theta_series_approximation.growth_bound_def
end
section
namespace theta_series_lie_algebra.height_bounds_and_theta_series_approximation.growth_bound_def
open Matrix Complex matrix_quadratic_form_bounds Filter Topology Metric
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (upper_triangle_function sym transcendence_flatness_framework extend_action upper_to_real_block coord_is_special conjugate_by_gamma_group_action_analytic_solution)
open matrix_quadratic_form_bounds.number_theoretic_transfer (shift_le_out bounded_by_iterated relation_path_of_length weight_split_data compatible_family_truncated_gauge_approximation sub_module_closure_inductive Eqv conjugated_representation)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open matrix_quadratic_form_bounds.number_theoretic_transfer.G
theorem secondary_submodule_character_bound (l1 : inverse_sq_list) (choice_q_H_pi_bound : symplectic_action_axiom) (double_poly_map : symplectic_embedding_axioms) (ad_J_is_idempotent_cubed : orbit_decomposition_axioms) (adm : membership_characterization_diophantine_bounded_span) (finsupp_of_tuple : analytic_continuation_at_level_six) (matrix_entry_bound_bounded_approximation_properties_2_3 : matrix_bound_condition) : submodule_character_bound := by
  intro g r R₀ hF₀
  obtain ⟨e₁, k₁, h₁⟩ := matrix_entry_bound_bounded_approximation_properties_2_3 g r R₀ hF₀
  obtain ⟨e₂, k₂, h₂⟩ := finsupp_of_tuple (fin_g_coproduct g) (Fin r) R₀ hF₀.tower_one_lower_bound (by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; exact hF₀.c (by omega) (by omega))
  obtain ⟨e₃, k₃, h₃⟩ := finsupp_of_tuple (Fin r) (Fin r) R₀ hF₀.tower_one_lower_bound (by
    rw [Fintype.card_fin]; exact hF₀.c (by omega) (by omega))
  obtain ⟨e₄, k₄, h₄⟩ := approximation_growth_bounds.exists_nat_ceil_dominates_power (Fintype.card (fin_g_coproduct g) + Fintype.card (Fin r)) 0
  refine ⟨(1 + e₁ + 2 * e₂ + 2 * e₃ + e₄) * 21, (by
    have index_three := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.up (k := 11) k₁)
    have bound_iterated := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.up (k := 11) k₂)
    have k_leq_R_bound := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.up (k := 11) k₃)
    have card_le_two_pow_T := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.le_R_implies_le_E 11 hF₀.b_matrix_equality_from_gamma)
    have block_matrix_assembly := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.le_R_implies_le_E 11 hF₀.r)
    refine approximation_growth_bounds.up (approximation_growth_bounds.approximate_function (k := 11) hF₀.tower_one_lower_bound ?_)
    rw [k₄, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    repeat' first
      | with_reducible exact index_three _
      | with_reducible exact bound_iterated _
      | with_reducible exact k_leq_R_bound _
      | with_reducible exact card_le_two_pow_T _
      | with_reducible exact block_matrix_assembly _
      | with_reducible apply approximation_growth_bounds.Le.add
      | with_reducible apply approximation_growth_bounds.Le.mul
      | with_reducible apply approximation_growth_bounds.Le.pow
      | with_reducible apply approximation_growth_bounds.Le.le_factorial
      | with_reducible apply approximation_growth_bounds.Le.max
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.nat_ceil_bound_bounded_arithmetic_instances_3
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.bounded_of_le
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.add
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.mul
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.pow
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.max
      | (apply approximation_growth_bounds.Le.self_2; decide)
      | (apply approximation_growth_bounds.abs_le_iterated_F.self_2; norm_num; done)), ?_⟩
  clear k₁ k₂ k₃ k₄ hF₀
  rintro B ε N q v₀ s₀ 𝔥 U L 𝔮 T₀ γ hB hN ⟨hq, h_rat_between, hs₀, boolean_component_weight, hs, ht, hj, -, sU, conjugation_linear_map_matrix_conjugation_and_sylvester_2⟩ h0 hγ ⟨⟨hT₁, -, j_invariant_shifted_product, -⟩, adic_complete_add_hom_zero⟩ hA hcomm hε P_holds_for_algebra_map
  obtain ⟨P, p1, p2, two_pow_le_ack_three⟩ := h₁ 𝔥 U _ B hB hA j_invariant_shifted_product ht.2.2.1
  have up : ∀ k ≤ 1 + e₁ + 2 * e₂ + 2 * e₃ + e₄, B ^ k ≤ B ^ (1 + e₁ + 2 * e₂ + 2 * e₃ + e₄) :=
    fun k hk => pow_le_pow_right₀ (by linarith) hk
  have shift_two : ∀ e : ℕ, ((N : ℝ) + 2) ^ e ≤ B ^ (2 * e) := fun e => by
    rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) (by nlinarith) e
  have x1 := up 1 (by omega)
  have c0_prime_bound := up e₁ (by omega)
  have n0_times_c0_cubed_bound := (shift_two e₂).trans (up _ (by omega))
  have delta_le_v0_times_two_pow_T := (shift_two e₃).trans (up _ (by omega))
  have n_is_positive_choice_cardinality_bounds := (h₄ B hB).trans (up _ (by omega))
  rw [pow_mul] at P_holds_for_algebra_map
  rw [pow_one] at x1
  rw [pow_zero, mul_one] at n_is_positive_choice_cardinality_bounds
  generalize B ^ (1 + e₁ + 2 * e₂ + 2 * e₃ + e₄) = X at x1 c0_prime_bound n0_times_c0_cubed_bound delta_le_v0_times_two_pow_T n_is_positive_choice_cardinality_bounds P_holds_for_algebra_map
  have hX : 2 ≤ X := hB.trans x1
  have hg : (Fintype.card (fin_g_coproduct g) : ℝ) ≤ X := le_trans (le_add_of_nonneg_right (by positivity)) n_is_positive_choice_cardinality_bounds
  have hr : (Fintype.card (Fin r) : ℝ) ≤ X := le_trans (le_add_of_nonneg_left (by positivity)) n_is_positive_choice_cardinality_bounds
  have hg' : (g : ℝ) ≤ X := le_trans (by simp) hg
  have hqX : (q : ℝ) ≤ X := le_trans (by exact_mod_cast h_rat_between) (hN.trans x1)
  have small : ∀ k ≤ 20, ¬ 1 ≤ X ^ k * ε := fun k hk h => by
    have a1 := mul_le_mul_of_nonneg_right ((double_pow_le_next_pow_diophantine_bounded_span hX k).trans
      (pow_le_pow_right₀ (by linarith) (show k + 1 ≤ 21 by omega))) hε
    linarith
  have hc : (scale_integer_matrix q s₀).IsSymm := (hs₀.map _).smul _
  have ad := adm g r _ _ 𝔥 U L 𝔮 hc ht hj
  have hfb := fun T (hT : galois_sum_bound_prop B T) => height_bound_matrix_operations hX hg hr (P := fun j k => le_pow_base_bound (P j k)) (T := T)
    (fun j k a b => by
      have : ‖le_pow_base_bound (P j k) a b‖ = ‖P j k a b‖ := by simp [le_pow_base_bound, ← Rat.norm_cast_real]
      rw [this, pow_one]
      exact ((two_pow_le_ack_three j k).1 a b).trans c0_prime_bound)
    (matrix_entry_bound_diophantine_bounded_span hq boolean_component_weight (hN.trans x1)) (matrix_entry_bound_diophantine_bounded_span hq hs (hN.trans x1)) (bound_mono_real hT.2.1 (by rwa [pow_one]))
  have hem := polynomial_maps_are_polynomials (fun j k => le_pow_base_bound (P j k)) (le_pow_base_bound (scale_integer_matrix q v₀)) (le_pow_base_bound (scale_integer_matrix q s₀))
  have hI : monotone_predicate_le ((q : ℚ) • scale_integer_matrix q v₀) := by
    rw [scale_integer_matrix, smul_inv_smul₀ (Nat.cast_ne_zero.2 hq.ne')]
    exact monotone_predicate_le.map v₀
  generalize scale_integer_matrix q v₀ = b₀ at ad hfb hem hI
  generalize scale_integer_matrix q s₀ = c₀ at ad hfb hem
  have ge := fun T (hT : T ∈ extended_siegel_domain g r) (h : matrix_quadratic_form_bounds.good_sequence_properties 𝔥 (delta_i T)) =>
    to_transfer_data l1 ad_J_is_idempotent_cubed hT P (fun j k => commutes_with_span (two_pow_le_ack_three j k).2 h.2.2) (le_pow_base_bound b₀) (le_pow_base_bound c₀)
  have val_in_ring_of_int : ∀ x, bilinear_form_from_matrix_linear_map (fun j k => le_pow_base_bound (P j k)) (le_pow_base_bound x) = le_pow_base_bound (cauchy_approximation P x) := fun x => (vec_mat_map_ring_hom (Rat.castHom ℂ) P x).symm
  have fix : ∀ y ∈ extend_scalars_submodule_theta_series_lie_algebra ℂ U, bilinear_form_from_matrix_linear_map (fun j k => le_pow_base_bound (P j k)) y = y := fun y hy => sub_eq_zero.1
    (linear_map_preserves_extension (bilinear_form_from_matrix_linear_map (fun j k => le_pow_base_bound (P j k)) - LinearMap.id) ⊥
      (fun x hx => sub_eq_zero.2 ((val_in_ring_of_int x).trans (congrArg le_pow_base_bound (p2 x hx)))) y hy)
  have exists_subalgebra_with_measure_equality : ∀ y, bilinear_form_from_matrix_linear_map (fun j k => le_pow_base_bound (P j k)) y ∈ extend_scalars_submodule_theta_series_lie_algebra ℂ U := fun y =>
    linear_map_preserves_extension _ _ (fun x _ => (val_in_ring_of_int x).symm ▸ map_mem_extension ℂ (p1 x)) y (all_complex_matrices_in_full_scalar_extension y)
  have matrix_map_subtype : ∀ v : theta_series_lie_algebra.is_product_function g r ℝ, real_cast_bound_at_level (v - map_to_real_x b₀) = real_cast_bound_at_level v - le_pow_base_bound b₀ := fun v => by rw [map_sub_distributive, complexify_rational_matrix]
  have cS : ∀ (c : neighborhood_structure r ℚ) (b : theta_series_lie_algebra.is_product_function g r ℚ) (v : theta_series_lie_algebra.is_product_function g r ℝ),
      real_cast_bound_at_level (map_to_real_x c + (2 : ℝ)⁻¹ • make_tuple (map_to_real_x b) v) = le_pow_base_bound c + (2 : ℂ)⁻¹ • bilinear_form_from_column ℂ (le_pow_base_bound b) (real_cast_bound_at_level v) := fun c b v => by
    rw [combined_condition_additive, projection_equivariant, complexify_rational_matrix, ← complexify_rational_matrix b, show real_cast_bound_at_level (make_tuple (map_to_real_x b) v) = make_tuple (real_cast_bound_at_level (map_to_real_x b)) (real_cast_bound_at_level v) from symplectic_pairing_map_ring_hom ofRealHom _ _]
    push_cast
    rfl
  have cross_coefficient_transfer_main_result : ∀ T, theta_series_lie_algebra.good_sequence_properties 𝔮 T → solve_linear_system (fun j k => le_pow_base_bound (P j k)) (le_pow_base_bound b₀) T = 0 ∧
      zmod_two (fun j k => le_pow_base_bound (P j k)) (le_pow_base_bound b₀) (le_pow_base_bound c₀) T ∈ extend_scalars_submodule_theta_series_lie_algebra ℂ L := fun T hT => by
    obtain ⟨a1, a2, a3⟩ := (ad T hT.1).1 hT
    have a_le_t_minus_invR_times_J_with_Q := real_to_complex_preserves_scalar_extension a2
    rw [matrix_map_subtype] at a_le_t_minus_invR_times_J_with_Q
    rw [cS] at a3
    obtain ⟨g1, g2⟩ := ge T hT.1 a1
    obtain ⟨f, hf⟩ := g2 (fix _ a_le_t_minus_invR_times_J_with_Q)
    exact ⟨by rw [g1, fix _ a_le_t_minus_invR_times_J_with_Q, sub_self, Matrix.mul_zero],
      hf ▸ sub_mem a3 (Submodule.smul_mem _ _ (determinant_pair_in_span ht.2.2.2 a_le_t_minus_invR_times_J_with_Q (exists_subalgebra_with_measure_equality f)))⟩
  obtain ⟨hPQ, γ₀, b, c, bdd_above_cond, eγ⟩ := (double_poly_map g r).2.2.1 γ hγ
  have exists_integer_valued_element_sharing_kernel := ((choice_q_H_pi_bound g).2.1 γ₀).1
  have hcs : ((2 : ℚ)⁻¹ • c.map (Int.cast : ℤ → ℚ)).IsSymm := by
    obtain ⟨γ', -, b', c', hc', e⟩ := (((double_poly_map g r).1 ℚ).1 _).1 hPQ
    rw [eγ] at e
    obtain ⟨-, e1, -, e2⟩ := fromBlocks_inj.1 ((reindex _ _).injective e)
    have g_inverse_lipschitz := (fromBlocks_inj.1 e2).2.1
    rw [(fromCols_inj e1).2, sub_left_inj] at g_inverse_lipschitz
    rwa [g_inverse_lipschitz]
  have hb := monotone_predicate_le.map b
  have h_is_integral_20 := monotone_predicate_le.map c
  have h_intro_var_62 : monotone_predicate_le (omega_is_good γ₀.1) := monotone_predicate_le.map γ₀.1
  rw [← bdd_above_cond] at hcomm
  generalize b.map (Int.cast : ℤ → ℚ) = b₁ at eγ hb
  generalize c.map (Int.cast : ℤ → ℚ) = c₁ at eγ h_is_integral_20 hcs
  generalize omega_is_good γ₀.1 = γ₁ at eγ exists_integer_valued_element_sharing_kernel h_intro_var_62 hcomm
  obtain ⟨z0, span_inclusion, -⟩ := (ad_J_is_idempotent_cubed g r).1 T₀ h0.1
  have e1 := ((ad_J_is_idempotent_cubed g r).2.1 (delta_i T₀) h0.1.2 (abs_ev T₀) _ span_inclusion).2.2.2.2 γ₁ exists_integer_valued_element_sharing_kernel b₁ _ hcs
  rw [z0, ← eγ, ← (choice_q_H_pi_bound (g + r)).1] at e1
  have hsy : (at_5 T₀ + real_cast_bound_at_level (map_to_real_x ((2 : ℚ)⁻¹ • c₁) + (2 : ℝ)⁻¹ • make_tuple (map_to_real_x b₁) (toR γ₁ * abs_ev T₀))).IsSymm := by
    refine span_inclusion.add (IsSymm.map ((hcs.map _).add (IsSymm.smul ?_ _)) _)
    simp only [Matrix.IsSymm, make_tuple, transpose_sub, transpose_mul, transpose_transpose, J_transpose, Matrix.neg_mul,
      Matrix.mul_neg, Matrix.mul_assoc]
    abel
  obtain ⟨-, -, ev, twisted_eval_hom, -⟩ := (ad_J_is_idempotent_cubed g r).2.1 _ (((choice_q_H_pi_bound g).2.2.2 γ₁ exists_integer_valued_element_sharing_kernel).2 (delta_i T₀) h0.1.2).1 (toR γ₁ * abs_ev T₀ + map_to_real_x b₁) _ hsy
  rw [← e1] at ev twisted_eval_hom
  generalize multiplicative_action_instance γ.1 T₀ = T₁ at ev twisted_eval_hom hT₁ j_invariant_shifted_product adic_complete_add_hom_zero hA
  obtain ⟨-, a2, a3⟩ := (ad T₀ h0.1).1 h0
  have hu : map_to_real_x γ₁ * (abs_ev T₀ - map_to_real_x b₀) ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ U := by
    refine linear_map_preserves_extension ⟨⟨fun y => map_to_real_x γ₁ * y, Matrix.mul_add _⟩, fun a y => Matrix.mul_smul _ a y⟩ _ (fun x hx => ?_) _ a2
    have : γ₁ * x = cauchy_approximation P (γ₁ * x) := by
      conv_lhs => rw [← p2 x hx]
      simp only [cauchy_approximation, Matrix.mul_sum, ← Matrix.mul_assoc, hcomm _ (two_pow_le_ack_three _ _).2]
    change map_to_real_x γ₁ * map_to_real_x x ∈ _
    rw [← rat_det_mul, this]
    exact map_mem_extension ℝ (p1 _)
  have hv1 : abs_ev T₁ - map_to_real_x b₀ = map_to_real_x γ₁ * (abs_ev T₀ - map_to_real_x b₀) + map_to_real_x (γ₁ * b₀ + b₁ - b₀) := by
    rw [ev, map_sub_is_sub, map_add_is_add, rat_det_mul, Matrix.mul_sub]
    change map_to_real_x γ₁ * abs_ev T₀ + _ - _ = _
    abel
  obtain ⟨g1, g2⟩ := ge T₁ hT₁ hA
  have hb' : γ₁ * b₀ + b₁ - b₀ ∈ U := by
    by_contra hn
    obtain ⟨l, h_one_le_l_2, order_preserved, hp_result⟩ := (h₂ N).2 U _ sU hn
    have d := det_lower_bound_via_denominator l _ q hq (by
      rw [smul_sub, smul_add, ← Matrix.mul_smul]; exact ((h_intro_var_62.mul hI).add (hb.smul q)).sub_2 hI) order_preserved
    generalize γ₁ * b₀ + b₁ - b₀ = b' at hv1 d
    rw [← matrix_map_subtype, hv1, combined_condition_additive, map_add, fix _ (real_to_complex_preserves_scalar_extension hu), complexify_rational_matrix, val_in_ring_of_int, add_sub_add_left_eq_sub, ← content_sub, ← complexify_rational_matrix] at g1
    have s1 := height_bound_commuting_element ad_J_is_idempotent_cubed (τ := delta_i T₁) hT₁.2 (map_to_real_x (b' - cauchy_approximation P b')) hX hg' (by positivity) (bound_mono_real j_invariant_shifted_product x1) (η := X ^ 10 * ε) fun i j =>
      g1 ▸ adic_complete_add_hom_zero _ _ (hem.1 i j) (fun T hT => (hfb T hT).1 i j) fun T hT => by rw [(cross_coefficient_transfer_main_result T hT).1]; rfl
    have s2 := det_upper_bound_via_entry_bound hX (by positivity) hg hr (bound_mono_real h_one_le_l_2 n0_times_c0_cubed_bound) s1
    rw [complexify_rational_matrix, content_sub, map_sub, integer_matrix_linear_form_rational_eval l (cauchy_approximation P b'), hp_result _ (p1 _), Rat.cast_zero, sub_zero] at s2
    exact small 17 (by norm_num) (d.trans ((mul_le_mul hqX s2 (norm_nonneg _) (by linarith)).trans (le_of_eq (by ring))))
  have global_presentation_existence_conjecture_trivial : abs_ev T₁ - map_to_real_x b₀ ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ U := hv1 ▸ add_mem hu (map_mem_extension ℝ hb')
  refine (ad T₁ hT₁).2 ⟨hA, global_presentation_existence_conjecture_trivial, ?_⟩
  have a_le_t_minus_invR_times_J_with_Q := real_to_complex_preserves_scalar_extension global_presentation_existence_conjecture_trivial
  have ackermann_bound_by_A := determinant_pair_in_span ht.2.2.2 (p := le_pow_base_bound (γ₁ * b₀ + b₁ - b₀)) (map_mem_extension ℂ hb') (real_to_complex_preserves_scalar_extension hu)
  rw [matrix_map_subtype] at a_le_t_minus_invR_times_J_with_Q
  obtain ⟨f, hf⟩ := g2 (fix _ a_le_t_minus_invR_times_J_with_Q)
  rw [cS] at a3 twisted_eval_hom ⊢
  have left_kernel_of_one_minus_eps : (le_pow_base_bound γ₁)ᵀ * J (Fin g) ℂ * le_pow_base_bound γ₁ = J (Fin g) ℂ := by
    have := congrArg le_pow_base_bound (SymplecticGroup.mem_iff'.1 exists_integer_valued_element_sharing_kernel)
    rwa [mul_integral_extension_automorphism_4, mul_integral_extension_automorphism_4, show le_pow_base_bound (J (Fin g) ℚ) = J (Fin g) ℂ from map_j_ideal (Rat.castHom ℂ)] at this
  have countable_alg_closed : ∀ p p' : theta_series_lie_algebra.is_product_function g r ℚ, le_pow_base_bound (bilinear_form_from_column ℚ p p') = bilinear_form_from_column ℂ (le_pow_base_bound p) (le_pow_base_bound p') := symplectic_pairing_map_ring_hom (Rat.castHom ℂ)
  have key : at_5 T₁ - (le_pow_base_bound c₀ + (2 : ℂ)⁻¹ • bilinear_form_from_column ℂ (le_pow_base_bound b₀) (real_cast_bound_at_level (abs_ev T₁))) =
      at_5 T₀ - (le_pow_base_bound c₀ + (2 : ℂ)⁻¹ • bilinear_form_from_column ℂ (le_pow_base_bound b₀) (real_cast_bound_at_level (abs_ev T₀))) +
      (2 : ℂ)⁻¹ • bilinear_form_from_column ℂ (le_pow_base_bound (γ₁ * b₀ + b₁ - b₀)) (real_cast_bound_at_level (map_to_real_x γ₁ * (abs_ev T₀ - map_to_real_x b₀))) +
      le_pow_base_bound ((2 : ℚ)⁻¹ • (c₁ + bilinear_form_from_column ℚ b₁ (γ₁ * b₀) - bilinear_form_from_column ℚ b₀ (γ₁ * b₀ + b₁))) := by
    rw [twisted_eval_hom, ev, show toR γ₁ = map_to_real_x γ₁ from rfl]
    simp only [combined_condition_additive, complexify_preserves_matrix_mul, map_sub_distributive, complexify_rational_matrix, map_q_matrix_add, content_sub, mul_integral_extension_automorphism_4, map_q_matrix_smul, countable_alg_closed, Matrix.mul_sub, map_add, map_sub,
      LinearMap.add_apply, LinearMap.sub_apply, antisymmetry_scalar left_kernel_of_one_minus_eps, bracket_self_zero_bounded_integer_lifts_and_rational_submodules, Rat.cast_inv, Rat.cast_ofNat]
    module
  have iterate_ack_four_le_ack_six := add_mem a3 (Submodule.smul_mem _ (2 : ℂ)⁻¹ ackermann_bound_by_A)
  rw [key] at hf ⊢
  refine add_mem iterate_ack_four_le_ack_six (map_mem_extension ℂ ?_)
  by_contra hn
  obtain ⟨l, h_one_le_l_2, order_preserved, hp_result⟩ := (h₃ N).2 L _ conjugation_linear_map_matrix_conjugation_and_sylvester_2 hn
  have d := det_lower_bound_via_denominator l _ (2 * (q * q)) (by positivity) (by
    have := (((h_is_integral_20.smul q).smul q).add ((symplectic_pairing_integral_vectors hb (h_intro_var_62.mul hI)).smul q)).sub_2 (symplectic_pairing_integral_vectors hI ((h_intro_var_62.mul hI).add (hb.smul q)))
    convert this using 1
    simp only [Matrix.mul_smul, map_add, map_smul, LinearMap.smul_apply]
    push_cast
    module) order_preserved
  have s2 := adic_complete_add_hom_zero _ (X ^ 3 * X ^ 14) (hem.2.probability_x l)
    (fun T hT => det_upper_bound_via_entry_bound hX (by positivity) hr hr (bound_mono_real h_one_le_l_2 delta_le_v0_times_two_pow_T) (hfb T hT).2) fun T hT => vanishing_on_scalar_extension hp_result _ (cross_coefficient_transfer_main_result T hT).2
  rw [hf, map_sub, map_add, vanishing_on_scalar_extension hp_result _ iterate_ack_four_le_ack_six, vanishing_on_scalar_extension hp_result _ (Submodule.smul_mem _ _ (determinant_pair_in_span ht.2.2.2 a_le_t_minus_invR_times_J_with_Q (exists_subalgebra_with_measure_equality f))),
    zero_add, sub_zero] at s2
  refine small 20 le_rfl (d.trans ((mul_le_mul (b := X * (X * X)) ?_ s2 (norm_nonneg _) (by positivity)).trans
    (le_of_eq (by ring))))
  push_cast
  gcongr
end theta_series_lie_algebra.height_bounds_and_theta_series_approximation.growth_bound_def
end
section
namespace theta_series_lie_algebra.height_bounds_and_theta_series_approximation.growth_bound_def
open Matrix Complex matrix_quadratic_form_bounds Filter Topology Metric
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (upper_triangle_function sym transcendence_flatness_framework extend_action upper_to_real_block coord_is_special conjugate_by_gamma_group_action_analytic_solution)
open matrix_quadratic_form_bounds.number_theoretic_transfer (shift_le_out bounded_by_iterated relation_path_of_length weight_split_data compatible_family_truncated_gauge_approximation sub_module_closure_inductive Eqv conjugated_representation)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open matrix_quadratic_form_bounds.number_theoretic_transfer.G
theorem natural_number_approximation_existence (c₀ p R₀ : ℕ) (hR₀ : approximation_growth_bounds.growth_param_conditions R₀) (k₁ : c₀ ≤ R₀) (k₂ : p ≤ R₀) : ∃ m c : ℕ, m ≤ approximation_growth_bounds.E 1 R₀ ∧ c ≤ approximation_growth_bounds.E 1 R₀ ∧
    ∀ Y Z R : ℝ, 2 ≤ Y → Y ≤ Z → Real.exp (-Y) ≤ R → ∃ Q J : ℕ, 0 < Q ∧ J ≤ Q ∧
    (∀ j < J, (j : ℝ) / Q ≤ R / 18) ∧ (Y + Real.log Q) ^ c₀ ≤ Z ^ c ∧ (Y + Real.log Q) ^ c₀ ≤ Real.exp Z ^ (m + 1) ∧
    (Real.exp Z ^ (m + 1)) ^ p * Real.exp Z ≤ J := by
  obtain ⟨k, k₃, hk⟩ := number_theoretic_transfer.exponential_bound_witness (c₀ * p) (c₀ * p + p + 7)
  obtain ⟨D, hD⟩ : ∃ D, D = ((k + 1) * c₀ + 1) * p + 1 := ⟨_, rfl⟩
  have h_sum_le_height : (D + 6 : ℝ) ≤ 2 ^ k := by
    have : D + 6 ≤ 2 ^ k := le_trans (le_of_eq (by rw [hD]; ring)) hk
    exact_mod_cast this
  obtain ⟨c, k₄, hc⟩ := approximation_growth_bounds.exists_nat_ceil_dominates_power ((D + 6) ^ c₀) c₀
  refine ⟨(k + 1) * c₀, c, (by
    have index_three := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.le_R_implies_le_E 0 k₁)
    have bound_iterated := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.le_R_implies_le_E 0 k₂)
    refine approximation_growth_bounds.up (approximation_growth_bounds.approximate_function (k := 0) hR₀ ?_)
    rw [k₃]
    repeat' first
      | with_reducible exact index_three _
      | with_reducible exact bound_iterated _
      | with_reducible apply approximation_growth_bounds.Le.add
      | with_reducible apply approximation_growth_bounds.Le.mul
      | with_reducible apply approximation_growth_bounds.Le.pow
      | with_reducible apply approximation_growth_bounds.Le.le_factorial
      | with_reducible apply approximation_growth_bounds.Le.max
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.nat_ceil_bound_bounded_arithmetic_instances_3
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.bounded_of_le
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.add
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.mul
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.pow
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.max
      | (apply approximation_growth_bounds.Le.self_2; decide)
      | (apply approximation_growth_bounds.abs_le_iterated_F.self_2; norm_num; done)), (by
    have index_three := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.le_R_implies_le_E 0 k₁)
    have bound_iterated := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.le_R_implies_le_E 0 k₂)
    refine approximation_growth_bounds.up (approximation_growth_bounds.approximate_function (k := 0) hR₀ ?_)
    rw [k₄, hD, k₃]
    repeat' first
      | with_reducible exact index_three _
      | with_reducible exact bound_iterated _
      | with_reducible apply approximation_growth_bounds.Le.add
      | with_reducible apply approximation_growth_bounds.Le.mul
      | with_reducible apply approximation_growth_bounds.Le.pow
      | with_reducible apply approximation_growth_bounds.Le.le_factorial
      | with_reducible apply approximation_growth_bounds.Le.max
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.nat_ceil_bound_bounded_arithmetic_instances_3
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.bounded_of_le
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.add
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.mul
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.pow
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.max
      | (apply approximation_growth_bounds.Le.self_2; decide)
      | (apply approximation_growth_bounds.abs_le_iterated_F.self_2; norm_num; done)), fun Y Z R hY map_eq_target card_le_two_pow_T => ?_⟩
  clear k₁ k₂ k₃ k₄ hR₀
  have hR : 0 < R := (Real.exp_pos _).trans_le card_le_two_pow_T
  set E := Real.exp Z with h_k_exists_3
  have h_pow_le_e : Z + 1 ≤ E := Real.add_one_le_exp Z
  have fourier_parity : 1 ≤ E := by linarith
  have hYE : Real.exp Y ≤ E := Real.exp_le_exp.2 map_eq_target
  set q := ⌈18 * E⌉₊ with hq
  set J := ⌈E ^ D⌉₊ with left_kernel_of_one_minus_eps
  have q_bracket_bound : 18 * E ≤ q := Nat.le_ceil _
  have q0 : 0 < q := Nat.ceil_pos.2 (by positivity)
  have eisenstein_lambert_series : 0 < J := Nat.ceil_pos.2 (by positivity)
  have h_log_height_nonneg_2 : (0 : ℝ) < (q * J : ℕ) := by exact_mod_cast mul_pos q0 eisenstein_lambert_series
  have hQ : Real.log (q * J : ℕ) ≤ (D + 5) * Z := by
    have pm_identity : (q : ℝ) ≤ E ^ 4 := by
      have := (Nat.ceil_lt_add_one (show 0 ≤ 18 * E by positivity)).le
      have h4 : (3 : ℝ) ^ 3 ≤ E ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
      rw [pow_succ]
      nlinarith
    have s_unit_equation_bound : (J : ℝ) ≤ E ^ (D + 1) := by
      have := (Nat.ceil_lt_add_one (show 0 ≤ E ^ D by positivity)).le
      have h4 : 1 ≤ E ^ D := one_le_pow₀ fourier_parity
      rw [pow_succ]
      nlinarith
    rw [Real.log_le_iff_le_exp h_log_height_nonneg_2, show (D + 5 : ℝ) = (4 + (D + 1) : ℕ) by push_cast; ring, Real.exp_nat_mul,
      pow_add, Nat.cast_mul]
    exact mul_le_mul pm_identity s_unit_equation_bound (Nat.cast_nonneg _) (by positivity)
  have a_le_t_minus_invR_times_J_with_Q : (Y + Real.log (q * J : ℕ)) ^ c₀ ≤ ((D + 6) * Z) ^ c₀ :=
    pow_le_pow_left₀ (add_nonneg (by linarith) (Real.log_natCast_nonneg _)) (by linarith) _
  refine ⟨q * J, J, mul_pos q0 eisenstein_lambert_series, Nat.le_mul_of_pos_left J q0, fun j hj => ?_, a_le_t_minus_invR_times_J_with_Q.trans ?_, a_le_t_minus_invR_times_J_with_Q.trans ?_, ?_⟩
  · have h4 : 1 ≤ R * E := by
      have : Real.exp (-Y) * Real.exp Y = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      exact this.ge.trans (mul_le_mul card_le_two_pow_T hYE (Real.exp_pos _).le hR.le)
    have h5 : (j : ℝ) ≤ J := by exact_mod_cast hj.le
    rw [div_le_iff₀ h_log_height_nonneg_2, Nat.cast_mul, ← mul_assoc]
    refine h5.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) ?_)
    nlinarith
  · rw [mul_pow]
    exact hc Z (by linarith)
  · refine le_trans ?_ (pow_le_pow_right₀ fourier_parity (Nat.le_succ _))
    rw [pow_mul]
    refine pow_le_pow_left₀ (mul_nonneg (by positivity) (by linarith)) ?_ _
    rw [pow_succ]
    exact mul_le_mul (h_sum_le_height.trans (pow_le_pow_left₀ zero_le_two (by linarith) k)) (by linarith) (by linarith)
      (by positivity)
  · rw [← pow_mul, ← pow_succ, ← hD]
    exact Nat.le_ceil _
theorem lie_algebra_structure_existence (double_poly_map : symplectic_embedding_axioms) (galois_analytic_div : symplectic_action_axioms_theta_series_lie_algebra) (stabilizer_axioms : stabilizer_classification_axioms) (ms : Lie_algebra_approximation_property) (g r : ℕ) (c : ℝ) (hc : 0 < c) (R₀ : ℕ)
    (hF₀ : symplectic_change_of_basis (g + r) R₀) (hc₀ : c⁻¹ ≤ R₀) : ∃ e : ℕ, e ≤ approximation_growth_bounds.E 25 R₀ ∧
    ∀ (𝔩 : Lie (g + r)) T N, bounded_element_condition c T → theta_series_lie_algebra.compatible_tau_lie 𝔩 T → theta_series_lie_algebra.good_sequence_properties 𝔩 T → spectral_gap_data 𝔩 N →
      ∃ q v₀ s₀ 𝔥 U L, orthogonal_idempotent_decomposition_spectral_decomposition_core ((N + 2) ^ e) q v₀ s₀ 𝔥 U L 𝔩 := by
  obtain ⟨e, k₁, he⟩ := ms g r c hc R₀ hF₀.tower_one_lower_bound hF₀.b_matrix_equality_from_gamma hF₀.r hc₀
  refine ⟨e, k₁, fun 𝔩 T N h1 h2 h3 h4 => ?_⟩
  obtain ⟨q, v₀, s₀, coset_elem, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A, iterate_ack_four_le_ack_six, a7, iterated_ackermann_bound_galois_descent_iterated_bounds, a_9_le_g_r, h_ackermann_bound_2, a_pow_le_a_pow⟩ := he 𝔩 T N h1 h2 h4
  have hα : stabilizes_low_vectors (six_zero_instance 1 (scale_integer_matrix q v₀) (scale_integer_matrix q s₀)) := (((double_poly_map g r).1 ℚ).1 _).2 ⟨1, one_mem _, _, _, (a3.map _).smul _, rfl⟩
  have hu : IsUnit (six_zero_instance 1 (scale_integer_matrix q v₀) (scale_integer_matrix q s₀)).det := SymplecticGroup.symplectic_det hα.1
  have mul_nonneg_result : matrix_quadratic_form_bounds.compatible_data (six_zero_instance 1 (scale_integer_matrix q v₀) (scale_integer_matrix q s₀)) coset_elem 𝔩 := iterate_ack_four_le_ack_six
  have bound_iterated := (((galois_analytic_div g r _ (galois_analytic_div g r _ hα).1).2.2.2 𝔩 coset_elem fun A => by
    rw [mul_nonneg_result, nonsing_inv_nonsing_inv _ hu, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv _ hu,
      Matrix.one_mul, Matrix.mul_assoc, mul_nonsing_inv _ hu, Matrix.mul_one]).2.2 T h1.1).2.1 h3
  obtain ⟨k_leq_R_bound, -, card_le_two_pow_T, -⟩ := (stabilizer_axioms g r T h1.1).2.2.1 coset_elem bound_iterated.2.1 a7
  exact ⟨q, v₀, s₀, _, _, _, a1, a2, a3, fun i j => by exact_mod_cast a_le_t_minus_invR_times_J_with_Q i j, fun i j => by exact_mod_cast ackermann_bound_by_A i j, k_leq_R_bound,
    card_le_two_pow_T (iterated_ackermann_bound_galois_descent_iterated_bounds h3) ▸ mul_nonneg_result, a_9_le_g_r, h_ackermann_bound_2, a_pow_le_a_pow⟩
theorem combined_analytic_lie_finite_set_bound (red : diophantine_approximation_property_theta_series_lie_algebra) (delta_eq_difference : good_uniformization_hypotheses.s_unit_equation_bound) (h_main_implication : good_uniformization_hypotheses.strip_domain_existence) (main_implication_one_holds_number_theoretic_transfer : number_theoretic_transfer.equiv_ratio_beta) (equiv_preserves_unit_coordinate : number_theoretic_transfer.group_action_bounds) (double_poly_map : symplectic_embedding_axioms) (ad_J_is_idempotent_cubed : orbit_decomposition_axioms) (transfer_integral_closure : orbit_stabilizer_axioms)
    (galois_analytic_div : symplectic_action_axioms_theta_series_lie_algebra) (stabilizer_axioms : stabilizer_classification_axioms) (ms : Lie_algebra_approximation_property) (torus_properties_from_vanishing : torus_properties) (property_C_monotone : Lie_element_height_bound) (bool_flag_fin4 : group_element_height_bound) (symplectic_adjoint_linear_map : Lie_submodule_finiteness_bound) (finsupp_of_tuple : analytic_continuation_at_level_six) : analytic_Lie_finite_set_bound := by
  classical
  intro g r c₀ R₀ hF₀ k₀
  obtain ⟨c, k₁, hc, h_main_bound_2⟩ := red g R₀ hF₀.tower_one_lower_bound hF₀.b_matrix_equality_from_gamma
  obtain ⟨_, -, hE⟩ := equiv_preserves_unit_coordinate (g + r)
  obtain ⟨inverse_jacobian_column, k₂, hB⟩ := property_C_monotone g r R₀ hF₀
  obtain ⟨modular_e6, k₃, hR⟩ := bool_flag_fin4 g r c hc _ (hF₀.up 1) k₁
  obtain ⟨derivation_mul_valuation_bound_valuation_quadratic_form_bounds, k₄, hM⟩ := lie_algebra_structure_existence double_poly_map galois_analytic_div stabilizer_axioms ms g r c hc _ (hF₀.up 1) k₁
  obtain ⟨e, h5_witness, s1, s2⟩ := symplectic_adjoint_linear_map g r R₀ hF₀
  obtain ⟨inverse_twelve_k_sq, h_coord_height, hC⟩ := finsupp_of_tuple (fin_g_coproduct (g + r)) (fin_g_coproduct (g + r)) R₀ hF₀.tower_one_lower_bound (by
    rw [Fintype.card_sum, Fintype.card_fin]; exact hF₀.sq)
  obtain ⟨a1, imaginary_part_inequality⟩ : ∃ a, a = 2 * (inverse_jacobian_column + 1) * modular_e6 + 2 * derivation_mul_valuation_bound_valuation_quadratic_form_bounds := ⟨_, rfl⟩
  obtain ⟨a3, analytic_equiv_property_implication⟩ : ∃ a, a = ((a1 + 1 + 2) * (e + 1) + 2) * (e + 1) := ⟨_, rfl⟩
  have h_k1_bound : a3 ≤ approximation_growth_bounds.E 27 R₀ := (by
    have index_three := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.up (k := 26) k₂)
    have bound_iterated := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.up (k := 26) (unitary_embedding k₃))
    have k_leq_R_bound := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.up (k := 26) (unitary_embedding k₄))
    have card_le_two_pow_T := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.up (k := 26) h5_witness)
    refine approximation_growth_bounds.up (approximation_growth_bounds.approximate_function (k := 26) hF₀.tower_one_lower_bound ?_)
    rw [analytic_equiv_property_implication, imaginary_part_inequality]
    repeat' first
      | with_reducible exact index_three _
      | with_reducible exact bound_iterated _
      | with_reducible exact k_leq_R_bound _
      | with_reducible exact card_le_two_pow_T _
      | with_reducible apply approximation_growth_bounds.Le.add
      | with_reducible apply approximation_growth_bounds.Le.mul
      | with_reducible apply approximation_growth_bounds.Le.pow
      | with_reducible apply approximation_growth_bounds.Le.le_factorial
      | with_reducible apply approximation_growth_bounds.Le.max
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.nat_ceil_bound_bounded_arithmetic_instances_3
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.bounded_of_le
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.add
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.mul
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.pow
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.max
      | (apply approximation_growth_bounds.Le.self_2; decide)
      | (apply approximation_growth_bounds.abs_le_iterated_F.self_2; norm_num; done))
  obtain ⟨m, c1, h_chain_inequality, h_approx, hp⟩ := natural_number_approximation_existence c₀ ((a3 + 2) * inverse_twelve_k_sq) (approximation_growth_bounds.E 27 R₀) (hF₀.tower_one_lower_bound.E 27) (approximation_growth_bounds.le_R_implies_le_E 27 k₀) (by
    have index_three := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.up (k := 26) k₂)
    have bound_iterated := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.up (k := 26) (unitary_embedding k₃))
    have k_leq_R_bound := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.up (k := 26) (unitary_embedding k₄))
    have card_le_two_pow_T := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.up (k := 26) h5_witness)
    have block_matrix_assembly := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.up (k := 26) h_coord_height)
    refine approximation_growth_bounds.up (approximation_growth_bounds.approximate_function (k := 26) hF₀.tower_one_lower_bound ?_)
    rw [analytic_equiv_property_implication, imaginary_part_inequality]
    repeat' first
      | with_reducible exact index_three _
      | with_reducible exact bound_iterated _
      | with_reducible exact k_leq_R_bound _
      | with_reducible exact card_le_two_pow_T _
      | with_reducible exact block_matrix_assembly _
      | with_reducible apply approximation_growth_bounds.Le.add
      | with_reducible apply approximation_growth_bounds.Le.mul
      | with_reducible apply approximation_growth_bounds.Le.pow
      | with_reducible apply approximation_growth_bounds.Le.le_factorial
      | with_reducible apply approximation_growth_bounds.Le.max
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.nat_ceil_bound_bounded_arithmetic_instances_3
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.bounded_of_le
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.add
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.mul
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.pow
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.max
      | (apply approximation_growth_bounds.Le.self_2; decide)
      | (apply approximation_growth_bounds.abs_le_iterated_F.self_2; norm_num; done))
  obtain ⟨c2, k', h2⟩ := approximation_growth_bounds.exists_nat_ceil_dominates_power (((m + 1) * a3 : ℕ) : ℝ) 1
  refine ⟨c1 + c2, (by
    have index_three := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.up (k := 28) h_k1_bound)
    have bound_iterated := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.up (k := 28) (unitary_embedding h_chain_inequality))
    have k_leq_R_bound := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.up (k := 28) (unitary_embedding h_approx))
    refine approximation_growth_bounds.up (approximation_growth_bounds.approximate_function (k := 28) hF₀.tower_one_lower_bound ?_)
    rw [k']
    repeat' first
      | with_reducible exact index_three _
      | with_reducible exact bound_iterated _
      | with_reducible exact k_leq_R_bound _
      | with_reducible apply approximation_growth_bounds.Le.add
      | with_reducible apply approximation_growth_bounds.Le.mul
      | with_reducible apply approximation_growth_bounds.Le.pow
      | with_reducible apply approximation_growth_bounds.Le.le_factorial
      | with_reducible apply approximation_growth_bounds.Le.max
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.nat_ceil_bound_bounded_arithmetic_instances_3
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.bounded_of_le
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.add
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.mul
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.pow
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.max
      | (apply approximation_growth_bounds.Le.self_2; decide)
      | (apply approximation_growth_bounds.abs_le_iterated_F.self_2; norm_num; done)), fun Γ _ ρ π 𝒯 A a lam Y Z δ D hδ hb map_eq_target => ?_⟩
  clear k₀ k₁ k₂ k₃ k₄ h5_witness h_coord_height h_k1_bound h_chain_inequality h_approx k' hF₀
  obtain ⟨bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := D.base
  have hY := D.two
  have jac_det_field : 1 ≤ Z := by linarith
  obtain ⟨Q, J, q0, q_bracket_bound, ht, pm_identity, ev_negation_identity, four_arg_typed_product⟩ := hp Y Z a.R hY map_eq_target card_le_two_pow_T
  have h_pow_le_e := Real.add_one_le_exp Z
  have x1 : Real.exp Z ≤ Real.exp Z ^ (m + 1) := le_self_pow₀ (by linarith) (Nat.succ_ne_zero _)
  have c0_prime_bound : (Real.exp Z ^ (m + 1)) ^ a3 ≤ Real.exp (Z ^ (c1 + c2)) := by
    rw [← pow_mul, ← Real.exp_nat_mul, Real.exp_le_exp]
    have := h2 Z (by linarith)
    rw [pow_one] at this
    exact this.trans (pow_le_pow_right₀ jac_det_field (by omega))
  generalize Real.exp Z ^ (m + 1) = X at ev_negation_identity four_arg_typed_product x1 c0_prime_bound
  have hX : 2 ≤ X := by linarith
  have hYX : Real.exp Y ≤ X := (Real.exp_le_exp.2 map_eq_target).trans x1
  have st : ∀ (N k l : ℕ), (N : ℝ) ≤ X ^ k → (((N + 2) ^ l : ℕ) : ℝ) ≤ X ^ ((k + 2) * l) := fun N k l h => by
    have h1 : 1 ≤ X ^ k := one_le_pow₀ (by linarith)
    have h2 := double_pow_le_next_pow_diophantine_bounded_span hX k
    have h3 := double_pow_le_next_pow_diophantine_bounded_span hX (k + 1)
    push_cast
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith) l
  have phi_le_psi_of_neg_shift : ∀ N : ℕ, N ≤ (N + 2) ^ (e + 1) ∧ (N + 2) ^ e ≤ (N + 2) ^ (e + 1) := fun N =>
    ⟨(Nat.le_add_right N 2).trans (Nat.le_self_pow (Nat.succ_ne_zero _) _), Nat.pow_le_pow_right (by omega) (by omega)⟩
  obtain ⟨height_bound_implications, n1, shift_two⟩ : ∃ N : ℕ, X ^ a1 ≤ N ∧ (N : ℝ) ≤ X ^ (a1 + 1) :=
    ⟨_, Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le.trans
      (le_trans (by linarith [one_le_pow₀ (n := a1) (show (1 : ℝ) ≤ X by linarith)]) (double_pow_le_next_pow_diophantine_bounded_span hX a1))⟩
  have degree_triple := st _ _ (e + 1) (st height_bound_implications _ (e + 1) shift_two)
  rw [← analytic_equiv_property_implication] at degree_triple
  have square_cubic_bound := (phi_le_psi_of_neg_shift height_bound_implications).1
  have triple_product_cubic_bound := (phi_le_psi_of_neg_shift ((height_bound_implications + 2) ^ (e + 1))).1
  have hnm : ∀ j : ℕ, ‖(j : ℂ) / Q - a.c‖ = (j : ℝ) / Q := fun j => by
    rw [k_leq_R_bound, sub_zero, norm_div, Complex.norm_natCast, Complex.norm_natCast]
  have key : ∀ j < J, shift_indicator_def lam (a.β (j / Q)) ∈ 𝒯 ∧
      bounded_rational_submodule (lie_subalgebra_construction ⊥ (multiplicative_action_instance δ.1 (shift_indicator_def lam (a.β (j / Q))))).toSubmodule (((height_bound_implications + 2) ^ (e + 1) + 2) ^ (e + 1)) ∧
      ∃ (N : ℕ) (γ : multiplicative_submultiplicative (g + r)), (N : ℝ) ≤ Z ^ (c1 + c2) ∧ spectral_gap_data (lie_subalgebra_construction ⊥ (shift_indicator_def lam (a.β (j / Q)))) N ∧ fixes_low_vectors γ ∧ shift_le_out height_bound_implications γ.1 ∧
        shift_le_out height_bound_implications γ⁻¹.1 ∧ ∃ q v₀ s₀ 𝔥 U L, orthogonal_idempotent_decomposition_spectral_decomposition_core height_bound_implications q v₀ s₀ 𝔥 U L (lie_subalgebra_construction ⊥ (multiplicative_action_instance γ.1 (multiplicative_action_instance δ.1 (shift_indicator_def lam (a.β (j / Q)))))) := by
    intro j hj
    have t1 := ht j hj
    have t0 : 0 ≤ (j : ℝ) / Q := by positivity
    have r_nonneg := bound_iterated.1
    obtain ⟨m1, N, h_mem_lattice_4, le_mul_of_pos⟩ := D.modular_form_norm_estimates j Q q0 (hj.le.trans q_bracket_bound) (by linarith)
    have hball : (j : ℂ) / Q ∈ ball a.c a.R := by rw [mem_ball, dist_eq_norm, hnm]; linarith
    have ok := preserved_under_map_diophantine_bounded_span delta_eq_difference h_main_implication bound_iterated δ
    have e1 : Eqv ((a.R + ‖(j : ℂ) / Q - a.c‖) / (a.R - ‖(j : ℂ) / Q - a.c‖)) (sym (extend_action δ (a.β a.c)))
      (sym (extend_action δ (a.β (j / Q)))) := main_implication_one_holds_number_theoretic_transfer _ _ ok _ hball
    have w_is_grade_zero : sym (extend_action δ (a.β a.c)) ∈ symm_implies _ := ok.2.2 (mem_ball_self r_nonneg)
    have w_of_EE_identity : extend_action δ (a.β (j / Q)) ∈ transcendence_flatness_framework _ := ok.2.2 hball
    rw [hnm] at e1
    have e2 := ((hE _ w_is_grade_zero).2.2.2 _ w_of_EE_identity).2
    have g_inverse_lipschitz := (e2 2 one_le_two ((e2 _ (by rw [le_div_iff₀ (by linarith)]; linarith) e1).2.1 2 (by
      rw [div_le_iff₀ (by linarith)]; linarith))).2.2.2.2.1 _ (k_leq_R_bound ▸ hb)
    have hX2 : 2 * X ≤ X ^ 2 := by nlinarith
    obtain ⟨u1, -, double_submodule_via_product⟩ := hB lam _ w_of_EE_identity
    have triple_product_of_t_minus_one_is_zero := (double_submodule_via_product (X ^ 2) (by linarith) (by linarith [D.sz]) (bound_mono_real g_inverse_lipschitz (by linarith))).2
    rw [(hB lam _ (bound_iterated.2.2 hball)).2.1 δ hδ] at u1 triple_product_of_t_minus_one_is_zero
    obtain ⟨γ, hγ, hr⟩ := (ad_J_is_idempotent_cubed g r).2.2.2.2.2.2 c h_main_bound_2 _ u1
    have up : (X ^ 2) ^ inverse_jacobian_column ≤ (X ^ 2) ^ (inverse_jacobian_column + 1) := pow_le_pow_right₀ (by linarith) (Nat.le_succ _)
    obtain ⟨g1, g2⟩ := hR _ u1 γ ((X ^ 2) ^ (inverse_jacobian_column + 1))
      (le_trans (by linarith) (le_self_pow₀ (by linarith) (Nat.succ_ne_zero _)))
      ⟨bound_mono_real triple_product_of_t_minus_one_is_zero.1 up, bound_mono_real triple_product_of_t_minus_one_is_zero.2.1 up, bound_mono_real triple_product_of_t_minus_one_is_zero.2.2 up⟩ hγ hr
    have tower_step_of_pair : ((X ^ 2) ^ (inverse_jacobian_column + 1)) ^ modular_e6 ≤ height_bound_implications := by
      rw [← pow_mul, ← pow_mul, ← mul_assoc]
      exact (pow_le_pow_right₀ (by linarith) (by omega)).trans n1
    have delta_x_expansion_sum := (torus_properties_from_vanishing g r _ (D.mem m1)).2.2.2 δ hδ
    have mu_eq_eight_q := (torus_properties_from_vanishing g r _ u1).2.2.2 γ hγ
    have integer_matrix_one := ((galois_analytic_div g r _ ((double_poly_map g r).2.2.1 γ hγ).1).2.2.2 _ _ mu_eq_eight_q).1 γ rfl N
      (((galois_analytic_div g r _ ((double_poly_map g r).2.2.1 δ hδ).1).2.2.2 _ _ delta_x_expansion_sum).1 δ rfl N h_mem_lattice_4)
    have ad := (torus_properties_from_vanishing g r _ hr.1).1
    obtain ⟨q, v₀, s₀, 𝔥, U, L, hG⟩ := hM _ _ N hr (((transfer_integral_closure g r).2.2 _ hr.1).2.2.1 _ ad).1 ad integer_matrix_one
    have hG' := hG.mono (show (N + 2) ^ derivation_mul_valuation_bound_valuation_quadratic_form_bounds ≤ height_bound_implications by
      have : ((N : ℝ) + 2) ^ derivation_mul_valuation_bound_valuation_quadratic_form_bounds ≤ height_bound_implications := by
        refine le_trans ?_ ((pow_le_pow_right₀ (by linarith) (show 2 * derivation_mul_valuation_bound_valuation_quadratic_form_bounds ≤ a1 by omega)).trans n1)
        rw [pow_mul]
        exact pow_le_pow_left₀ (by positivity) (by linarith) _
      exact_mod_cast this)
    have main_result_step_three : (height_bound_implications : ℝ) ≤ ((height_bound_implications + 2) ^ (e + 1) : ℕ) := Nat.cast_le.2 square_cubic_bound
    exact ⟨m1, bound_matrix_monotone (s2 _ γ _ _ (bound_mono_real g1 (tower_step_of_pair.trans main_result_step_three)) (bound_mono_real g2 (tower_step_of_pair.trans main_result_step_three)) mu_eq_eight_q
      (bound_matrix_monotone (s1 _ _ _ _ _ _ _ _ hG') (phi_le_psi_of_neg_shift height_bound_implications).2)) (phi_le_psi_of_neg_shift _).2, N, γ,
      (le_mul_of_pos.trans pm_identity).trans (pow_le_pow_right₀ jac_det_field (by omega)), h_mem_lattice_4, hγ, bound_mono_real g1 tower_step_of_pair, bound_mono_real g2 tower_step_of_pair, _, _, _, _, _, _, hG'⟩
  obtain ⟨𝒰, u1, double_submodule_via_product⟩ := (hC (((height_bound_implications + 2) ^ (e + 1) + 2) ^ (e + 1))).1
  obtain ⟨W, -, hW⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to (s := Finset.range J)
    (f := fun j : ℕ => (lie_subalgebra_construction ⊥ (multiplicative_action_instance δ.1 (shift_indicator_def lam (a.β (j / Q))))).toSubmodule) (t := 𝒰) (b := Real.exp Z)
    (fun j hj => double_submodule_via_product _ (key j (Finset.mem_range.1 hj)).2.1) ⟨⊥, double_submodule_via_product _ bot_le⟩ (by
      rw [Finset.card_range, nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right ((Nat.cast_le.2 u1).trans (st _ _ inverse_twelve_k_sq degree_triple)) (Real.exp_pos _).le).trans four_arg_typed_product)
  obtain ⟨ring_int_embedding, hj0⟩ := Finset.card_pos.1 (Nat.cast_pos.1 ((Real.exp_pos Z).trans_le hW))
  refine ⟨lie_subalgebra_construction ⊥ (multiplicative_action_instance δ.1 (shift_indicator_def lam (a.β (ring_int_embedding / Q)))), Finset.map ⟨fun j : ℕ => (j : ℂ) / Q, fun i j h => by
    exact_mod_cast (div_left_inj' (Nat.cast_ne_zero.2 q0.ne')).1 h⟩ _, by rw [Finset.card_map]; exact hW, fun t h => ?_⟩
  obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 h
  obtain ⟨f1, f2⟩ := Finset.mem_filter.1 hj
  obtain ⟨l_fixes_vector_c, bracket_mul_vec_commute_phi⟩ := Finset.mem_filter.1 hj0
  obtain ⟨matrix_right_inverse, -, N, γ, matrix_left_inverse, unit_shift_lemma, pair_four_eq_neg_2, K_difference_in_span, bounded_isotropic_set_cardinality, q, v₀, s₀, 𝔥, U, L, ackermann_7_realization⟩ := key j (Finset.mem_range.1 f1)
  have linear_bound_coefficient : (height_bound_implications : ℝ) ≤ (((height_bound_implications + 2) ^ (e + 1) + 2) ^ (e + 1) : ℕ) := Nat.cast_le.2 (square_cubic_bound.trans triple_product_cubic_bound)
  exact ⟨by rw [mem_closedBall, dist_eq_norm]; exact (hnm j).trans_le (ht j (Finset.mem_range.1 f1)), matrix_right_inverse,
    LieSubalgebra.toSubmodule_injective (f2.trans bracket_mul_vec_commute_phi.symm), N, _, γ, matrix_left_inverse, degree_triple.trans c0_prime_bound, unit_shift_lemma,
    (key ring_int_embedding (Finset.mem_range.1 l_fixes_vector_c)).2.1, pair_four_eq_neg_2, bound_mono_real K_difference_in_span linear_bound_coefficient, bound_mono_real bounded_isotropic_set_cardinality linear_bound_coefficient, _, _, _, _, _, _, ackermann_7_realization.mono (square_cubic_bound.trans triple_product_cubic_bound)⟩
end theta_series_lie_algebra.height_bounds_and_theta_series_approximation.growth_bound_def
end
section
namespace theta_series_lie_algebra.height_bounds_and_theta_series_approximation.growth_bound_def
open Matrix Complex matrix_quadratic_form_bounds Filter Topology Metric
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (upper_triangle_function sym transcendence_flatness_framework extend_action upper_to_real_block coord_is_special conjugate_by_gamma_group_action_analytic_solution)
open matrix_quadratic_form_bounds.number_theoretic_transfer (shift_le_out bounded_by_iterated relation_path_of_length weight_split_data compatible_family_truncated_gauge_approximation sub_module_closure_inductive Eqv conjugated_representation)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open matrix_quadratic_form_bounds.number_theoretic_transfer.G
theorem final_assembly_analytic_lie_element_existence (en : number_theoretic_transfer.equivariance_and_bound_property) (choice_q_H_pi_bound : symplectic_action_axiom) (delta_eq_difference : good_uniformization_hypotheses.s_unit_equation_bound) (h_main_implication : good_uniformization_hypotheses.strip_domain_existence) (equiv_preserves_unit_coordinate : number_theoretic_transfer.group_action_bounds) (ch : number_theoretic_transfer.arc_relation_property) (prop : number_theoretic_transfer.transfer_carlson_bound) (double_poly_map : symplectic_embedding_axioms) (ad_J_is_idempotent_cubed : orbit_decomposition_axioms)
    (galois_division_valuation : complex_conjugation_axioms) (galois_analytic_div : symplectic_action_axioms_theta_series_lie_algebra) (torus_properties_from_vanishing : torus_properties) (property_C_monotone : Lie_element_height_bound) (fix : unique_fixed_point_nearby) (adm : membership_characterization_diophantine_bounded_span) (c1 : group_action_T_set_property) (c2 : submodule_character_bound) (main_conclusion_diophantine_bounded_span : analytic_Lie_finite_set_bound) (opaque_transitive_lie_membership_conclusion : h_apply_property_8) :
    analytic_Lie_element_existence := by
  intro g r c₀ R₀ hF₀ k₀
  obtain ⟨C, k₁, hC, hE⟩ := en g R₀ hF₀.tower_one_lower_bound hF₀.b_matrix_equality_from_gamma
  obtain ⟨_, -, h_k_exists_3⟩ := equiv_preserves_unit_coordinate (g + r)
  obtain ⟨inverse_jacobian_column, k₂, hB⟩ := property_C_monotone g r R₀ hF₀
  obtain ⟨c₁, k₃, h₁⟩ := c1 g r R₀ hF₀
  obtain ⟨c₂, k₄, h₂⟩ := c2 g r R₀ hF₀
  obtain ⟨combined_param, h5_witness, hA⟩ := main_conclusion_diophantine_bounded_span g r c₀ R₀ hF₀ k₀
  obtain ⟨c, h_coord_height, hc⟩ := number_theoretic_transfer.dvr_uniformizer_order.exp_growth_bound_lie_algebra_norm_bounds (((c₁ + c₂) * (inverse_jacobian_column + 1) * 2 : ℕ) : ℝ) (C + Fintype.card (fin_g_coproduct (g + r)) + 2 * c₁ + 8)
    (2 * c₁ + 3) (Nat.cast_nonneg _) (by clear * - hC; positivity) (by clear * - hC; positivity) combined_param
  refine ⟨c * combined_param, (by
    have index_three := fun j => approximation_growth_bounds.abs_le_iterated_F.le_of_le_R (j := j) (zero_le_one.trans hC) (approximation_growth_bounds.le_E_up_real (k := 29) k₁)
    have bound_iterated := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.up (k := 29) k₂)
    have k_leq_R_bound := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.up (k := 29) k₃)
    have card_le_two_pow_T := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.up (k := 29) k₄)
    have block_matrix_assembly := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.up (k := 29) h5_witness)
    have le_two_pow_T := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.le_R_implies_le_E 29 hF₀.s)
    refine approximation_growth_bounds.up (approximation_growth_bounds.approximate_function (k := 29) hF₀.tower_one_lower_bound ?_)
    rw [h_coord_height, Fintype.card_sum, Fintype.card_fin]
    repeat' first
      | with_reducible exact index_three _
      | with_reducible exact bound_iterated _
      | with_reducible exact k_leq_R_bound _
      | with_reducible exact card_le_two_pow_T _
      | with_reducible exact block_matrix_assembly _
      | with_reducible exact le_two_pow_T _
      | with_reducible apply approximation_growth_bounds.Le.add
      | with_reducible apply approximation_growth_bounds.Le.mul
      | with_reducible apply approximation_growth_bounds.Le.pow
      | with_reducible apply approximation_growth_bounds.Le.le_factorial
      | with_reducible apply approximation_growth_bounds.Le.max
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.nat_ceil_bound_bounded_arithmetic_instances_3
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.bounded_of_le
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.add
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.mul
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.pow
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.max
      | (apply approximation_growth_bounds.Le.self_2; decide)
      | (apply approximation_growth_bounds.abs_le_iterated_F.self_2; norm_num; done)), fun Γ _ ρ π 𝒯 A a lam Y δ D hδ hb => ?_⟩
  clear k₀ k₁ k₂ k₃ k₄ h5_witness h_coord_height hF₀
  have hY := D.two
  obtain ⟨map_eq_target, hnum⟩ := hc Y hY
  obtain ⟨𝔮, P, hP, cubic_diophantine_bound_for_helper_fn⟩ := hA Γ ρ π 𝒯 A a lam Y (Y ^ c) δ D hδ hb map_eq_target
  obtain ⟨t₀, ht₀⟩ : P.Nonempty := Finset.card_pos.1 (Nat.cast_pos.1 ((Real.exp_pos _).trans_le hP))
  obtain ⟨hball, hT₀, h_remainder_bound_4, N, N', γ, hN, hN', h_intro_97, hSp, hγ, g1, g2, q, v₀, s₀, 𝔥, U, L, hG⟩ := cubic_diophantine_bound_for_helper_fn t₀ ht₀
  refine ⟨_, hT₀, N, N', by rwa [pow_mul], by rwa [pow_mul], h_intro_97, h_remainder_bound_4 ▸ hSp,
    opaque_transitive_lie_membership_conclusion g r c₀ Γ ρ π 𝒯 A a lam Y D _ hT₀ ?_⟩
  obtain ⟨h_theta_param, hc0, -⟩ := D.base
  obtain ⟨k, hk, hch⟩ := D.ch
  obtain ⟨k', hk'⟩ : ∃ k', k' = (c₁ + 1) * (k + 1) + 1 := ⟨_, rfl⟩
  have two_pow_k_bound : (2 : ℝ) ^ k' ≤ Real.exp ((2 * c₁ + 3) * Y) := (number_theoretic_transfer.dvr_uniformizer_order.two_pow_n_le_exp_n_algebraic_number_theory_minkowski k').trans (Real.exp_le_exp.2 (by
    have : (0 : ℝ) ≤ c₁ := Nat.cast_nonneg _
    rw [hk']; push_cast; nlinarith))
  have hW : 0 ≤ (Y ^ c) ^ combined_param := by positivity
  obtain ⟨B, eB⟩ : ∃ B, B = Real.exp (2 * ((Y ^ c) ^ combined_param + (C + Fintype.card (fin_g_coproduct (g + r)) + 2 * c₁ + 8) * Y)) := ⟨_, rfl⟩
  obtain ⟨bound_iterated, k_leq_R_bound, card_le_two_pow_T, block_matrix_assembly, le_two_pow_T⟩ := bounding_constant_lower_bounds C _ _ Y c₁ k' N' hC (Nat.cast_nonneg _) hW hY two_pow_k_bound hN' eB
  obtain ⟨n, n1, shift_two⟩ : ∃ n : ℕ, n * 2 ^ k' ≤ P.card ∧ (1 / 4) ^ n * (B ^ (inverse_jacobian_column + 1)) ^ (c₁ + c₂) ≤ 1 := by
    have hU : 0 ≤ (Y ^ c) ^ combined_param + (C + Fintype.card (fin_g_coproduct (g + r)) + 2 * c₁ + 8) * Y := by positivity
    generalize (Y ^ c) ^ combined_param + (C + Fintype.card (fin_g_coproduct (g + r)) + 2 * c₁ + 8) * Y = V at hU eB hnum
    refine ⟨⌈(((c₁ + c₂) * (inverse_jacobian_column + 1) * 2 : ℕ) : ℝ) * V⌉₊, ?_, ?_⟩
    · have := (mul_le_mul (Nat.ceil_lt_add_one (by positivity)).le two_pow_k_bound (by positivity) (by positivity)).trans
        (hnum.trans hP)
      exact_mod_cast this
    · have h1 := Nat.le_ceil ((((c₁ + c₂) * (inverse_jacobian_column + 1) * 2 : ℕ) : ℝ) * V)
      generalize ⌈(((c₁ + c₂) * (inverse_jacobian_column + 1) * 2 : ℕ) : ℝ) * V⌉₊ = n at h1 ⊢
      have h2 : (B ^ (inverse_jacobian_column + 1)) ^ (c₁ + c₂) ≤ 4 ^ n := by
        rw [eB, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
        refine (Real.exp_le_exp.2 (le_trans (le_of_eq (by push_cast; ring)) h1)).trans ?_
        rw [← mul_one (n : ℝ), Real.exp_nat_mul]
        exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) n
      calc _ ≤ (1 / 4 : ℝ) ^ n * 4 ^ n := by gcongr
        _ = 1 := by rw [← mul_pow]; norm_num
  clear eB hnum two_pow_k_bound hN' hW hP
  have x1 : B ≤ B ^ (inverse_jacobian_column + 1) := le_self_pow₀ (by linarith) (Nat.succ_ne_zero _)
  have c0_prime_bound : C * B ^ inverse_jacobian_column * 1 ≤ B ^ (inverse_jacobian_column + 1) := by
    rw [mul_one, pow_succ']; exact mul_le_mul_of_nonneg_right k_leq_R_bound (by positivity)
  have n0_times_c0_cubed_bound : B ^ inverse_jacobian_column ≤ B ^ (inverse_jacobian_column + 1) := pow_le_pow_right₀ (by linarith) (Nat.le_succ _)
  have submatrix_2 : ∀ e ≤ c₁ + c₂, (1 / 4) ^ n * (B ^ (inverse_jacobian_column + 1)) ^ e ≤ 1 := fun e he =>
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) he) (by positivity)).trans shift_two
  obtain ⟨γ₀, p0⟩ := compatible_pair_exists double_poly_map hγ
  obtain ⟨δ₀, p1⟩ := compatible_pair_exists double_poly_map hδ
  have pp := p0.mul choice_q_H_pi_bound double_poly_map p1
  have main_hypotheses_conjunction_holds_q_submodule_and_formal_series : ∀ t ∈ closedBall a.c (a.R / 18), a.β t ∈ transcendence_flatness_framework (g + r) := fun t ht =>
    h_theta_param.2.2 (closedBall_subset_ball (by linarith [h_theta_param.1]) ht)
  have w_is_grade_zero := h_theta_param.2.2 (mem_ball_self h_theta_param.1)
  have left_kernel_of_one_minus_eps : shift_le_out (Fintype.card (fin_g_coproduct (g + r)) * (Fintype.card (fin_g_coproduct (g + r)) * (N' * Real.exp Y) * N'))
      (upper_to_real_block (extend_action (γ * δ) (a.β a.c))) := by
    rw [((delta_eq_difference _).2.2.2 δ _ w_is_grade_zero).2.2.2 γ, ((h_main_implication _).2.2 γ).2 _ ((delta_eq_difference _).2.2.2 δ _ w_is_grade_zero).2.1, hc0]
    exact mul_closed_in (mul_closed_in (entrywise_bound_int_cast_iff.2 g1) hb) (entrywise_bound_int_cast_iff.2 g2)
  have z0 : ∀ t ∈ P, theta_series_lie_algebra.good_sequence_properties (lie_subalgebra_construction ⊥ (multiplicative_action_instance (γ * δ).1 (shift_indicator_def lam (a.β t₀)))) (multiplicative_action_instance (γ * δ).1 (shift_indicator_def lam (a.β t))) := fun t ht => by
    obtain ⟨-, a1, a2, -⟩ := cubic_diophantine_bound_for_helper_fn t ht
    obtain ⟨a3, a_le_t_minus_invR_times_J_with_Q⟩ := eval_gamma_decomposition choice_q_H_pi_bound double_poly_map galois_division_valuation hγ hδ (D.mem a1)
    obtain ⟨ackermann_bound_by_A, iterate_ack_four_le_ack_six⟩ := eval_gamma_decomposition choice_q_H_pi_bound double_poly_map galois_division_valuation hγ hδ (D.mem hT₀)
    rw [a_le_t_minus_invR_times_J_with_Q, iterate_ack_four_le_ack_six]
    exact lie_bracket_action_transfer choice_q_H_pi_bound double_poly_map galois_analytic_div hγ ((torus_properties_from_vanishing g r _ ackermann_bound_by_A).2.2.2 γ hγ) (by rw [h_remainder_bound_4, ← a2]; exact (torus_properties_from_vanishing g r _ a3).1)
  rw [← (eval_gamma_decomposition choice_q_H_pi_bound double_poly_map galois_division_valuation hγ hδ (D.mem hT₀)).2] at hG
  generalize γ * δ = κ at pp left_kernel_of_one_minus_eps z0 hG
  generalize γ₀ * δ₀ = infinite_place_coefficient_data at pp
  have pc : ∀ ω, matroid_structure_entropy_decomposition_determinant_4 (conjugated_representation κ ρ ω) (conjugated_representation infinite_place_coefficient_data π ω) := fun ω => (pp.mul choice_q_H_pi_bound double_poly_map (D.h_fixes_low_vectors ω)).mul choice_q_H_pi_bound double_poly_map (pp.action_preserves_membership choice_q_H_pi_bound double_poly_map)
  have idempotent_commutes_with_a : ∀ ω, multiplicative_action_instance (conjugated_representation κ ρ ω).1 (multiplicative_action_instance κ.1 (shift_indicator_def lam (a.β t₀))) = multiplicative_action_instance κ.1 (multiplicative_action_instance (ρ ω).1 (shift_indicator_def lam (a.β t₀))) := fun ω => by
    rw [← (eval_gamma_decomposition choice_q_H_pi_bound double_poly_map galois_division_valuation (pc ω).1 pp.1 (D.mem hT₀)).2, ← (eval_gamma_decomposition choice_q_H_pi_bound double_poly_map galois_division_valuation pp.1 (D.h_fixes_low_vectors ω).1 (D.mem hT₀)).2,
      number_theoretic_transfer.conjugation_formula_number_theoretic_transfer, inv_mul_cancel_right]
  have integrality_adjoint_kernel : ∀ w ∈ transcendence_flatness_framework (g + r), Eqv (3 * 2 ^ k') (sym (extend_action κ (a.β a.c))) (sym w) → galois_sum_bound_prop (B ^ inverse_jacobian_column) (shift_indicator_def lam w) := by
    intro w hw he
    have h1 : (1 : ℝ) ≤ 2 ^ k' := one_le_pow₀ one_le_two
    exact ⟨(hB lam w hw).1, (hB lam w hw).2.2 B bound_iterated (D.sz.trans card_le_two_pow_T) (bound_mono_real
      ((((h_k_exists_3 _ ((delta_eq_difference _).2.2.2 κ _ w_is_grade_zero).2.1).2.2.2 _ hw).2 _ (by linarith) he).2.2.2.2.1 _ left_kernel_of_one_minus_eps) le_two_pow_T)⟩
  have up : ∀ T : triplet_structure (g + r), galois_sum_bound_prop (B ^ inverse_jacobian_column) T → galois_sum_bound_prop (B ^ (inverse_jacobian_column + 1)) T := fun T h =>
    ⟨h.1, bound_mono_real h.2.1 n0_times_c0_cubed_bound, bound_mono_real h.2.2.1 n0_times_c0_cubed_bound, bound_mono_real h.2.2.2.1 n0_times_c0_cubed_bound, bound_mono_real h.2.2.2.2 n0_times_c0_cubed_bound⟩
  have conditional_diff : ∀ i j, Differentiable ℂ fun w : upper_triangle_function (g + r) => shift_indicator_def lam w i j := fun i j => by
    have : Differentiable ℂ fun w : upper_triangle_function (g + r) => sym w i j := by
      simp only [sym, Matrix.of_apply]
      split_ifs <;> exact differentiable_apply _
    exact this.add_const _
  have adic_complete_add_hom_zero : ∀ ω, sub_module_closure_inductive A (c₁ + 1) ω → galois_sum_bound_prop (B ^ inverse_jacobian_column) (multiplicative_action_instance (conjugated_representation κ ρ ω).1 (multiplicative_action_instance κ.1 (shift_indicator_def lam (a.β t₀)))) ∧
      divisibility_at_point (lie_subalgebra_construction ⊥ (multiplicative_action_instance κ.1 (shift_indicator_def lam (a.β t₀)))) (B ^ (inverse_jacobian_column + 1)) ((1 / 4) ^ n)
        (multiplicative_action_instance (conjugated_representation κ ρ ω).1 (multiplicative_action_instance κ.1 (shift_indicator_def lam (a.β t₀)))) := fun ω hω => by
    have s1 := (ch _ k a h_theta_param).2.2 Γ ρ A _ ω hch hω
    rw [← hk'] at s1
    obtain ⟨s2, cancellation_mod_three⟩ := ((ch _ k' a h_theta_param).1 _ s1).2.2 _ _ ((h_main_implication _).2.2 κ).1 fun v boolean_component_weight => ((delta_eq_difference _).2.2.2 κ v boolean_component_weight).2.1
    have w_of_EE_identity := ((delta_eq_difference _).2.2.2 (ρ ω) _ (main_hypotheses_conjunction_holds_q_submodule_and_formal_series t₀ hball)).2.1
    rw [idempotent_commutes_with_a, ← (hB lam _ (main_hypotheses_conjunction_holds_q_submodule_and_formal_series t₀ hball)).2.1 _ (D.h_fixes_low_vectors ω).1, ← (hB lam _ w_of_EE_identity).2.1 κ pp.1]
    have existence_bound_nat_param := integrality_adjoint_kernel _ ((delta_eq_difference _).2.2.2 κ _ w_of_EE_identity).2.1 (prop _ k' 0 _ _ (fun _ => 0) 0 ∅ s2 (differentiable_const _) cancellation_mod_three
      (fun _ _ _ => norm_zero.le) (fun z hz => absurd hz (Finset.notMem_empty z)) (by simp) t₀ hball).2
    exact ⟨existence_bound_nat_param, up _ existence_bound_nat_param, fun F M hF hM h0 => (prop _ k' n _ _ (fun w => F (shift_indicator_def lam w)) M P s2 (hF _ conditional_diff) cancellation_mod_three
      (fun w hw he => hM _ (up _ (integrality_adjoint_kernel w hw he))) (fun t ht => ⟨(cubic_diophantine_bound_for_helper_fn t ht).1, h0 _ (by
        rw [number_theoretic_transfer.map_beta_commutes_with_evaluation, (hB lam _ (main_hypotheses_conjunction_holds_q_submodule_and_formal_series t (cubic_diophantine_bound_for_helper_fn t ht).1)).2.1 κ pp.1]; exact z0 t ht)⟩) n1 t₀ hball).1⟩
  have wd : ∀ ω ∈ A, sub_module_closure_inductive A (c₁ + 1) ω := fun ω hω => ⟨[ω], by simp, by simpa using hω, by simp⟩
  have v1 := (adic_complete_add_hom_zero 1 ⟨[], by simp, by simp, rfl⟩).1
  rw [map_one, gl_rep_one] at v1
  have s0 : theta_series_lie_algebra.delta_i (multiplicative_action_instance κ.1 (shift_indicator_def lam (a.β t₀))) ∈ symm_implies g := v1.1.right
  have F := number_theoretic_transfer.conjugated_family_preserves_structure choice_q_H_pi_bound D.pure fun _ => infinite_place_coefficient_data
  have hm : ∀ T ∈ 𝒯, (fun _ => theta_series_lie_algebra.delta_i (multiplicative_action_instance κ.1 T)) ∈ number_theoretic_transfer.map_submodule_by_linear (fun _ => infinite_place_coefficient_data) '' ((fun T _ => theta_series_lie_algebra.delta_i T) '' 𝒯) := fun T hT =>
    ⟨_, ⟨T, hT, rfl⟩, funext fun _ => (pp.delta_i choice_q_H_pi_bound double_poly_map ad_J_is_idempotent_cubed (D.mem hT)).symm⟩
  have ad := adm g r _ _ 𝔥 U L _ ((hG.2.2.1.map _).smul _) hG.2.2.2.2.2.1 hG.2.2.2.2.2.2.1
  have pu := h₁ Γ (conjugated_representation κ ρ) (conjugated_representation infinite_place_coefficient_data π) _ A _ _ N' 𝔥 _ _ F D.gen (bound_iterated.trans x1) (block_matrix_assembly.trans x1) (fun ω hω => by
      obtain ⟨a1, -, a2, -⟩ := (adic_complete_add_hom_zero ω (wd ω hω)).1
      have a3 : theta_series_lie_algebra.delta_i _ ∈ symm_implies g := a1.2
      rw [(pc ω).delta_i choice_q_H_pi_bound double_poly_map ad_J_is_idempotent_cubed v1.1] at a2 a3
      have a_le_t_minus_invR_times_J_with_Q := (hE _ s0).1 (conjugated_representation infinite_place_coefficient_data π ω)
      exact ⟨entrywise_bound_int_cast_iff.1 (bound_mono_real (((hE _ s0).2.2.2 _ a3).1 _ 1 _ zero_le_one v1.2.2.1 a2 fun x => by
          rw [one_pow, one_mul]; exact (a_le_t_minus_invR_times_J_with_Q x).le) c0_prime_bound),
        entrywise_bound_int_cast_iff.1 (bound_mono_real (((hE _ a3).2.2.2 _ s0).1 _ 1 (coord_is_special ℝ (conjugated_representation infinite_place_coefficient_data π ω)⁻¹) zero_le_one a2 v1.2.2.1 fun x => by
          rw [one_pow, one_mul, ← a_le_t_minus_invR_times_J_with_Q, Matrix.mulVec_mulVec, gamma_matrix_norm_inverse_right, Matrix.one_mulVec]) c0_prime_bound)⟩)
    hG.2.2.2.2.2.2.2.1 (fun T hT => ((ad T hT.1).1 hT).1) (z0 t₀ ht₀) (hm _ hT₀) (up _ v1)
    (fun ω => (pc ω).delta_i choice_q_H_pi_bound double_poly_map ad_J_is_idempotent_cubed v1.1) (fun ω ⟨L, a1, a2⟩ => (adic_complete_add_hom_zero ω ⟨L, a1.trans (Nat.le_succ _), a2⟩).2)
    (by positivity) (submatrix_2 _ (Nat.le_add_right _ _))
  intro ω hω
  have a1 := h₂ _ _ N' q v₀ s₀ 𝔥 U L _ _ _ (bound_iterated.trans x1) (block_matrix_assembly.trans x1) hG (z0 t₀ ht₀) (pc ω).1 (adic_complete_add_hom_zero ω (wd ω hω)).2
    (by rw [idempotent_commutes_with_a]; exact pu _ (hm _ (D.lift_matrix_invariance ω _ hT₀))) (fun x hx => by
      rw [← (pc ω).2]
      refine fix g ((fun τ => τ false) '' _) _ x ⟨_, _, hm _ hT₀, rfl⟩ ?_ (F.four false ω) ?_ ?_
      · rintro _ ⟨τ, hτ, rfl⟩
        exact F.mem τ hτ false
      · rintro _ ⟨τ, hτ, rfl⟩
        exact ⟨_, F.lift_matrix_invariance ω⁻¹ τ hτ, by rw [← map_inv]⟩
      · rintro _ ⟨τ, hτ, rfl⟩
        exact commutes_with_span hx (pu τ hτ).2.2) (by positivity) (submatrix_2 _ (Nat.le_add_left _ _))
  have a2 := lie_bracket_action_transfer choice_q_H_pi_bound double_poly_map galois_analytic_div (pp.action_preserves_membership choice_q_H_pi_bound double_poly_map).1 (divisibility_symmetry κ ((torus_properties_from_vanishing g r _ (D.mem hT₀)).2.2.2 κ pp.1)) a1
  rwa [idempotent_commutes_with_a, ← (eval_gamma_decomposition choice_q_H_pi_bound double_poly_map galois_division_valuation (pp.action_preserves_membership choice_q_H_pi_bound double_poly_map).1 pp.1 (D.mem (D.lift_matrix_invariance ω _ hT₀))).2, inv_mul_cancel, gl_rep_one] at a2
end theta_series_lie_algebra.height_bounds_and_theta_series_approximation.growth_bound_def
end
