import Proofs.diophantine_approximation_bounds_4
import Proofs.bounded_representations
import Proofs.good_triples_height
import Proofs.valuation_uniformizer
import Proofs.descent_height_axioms
set_option autoImplicit false
noncomputable section
section
namespace theta_series_lie_algebra.derivation_eval_structure
open Matrix Complex matrix_quadratic_form_bounds NumberField
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation (vector_field_and_frame_conditions minimal_height_height_bounds_and_theta_series_approximation polynomial_data_structure scaling_factor_existence automorphic_data_structure_automorphic_equivariance_bounds lie_algebra_approximation_property exists_nontrivial_section_with_bound bounded_by_X floor_power_bound_existence descent_with_degree_bound_height_bounds_and_theta_series_approximation quotient_ker_one_minus_sigma_mod_range symmetric_submodule ht p_adic_condition inner_derivation_mod valuation_ring_contraction family_of_points pairwise_comparison_bound flat_instance_indexed_norm_entropy_fiber divisibility_and_valuation_minimization toroidal_decomposition_data algebraic_structure_data_centralizer_adjoin_approximation mod_p_map)
open theta_series_lie_algebra.lie_algebra_height_and_submodule (triangular_group_structure extract_witness_from_existential_bounded_field_degree_framework Ext main_conjugation_result universal_product_expansion_holds prime_ideal_divisibility_tools theta_value_rationality_bound character_exponential_field_bound)
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation.G (matrix_map_K_to_C map_mem_extension linear_map_preserves_extension mem_extension_iff_map mem_extension_implies_mem commutator_preserves_extension lie_subalgebra_of_predicate ad_real_span_closure normalizer_iff_bracket_in_subalgebra indicator_vec imag_det_def pp good_data)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}
set_option maxHeartbeats 400000 in
theorem step_increment_structure_compatibility_and_submodule_decomposition (E : Ext) (h0 : quotient_ker_one_minus_sigma_mod_range) (wt : flat_instance_indexed_norm_entropy_fiber) (entropy_bound_function : height_bounds_and_theta_series_approximation.bilinear_evaluation_property) (card_bound_2 : pair_product_compatibility_axioms) {M j R₀ : ℕ} (l : height_bounds_and_theta_series_approximation.Lw g M) (hR : approximation_growth_bounds.growth_param_conditions R₀)
    (hg : g ≤ R₀) (hr : r ≤ R₀) (hM : M ≤ R₀) (rc : height_bounds_and_theta_series_approximation.valuation_subring_bounded_condition j R₀ g r M fun _ T' O => divisibility_and_valuation_minimization M T' O ∧ ¬ toroidal_decomposition_data M ⊥ T' O) :
    height_bounds_and_theta_series_approximation.valuation_subring_bounded_condition (j + 2) (approximation_growth_bounds.E 1 R₀) g r M fun _ T' O => divisibility_and_valuation_minimization M T' O := by
  obtain ⟨cc, involution_irreducible_submodule_result, rc⟩ := rc
  obtain ⟨_, _, h_mu_property, -⟩ := l.2.1 g (.inl rfl)
  have graded_alg_hom_iterated := E.b.2.2.2.2.1 g r M _ _ h_mu_property
  have M0 := h_mu_property.compatible_structure_canonical_family.1
  obtain ⟨q, eq⟩ : ∃ q, Fintype.card (coefficient_sum_type g r M) ^ 2 = q := ⟨_, rfl⟩
  have hq := eq.le
  have F_j_maps_into_G := (((polynomial_growth_bounds_5.const 3).mul ((polynomial_growth_bounds_5.const q).pow 2)).mul polynomial_growth_bounds_5.identity_is_polynomial_growth).add polynomial_growth_bounds_5.iterate_R_ge_two
  have h_orthogonal_family_z := (((polynomial_growth_bounds_5.const (Fintype.card (optional_ordered_pair r → separating_model_data g M))).mul (((polynomial_growth_bounds_5.iterate_R_ge_two.mul F_j_maps_into_G).add polynomial_growth_bounds_5.one_2).pow (Fintype.card (algebraic_structure_data_centralizer_adjoin_approximation r)))).mul
    (F_j_maps_into_G.mul ((F_j_maps_into_G.mul F_j_maps_into_G).mul (polynomial_growth_bounds_5.one_2.add ((polynomial_growth_bounds_5.const q).mul (polynomial_growth_bounds_5.iterate_R_ge_two.mul F_j_maps_into_G)))))).add polynomial_growth_bounds_5.one_2
  obtain ⟨nat_matrix_to_int, h_basis_3, h_combined_result⟩ := h_orthogonal_family_z.bound_witness (c' := approximation_growth_bounds.iterated_power_tower_bounded_height_finiteness 40 R₀) ((by rw [← eq]; repeat' first | (apply approximation_growth_bounds.Le.mu_applied_to_base; with_reducible assumption) | (apply approximation_growth_bounds.Le.le_transitive_in_level; with_reducible assumption; decide) | (apply approximation_growth_bounds.Le.self_2; decide) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.Le.le_fin_card | apply approximation_growth_bounds.Le.le_sum_card_x | apply approximation_growth_bounds.Le.le_prod_card | apply approximation_growth_bounds.Le.le_option_card | apply approximation_growth_bounds.Le.le_subtype_card | apply approximation_growth_bounds.Le.le_fun_card) : approximation_growth_bounds.Le 40 (approximation_growth_bounds.E 0 R₀) _) hR)
  replace h_orthogonal_family_z : polynomial_growth_bounds_5 nat_matrix_to_int _ := h_combined_result
  replace h_basis_3 : ∀ i, approximation_growth_bounds.Le (i + 40) (approximation_growth_bounds.E 0 R₀) nat_matrix_to_int := fun i _ => h_basis_3.trans (approximation_growth_bounds.iterated_op_monotone (Nat.le_add_left _ _) _)
  have w_is := (((polynomial_growth_bounds_5.const 3).mul polynomial_growth_bounds_5.identity_is_polynomial_growth).mul h_orthogonal_family_z).pow cc
  obtain ⟨c, quarter_min, hc⟩ := ((((w_is.add (h_orthogonal_family_z.mul w_is)).add (polynomial_growth_bounds_5.const M)).add ((polynomial_growth_bounds_5.const 3).mul F_j_maps_into_G)).add
    (((polynomial_growth_bounds_5.const 3).mul polynomial_growth_bounds_5.identity_is_polynomial_growth).mul h_orthogonal_family_z)).bound_witness (approximation_growth_bounds.approximate_function (k := 0) hR (by rw [← eq]; repeat' first | exact h_basis_3 _ | (apply approximation_growth_bounds.Le.mu_applied_to_base; with_reducible assumption) | (apply approximation_growth_bounds.Le.le_transitive_in_level; with_reducible assumption; decide) | (apply approximation_growth_bounds.Le.self_2; decide) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.Le.le_fin_card | apply approximation_growth_bounds.Le.le_sum_card_x | apply approximation_growth_bounds.Le.le_prod_card | apply approximation_growth_bounds.Le.le_option_card | apply approximation_growth_bounds.Le.le_subtype_card | apply approximation_growth_bounds.Le.le_fun_card)))
  clear h_basis_3 h_combined_result eq
  refine ⟨c, quarter_min, fun A A2 => ?_⟩
  have hc := (hc A A2).2
  simp only [Nat.cast_ofNat] at hc
  have q0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  obtain ⟨n, n0, n1, shift_two⟩ : ∃ n : ℕ, 0 < n ∧ 3 * (q : ℝ) ^ 2 * A ≤ n ∧ (n : ℝ) ≤ 3 * (q : ℝ) ^ 2 * A + 2 :=
    ⟨⌈3 * (q : ℝ) ^ 2 * A⌉₊ + 1, Nat.succ_pos _, by push_cast; linarith [Nat.le_ceil (3 * (q : ℝ) ^ 2 * A)],
      by push_cast; linarith [Nat.ceil_lt_add_one (show 0 ≤ 3 * (q : ℝ) ^ 2 * A by positivity)]⟩
  generalize 3 * (q : ℝ) ^ 2 * A + 2 = F at hc shift_two
  have ackermann_13 : 0 ≤ F := (Nat.cast_nonneg n).trans shift_two
  obtain ⟨Z, one_point_weighted_sum_probabilistic_independence_bounds⟩ : ∃ Z : ℝ, Fintype.card (optional_ordered_pair r → separating_model_data g M) * (2 * F + 1) ^ Fintype.card (algebraic_structure_data_centralizer_adjoin_approximation r) *
    (F * (F * F * (1 + q * (2 * F)))) + 1 = Z := ⟨_, rfl⟩
  rw [one_point_weighted_sum_probabilistic_independence_bounds] at hc
  have bounded_height_and_index : 1 ≤ Z := one_point_weighted_sum_probabilistic_independence_bounds ▸ le_add_of_nonneg_left (by positivity)
  have coeff_map_ideal_image : 2 ≤ 3 * A * Z := by nlinarith
  obtain ⟨B, le_power_sum_bound, rc⟩ := rc _ coeff_map_ideal_image
  have vanishing_propagation : 0 ≤ (3 * A * Z) ^ cc := by positivity
  generalize (3 * A * Z) ^ cc = W at hc rc vanishing_propagation
  have root_finset : 0 ≤ Z * W := by positivity
  have existential_witness : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  refine ⟨3 * n + B, (add_comm _ _).trans_le (approximation_growth_bounds.le_power_sum_bound (hR.E 1) (approximation_growth_bounds.E_geq_R_monotone_lower_bound 1 R₀) quarter_min (by linarith) (by linarith)
    (by push_cast; linarith) le_power_sum_bound), fun 𝔲 T T' k _ y y' hu hT hT' => ?_⟩
  have y0_in_domain_X := ht_nonneg_height_degree_bounds_3 y
  have key : ∀ Q : ValuationSubring ℂ → Prop, p_adic_condition k (fun O => inner_derivation_mod (scaling_factor_existence (co M T)) (scaling_factor_existence (co M T')) O ∧
      (divisibility_and_valuation_minimization M T' O ∧ ¬ toroidal_decomposition_data M ⊥ T' O) ∧ Q O) (ht y / (3 * A * Z) + W) →
      (∀ c (a : algebraic_structure_data_centralizer_adjoin_approximation r → ℤ) O, (∀ m, |a m| ≤ n) → expressible_by_small_shifted_circuit M T' k c a O → Q O → pair_well_formed g (Submodule.span ℚ {ceil_t_pow a}) ≤ combined_lie_algebra 𝔲 T' →
        ∀ T₁ ∈ theta_series_lie_algebra.shifted_set (pair_well_formed g (Submodule.span ℚ {ceil_t_pow a})) T, ∀ T₁' ∈ theta_series_lie_algebra.shifted_set (pair_well_formed g (Submodule.span ℚ {ceil_t_pow a})) T',
        ∀ (K : vector_field_and_frame_conditions) [NumberField K] z z', family_of_points M T₁ K z → family_of_points M T₁' K z' → p_adic_condition K (fun O => inner_derivation_mod (scaling_factor_existence (co M T₁))
          (scaling_factor_existence (co M T₁')) O ∧ divisibility_and_valuation_minimization M T₁' O ∧ ¬ toroidal_decomposition_data M ⊥ T₁' O) (ht z / (3 * A * Z) + W)) →
      p_adic_condition k (fun O => inner_derivation_mod (scaling_factor_existence (co M T)) (scaling_factor_existence (co M T')) O ∧ divisibility_and_valuation_minimization M T' O ∧ Q O) (ht y / A + A ^ c) := by
    classical
    intro Q w_of_EE_identity H
    refine wt_vanishes_off_diagonal (by positivity) fun _ ⟨⟨σ, _, e⟩, _⟩ => ?_
    have hy := height_bound_under_sigma h0 σ hT.2.2 (fun i => (hT'.2.2 i).trans (congrFun e i)) hq
    have w_of_WEx_identity := sufficient_condition_multiplicative (Q := fun O => ∃ i, y' i ≠ 0 ∧ ∃ π : k, O.valuation (π : ℂ) < 1 ∧
      O.valuation (y' i : ℂ) ≤ O.valuation (π : ℂ) ^ n) (t := ht y' / n) wt (Finset.univ.filter fun i => y' i ≠ 0) _
      (fun i hi => wt_monotone ((wt k).2.2.1 (y' i) n (Finset.mem_filter.1 hi).2 n0) (fun _ => id)
        (div_le_div_of_nonneg_right (logheight_eq_finrank_ratio h0 k (y' i) ▸ le_ht_structure_compatibility_and_submodule_decomposition h0 y' i) (Nat.cast_nonneg n)))
      fun O _ ⟨i, a, b⟩ => ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, a⟩, b⟩
    have W_cubed_zero := sufficient_condition_multiplicative (Q := fun O => ∃ c, ∃ a : algebraic_structure_data_centralizer_adjoin_approximation r → ℤ, (∀ m, |a m| ≤ n) ∧ inner_derivation_mod (scaling_factor_existence (co M T)) (scaling_factor_existence (co M T')) O ∧ expressible_by_small_shifted_circuit M T' k c a O ∧ Q O)
      (t := n * (n * n * ((1 + q * (2 * n)) * (ht y / (3 * A * Z) + W)))) wt
      (Finset.univ ×ˢ Fintype.piFinset fun _ : algebraic_structure_data_centralizer_adjoin_approximation r => Finset.Icc (-(n : ℤ)) n)
      (fun p O => inner_derivation_mod (scaling_factor_existence (co M T)) (scaling_factor_existence (co M T')) O ∧ expressible_by_small_shifted_circuit M T' k p.1 p.2 O ∧ Q O)
      (fun p hp => wt_vanishes_off_diagonal (by positivity) fun O ⟨_, b, d⟩ => by
        have ha : ∀ m, |p.2 m| ≤ n := fun m =>
          abs_le.2 (Finset.mem_Icc.1 (Fintype.mem_piFinset.1 (Finset.mem_product.1 hp).2 m))
        refine wt_monotone (counting_bound_with_heights E h0 wt (by linarith) vanishing_propagation hq hT hT' p.1 ha (H _ _ O ha b d fun x hx => ?_))
          (fun _ x => ⟨x.1, x.2.1⟩) le_rfl
        obtain ⟨bound_iterated, k_leq_R_bound, card_le_two_pow_T, -, π, block_matrix_assembly, le_two_pow_T, poly_struct_invariance⟩ := b
        obtain ⟨_, s, rfl⟩ := (isunit_equiv_mod_p E).1 hx
        obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 s
        have := (theta_series_lie_algebra.minimal_sub_object T').smul_mem (t * 2) (entropy_bound_function g M l r T' k y' O π p.1 _ p.2 hT' bound_iterated k_leq_R_bound block_matrix_assembly le_two_pow_T
          (((symmetric_matrix_from_quadratic_form_is_symm p.2).map _).smul _) card_le_two_pow_T fun o => ⟨half_rational_eval_gives_a p.2 o, poly_struct_invariance o⟩)
        rw [tuple_smul _ _ _ _ _ E.weight_div_mul_left.1, smul_smul] at this
        exact le_sup_left (b := pair_well_formed g 𝔲) (by simpa [ceil_t_pow] using this))
      fun O _ ⟨c, a, ha, b⟩ => ⟨(c, a), Finset.mem_product.2 ⟨Finset.mem_univ _,
        Fintype.mem_piFinset.2 fun m => Finset.mem_Icc.2 (abs_le.1 (ha m))⟩, b⟩
    refine wt_monotone (sufficient_condition_with_valuation wt M0 (valuation_subring_additive wt w_of_EE_identity (valuation_subring_additive wt (wt_monotone w_of_WEx_identity (fun _ => id) (mul_le_mul_of_nonneg_right
      (Nat.cast_le.2 ((Finset.card_le_univ _).trans (by rwa [Fintype.card_prod, ← sq])))
      (div_nonneg (ht_nonneg_height_degree_bounds_3 y') (Nat.cast_nonneg n)))) W_cubed_zero fun _ _ => id) ?_)) (fun _ => id)
      ((add_le_add_left (real_inequality_chain_structure_compatibility_and_submodule_decomposition y0_in_domain_X (by linarith) bounded_height_and_index q0 (Nat.cast_pos.2 n0) n1 hy ?_) _).trans (by linarith))
    · rintro O ⟨p, hp, vp⟩ ⟨⟨mv, combined_gauge_map, hQ⟩, unit_divisor⟩
      refine or_iff_not_imp_left.2 fun twisted_coeval_term => or_iff_not_imp_left.2 fun lie_subalgebra_construction => ?_
      obtain ⟨π, h_valuation_lt_one, pi_ne_zero_3, col_defect_vanishes⟩ := discrete_valuation_uniformizer_exists k hp.ne_zero vp
      have v0 : O.valuation (π : ℂ) ≠ 0 := (map_ne_zero _).2 fun x => pi_ne_zero_3 (Subtype.ext x)
      have quarter_min : ∀ o, ∃ s, co M T' (o, s) ≠ 0 ∧ ∀ s', O.valuation (co M T' (o, s')) ≤ O.valuation (co M T' (o, s)) :=
        fun o => by
          obtain ⟨s₀, h₀⟩ := (graded_alg_hom_iterated.off T' hT'.1).2 o
          have : Nonempty (separating_model_data g M) := ⟨s₀⟩
          obtain ⟨s, h⟩ := Finite.exists_max fun s => O.valuation (co M T' (o, s))
          exact ⟨s, fun z => h₀ (by simpa [z] using h s₀), h⟩
      choose s s0 hs using quarter_min
      have ne : ∀ o o', y' ((o, s o), (o', s o')) ≠ 0 := fun o o' z =>
        div_ne_zero (s0 o) (s0 o') ((hT'.2.2 ((o, s o), (o', s o'))).symm.trans (congrArg Subtype.val z))
      choose a ha using fun m => col_defect_vanishes (y' (bounded_integrality_implies_subring s m)) (ne _ _)
      have ha' := ha
      simp only [hT'.2.2] at ha'
      refine ⟨s, a, fun m => abs_le.2 ⟨le_of_not_gt fun x => lie_subalgebra_construction ⟨_, ne none (some m), π, h_valuation_lt_one, ?_⟩,
        le_of_not_gt fun x => lie_subalgebra_construction ⟨_, ne (some m) none, π, h_valuation_lt_one, ?_⟩⟩, mv, ⟨unit_divisor, combined_gauge_map, hs, fun z => twisted_coeval_term ⟨mv, ⟨combined_gauge_map,
          valuation_power_negation hs v0 ha' (zero_mem _) fun m => by simp [mod_p_map, z]⟩, hQ⟩, π, h_valuation_lt_one, pi_ne_zero_3, ha'⟩, hQ⟩
      · rw [hT'.2.2, scaling_factor_existence, ← inv_div, map_inv₀, ← zpow_natCast]
        exact (congrArg (·⁻¹) (ha' m)).le.trans ((_root_.zpow_neg _ _).ge.trans
          (zpow_le_zpow_right_of_le_one₀ (zero_lt_iff.2 v0) h_valuation_lt_one.le (by omega)))
      · rw [← zpow_natCast]
        exact (ha m).le.trans (zpow_le_zpow_right_of_le_one₀ (zero_lt_iff.2 v0) h_valuation_lt_one.le x.le)
    · have t0 : 0 ≤ ht y / (3 * A * Z) + W := by positivity
      generalize ht y / (3 * A * Z) + W = t at t0
      rw [Finset.card_product, Fintype.card_piFinset, Finset.prod_const, Int.card_Icc, Finset.card_univ, Finset.card_univ,
        show ((n : ℤ) + 1 - -n).toNat = 2 * n + 1 by omega, ← one_point_weighted_sum_probabilistic_independence_bounds]
      push_cast
      calc _ ≤ Fintype.card (optional_ordered_pair r → separating_model_data g M) * (2 * F + 1) ^ Fintype.card (algebraic_structure_data_centralizer_adjoin_approximation r) *
            (F * (F * F * ((1 + q * (2 * F)) * t))) := by gcongr
        _ ≤ _ := by linarith
  obtain ⟨r1, r2⟩ := rc 𝔲 T T' k y y' hu hT hT'
  refine ⟨or_iff_not_imp_right.2 fun nb => wt_monotone (key (fun _ => True) (wt_monotone (r1.resolve_right fun x => nb
      (count_monotonicity x (by linarith))) (fun _ x => ⟨x.1, x.2.1⟩) le_rfl) fun c a O ha _ _ le T₁ w T₁' w' K _ z z' p p' => ?_)
      (fun _ x => ⟨x.1, x.2, trivial⟩) le_rfl, or_iff_not_imp_right.2 fun upper_triangular_forces_zero_column => key _ (r2.resolve_right fun x => upper_triangular_forces_zero_column
      (nat_relation_monotone_in_bound x (Nat.le_add_left _ _))) fun c a O ha b hQ le T₁ w T₁' w' K _ z z' p p' => ?_⟩
  · exact (rc _ T₁ T₁' K z z' (property_closed_under_sup hu (span_satisfies_symplectic_condition a)) p p').1.resolve_right fun x => nb (count_monotonicity
      (bound_under_join_structure_compatibility_and_submodule_decomposition_3 E card_bound_2 hu (span_satisfies_symplectic_condition a) (span_bounded_rank ha) hT.1 hT'.1 le w w' x) (by push_cast; linarith))
  have hk : ceil_t_pow a ∈ 𝔲 := by_contra fun noetherian_implies_factorization_opaque => upper_triangular_forces_zero_column ⟨_, (((E.weight_div_mul_left.2.2.2.2.1 g r).2.2 T' hT'.1).2.2.2.2.2 _ (span_satisfies_symplectic_condition a)).2.1,
    fun X x => ⟨x.1, orthogonal_antitone le x.2⟩, fun sub => by
      obtain ⟨X, x, e⟩ := exists_shift_adjusting E hT'.1 (S := matrix_map_K_to_C ℂ (ceil_t_pow a)) (((symmetric_matrix_from_quadratic_form_is_symm a).map _).map _)
      obtain ⟨S, s, e'⟩ := (mem_iff_structure_compatibility_and_submodule_decomposition_3 E).1 (sub ⟨x, (mem_iff_structure_compatibility_and_submodule_decomposition_3 E).2 ⟨_, map_mem_extension (Submodule.mem_span_singleton_self _),
        by rw [e, add_sub_cancel_left]⟩⟩).2
      rw [e, add_sub_cancel_left, tuple_eq_iff _ _ _ _ _ _ _ _ E.weight_div_mul_left.1] at e'
      exact noetherian_implies_factorization_opaque (mem_extension_implies_mem (e'.2.2.2 ▸ s)),
    bounded_degree_leq ((preserves_properties E (span_satisfies_symplectic_condition a)).2 _ (bound_matrix_monotone (span_bounded_rank ha) (Nat.le_add_right _ _)))⟩
  have choice_q_H_pi_bound := (Submodule.span_singleton_le_iff_mem _ _).2 hk
  obtain ⟨-, -, card_le_two_pow_T, -, π, -, le_two_pow_T, poly_struct_invariance⟩ := b
  have no := hQ.resolve_right (valuation_power_negation card_le_two_pow_T ((map_ne_zero _).2 fun x => le_two_pow_T (Subtype.ext x)) poly_struct_invariance (𝔲.smul_mem _ hk) (half_rational_eval_gives_a a))
  exact wt_monotone ((rc 𝔲 T₁ T₁' K z z' hu p p').2.resolve_right fun x => upper_triangular_forces_zero_column (bound_additivity_under_extension E hu choice_q_H_pi_bound (span_bounded_rank ha) hT'.1 w' x))
    (fun _ x => ⟨x.1, x.2, .inl fun o => no (orbit_membership_transfer E (fun γ h => ((graded_alg_hom_iterated.mem γ).1 h).1) hT'.1
      ⟨w.1, orthogonal_antitone (property_monotone_finset E choice_q_H_pi_bound) w.2⟩ ⟨w'.1, orthogonal_antitone (property_monotone_finset E choice_q_H_pi_bound) w'.2⟩ o)⟩) le_rfl
end theta_series_lie_algebra.derivation_eval_structure
end
section
namespace theta_series_lie_algebra.derivation_eval_structure
open Matrix Complex matrix_quadratic_form_bounds NumberField
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation (vector_field_and_frame_conditions minimal_height_height_bounds_and_theta_series_approximation polynomial_data_structure scaling_factor_existence automorphic_data_structure_automorphic_equivariance_bounds lie_algebra_approximation_property exists_nontrivial_section_with_bound bounded_by_X floor_power_bound_existence descent_with_degree_bound_height_bounds_and_theta_series_approximation quotient_ker_one_minus_sigma_mod_range symmetric_submodule ht p_adic_condition inner_derivation_mod valuation_ring_contraction family_of_points pairwise_comparison_bound flat_instance_indexed_norm_entropy_fiber divisibility_and_valuation_minimization toroidal_decomposition_data algebraic_structure_data_centralizer_adjoin_approximation mod_p_map)
open theta_series_lie_algebra.lie_algebra_height_and_submodule (triangular_group_structure extract_witness_from_existential_bounded_field_degree_framework Ext main_conjugation_result universal_product_expansion_holds prime_ideal_divisibility_tools theta_value_rationality_bound character_exponential_field_bound)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}
theorem monotone_in_indices {j j' b b' M : ℕ} {P} (h : height_bounds_and_theta_series_approximation.valuation_subring_bounded_condition j b g r M P) (hj : j ≤ j') (hb : b ≤ b') : height_bounds_and_theta_series_approximation.valuation_subring_bounded_condition j' b' g r M P :=
  h.imp fun _ x => ⟨x.1.trans hb, fun A a => (x.2 A a).imp fun _ y =>
    ⟨y.1.trans ((approximation_growth_bounds.E_monotone j (Nat.add_le_add_right hb _)).trans (approximation_growth_bounds.E_mono_left hj _)), y.2⟩⟩
theorem main_estimate_structure_compatibility_and_submodule_decomposition (h0 : quotient_ker_one_minus_sigma_mod_range) (wt : flat_instance_indexed_norm_entropy_fiber) (gc : galois_equivariance_prop) {M c2 j R₀ : ℕ} (M0 : 0 < M) (z_sub_x_ne_zero : 8 ∣ M) (hR : approximation_growth_bounds.growth_param_conditions R₀) (hM : M ≤ R₀)
    (k_leq_R_bound : c2 ≤ R₀) (hq : ∀ a ≤ g, Fintype.card (coefficient_sum_type a r M) ^ 2 ≤ R₀)
    (ih : ∀ a < g, height_bounds_and_theta_series_approximation.valuation_subring_bounded_condition j R₀ a r M (fun _ _ _ => True) ∧ galois_conjugation_condition a M)
    (d2 : ∀ (X : ℝ) (T : triplet_structure (g + r)) (k : vector_field_and_frame_conditions) [NumberField k] y, 2 ≤ X →
      family_of_points M T k y → bounded_by_X X T → ∃ g₀ < g, ∃ (T₀ : triplet_structure (g₀ + r)) (theta_series_sub : Sub r) (k₀ : vector_field_and_frame_conditions) (_ : NumberField k₀) (y₀ : _ → k₀),
      k ≤ k₀ ∧ (Module.finrank ℚ k₀ : ℝ) ≤ X ^ c2 * Module.finrank ℚ k ∧ family_of_points M T₀ k₀ y₀ ∧ ht y₀ ≤ X ^ c2 * (ht y + 1) ∧
      automorphic_data_structure_automorphic_equivariance_bounds theta_series_sub ∧ ∀ (σ : ℂ ≃+* ℂ) T' union_finset 𝔲 (Y : ℝ), automorphic_data_structure_automorphic_equivariance_bounds 𝔲 → σ (height_bounds_and_theta_series_approximation.epsilon_M M) = height_bounds_and_theta_series_approximation.epsilon_M M → F.filtered_module_data (extended_siegel_domain g r) (theta_series_lie_algebra.co M) σ T T' →
      F.filtered_module_data (extended_siegel_domain g₀ r) (theta_series_lie_algebra.co M) σ T₀ union_finset → lie_algebra_approximation_property (𝔲 ⊔ theta_series_sub) Y union_finset T₀ → lie_algebra_approximation_property 𝔲 ((X + Y) ^ c2) T' T) :
    ∃ c ≤ approximation_growth_bounds.iterated_power_tower_bounded_height_finiteness 99 R₀, ∀ A : ℝ, 2 ≤ A → ∀ (𝔲 : Sub r) (T T' : triplet_structure (g + r)) (k : vector_field_and_frame_conditions) [NumberField k] y y', automorphic_data_structure_automorphic_equivariance_bounds 𝔲 → family_of_points M T k y →
      family_of_points M T' k y' → bounded_by_X A T' →
      p_adic_condition k (inner_derivation_mod (scaling_factor_existence (theta_series_lie_algebra.co M T)) (scaling_factor_existence (theta_series_lie_algebra.co M T'))) (ht y / A + A ^ c) ∨ lie_algebra_approximation_property 𝔲 (A ^ c) T T' := by
  classical
  choose! c0 hc1 hc0 using fun a ha => (ih a ha).1
  obtain ⟨c1, bound_iterated, hc1⟩ : ∃ c1 ≤ R₀, ∀ a < g, c0 a ≤ c1 := ⟨_, le_rfl, hc1⟩
  obtain ⟨q, trace_of_triple_product, hq⟩ : ∃ q ≤ R₀, ∀ a ≤ g, Fintype.card (coefficient_sum_type a r M) ^ 2 ≤ q := ⟨_, le_rfl, hq⟩
  have pE := polynomial_growth_bounds_5.identity_is_polynomial_growth.pow c2
  have w_is := (((((polynomial_growth_bounds_5.const q).add polynomial_growth_bounds_5.one_2).pow 2).mul (pE.pow 4)).mul polynomial_growth_bounds_5.identity_is_polynomial_growth).pow c1
  obtain ⟨c, quarter_min, hc⟩ := (((polynomial_growth_bounds_5.one_2.add ((pE.pow 3).mul w_is)).add (polynomial_growth_bounds_5.const M)).add ((polynomial_growth_bounds_5.identity_is_polynomial_growth.add w_is).pow c2)).bound_witness (approximation_growth_bounds.le_ninety_nine_bound_approximation_growth_bounds hR (by repeat' first | (apply approximation_growth_bounds.Le.mu_applied_to_base; with_reducible assumption) | (apply approximation_growth_bounds.Le.le_transitive_in_level; with_reducible assumption; decide) | (apply approximation_growth_bounds.Le.self_2; decide) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.Le.le_fin_card | apply approximation_growth_bounds.Le.le_sum_card_x | apply approximation_growth_bounds.Le.le_prod_card | apply approximation_growth_bounds.Le.le_option_card | apply approximation_growth_bounds.Le.le_subtype_card | apply approximation_growth_bounds.Le.le_fun_card)))
  refine ⟨c, quarter_min, fun A A2 𝔲 T T' k _ y y' hu hT hT' height_data_distance => or_iff_not_imp_right.2 fun nb => ?_⟩
  clear quarter_min hR
  have hc := (hc A A2).2
  beta_reduce at hc
  have A_succ2_E1 : 1 ≤ A ^ c2 := one_le_pow₀ (by linarith)
  have q0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have coeff_map_ideal_image : 2 ≤ ((q : ℝ) + 1) ^ 2 * (A ^ c2) ^ 4 * A := A2.trans (le_mul_of_one_le_left (by linarith)
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (one_le_pow₀ A_succ2_E1)))
  have hn := fun h₁ n => real_polynomial_inequality_bound_structure_compatibility_and_submodule_decomposition (h₁ := h₁) (n := n) A_succ2_E1 q0 (ht_nonneg_height_degree_bounds_3 y) (by linarith : 1 ≤ A)
    (pow_nonneg (zero_le_two.trans coeff_map_ideal_image) c1)
  generalize ((q : ℝ) + 1) ^ 2 * (A ^ c2) ^ 4 * A = A' at hc coeff_map_ideal_image hn
  have vanishing_propagation : 0 ≤ A' ^ c1 := by positivity
  have ax_schining_main : 0 ≤ (A ^ c2) ^ 3 * A' ^ c1 := by positivity
  have matrix_determinant_diophantine_approximation : 0 ≤ (A + A' ^ c1) ^ c2 := by positivity
  have y0_in_domain_X := div_nonneg (ht_nonneg_height_degree_bounds_3 y) (zero_le_two.trans A2)
  refine wt_monotone (sufficient_condition_with_valuation wt M0 (t := ht y / A + (1 + (A ^ c2) ^ 3 * A' ^ c1)) (wt_vanishes_off_diagonal (by linarith) ?_)) (fun _ => id)
    (by linarith)
  rintro O₁ ⟨⟨σ₁, i₁, e₁⟩, v₁⟩
  have le : IntermediateField.adjoin ℚ ({height_bounds_and_theta_series_approximation.epsilon_M M} ∪ Set.range (scaling_factor_existence (theta_series_lie_algebra.co M T'))) ≤ k :=
    IntermediateField.adjoin_le_iff.2 (Set.union_subset (Set.singleton_subset_iff.2 hT.2.1)
      (Set.range_subset_iff.2 fun i => hT'.2.2 i ▸ (y' i).2))
  have := nat_find_le_bound le
  have := product_sum_eval (IntermediateField.adjoin ℚ ({height_bounds_and_theta_series_approximation.epsilon_M M} ∪ Set.range (scaling_factor_existence (theta_series_lie_algebra.co M T'))))
  obtain ⟨a, component_x, T₀, theta_series_sub, k₀, _, y₀, h_subfield_le, dg, h₀, hh, hu₁, tr⟩ := d2 A T'
    (IntermediateField.adjoin ℚ ({height_bounds_and_theta_series_approximation.epsilon_M M} ∪ Set.range (scaling_factor_existence (theta_series_lie_algebra.co M T'))))
    (fun i => ⟨scaling_factor_existence (theta_series_lie_algebra.co M T') i, IntermediateField.subset_adjoin _ _ (.inr ⟨i, rfl⟩)⟩) A2
    ⟨hT'.1, IntermediateField.subset_adjoin _ _ (.inl rfl), fun _ => rfl⟩ height_data_distance
  obtain ⟨S, hS, nonconstant_ideal⟩ := finsupp_of_tuple h_subfield_le y₀ dg
  have hh' := hh.trans (mul_le_mul_of_nonneg_left (add_le_add_left
    (height_bound_under_sigma h0 σ₁ hT.2.2 (fun i => congrFun e₁ i) (hq g le_rfl)) 1) (zero_le_one.trans A_succ2_E1))
  have height_bind_le : ∀ {O σ}, valuation_ring_contraction O σ → O.valuation (M : ℂ) = 1 → (scaling_factor_existence (theta_series_lie_algebra.co M T') = fun i => σ (scaling_factor_existence (theta_series_lie_algebra.co M T) i)) →
      σ.symm (height_bounds_and_theta_series_approximation.epsilon_M M) = height_bounds_and_theta_series_approximation.epsilon_M M ∧ ∀ i, σ.symm (scaling_factor_existence (theta_series_lie_algebra.co M T') i) = scaling_factor_existence (theta_series_lie_algebra.co M T) i := fun i v e =>
    ⟨sigma_fixes_root_of_unity (continuous_equiv_symm_preserves i) M0 z_sub_x_ne_zero v, fun j => by rw [e, RingEquiv.symm_apply_apply]⟩
  refine wt_monotone (sufficient_condition_multiplicative wt S (fun s O => O.valuation (M : ℂ) = 1 ∧ ∃ σ, valuation_ring_contraction O σ ∧
      (scaling_factor_existence (theta_series_lie_algebra.co M T') = fun i => σ (scaling_factor_existence (theta_series_lie_algebra.co M T) i)) ∧ ∀ i, σ₁ (σ.symm (y₀ i)) = s i) (fun s _ => wt_vanishes_off_diagonal ?_ ?_) ?_)
    (fun _ => id) (hn (q * ht y₀) _ (Nat.cast_nonneg _) hS (mul_le_mul_of_nonneg_left hh' q0))
  · have := ht_nonneg_height_degree_bounds_3 y₀
    positivity
  · rintro O₂ ⟨v₂, σ₂, i₂, e₂, s₂⟩
    obtain ⟨z₂, r₂⟩ := height_bind_le i₂ v₂ e₂
    obtain ⟨union_finset, -, -, matrix_conjugate⟩ := gc a r M M0 (ih a component_x).2 σ₂.symm (sigma_fixes_gauss_sum M0 z₂) T₀ h₀.1
    have e_map_i_idempotent : ∀ i, scaling_factor_existence (theta_series_lie_algebra.co M union_finset) i = σ₂.symm (y₀ i) := fun i => by rw [conj_implies_same_norm matrix_conjugate.2.2, conjugate_commutes_with_sigma, h₀.2.2]
    obtain ⟨K, vanishing_set_function_family, def_index_map, iterated_shift_composition, lift_affine_point⟩ := factorial_le_f k _ (Sum.elim (fun i => (y₀ i : ℂ)) fun i => σ₂.symm (y₀ i))
      ((S ×ˢ S).image fun p => Sum.elim p.1 fun i => σ₂.symm (p.2 i)) fun σ hσ => Finset.mem_image.2
        ⟨(_, _), Finset.mem_product.2 ⟨nonconstant_ideal σ fun a ha => hσ a (le ha), nonconstant_ideal ((σ₂.symm.trans σ).trans σ₂) fun b hb => by
          have : σ₂.symm b ∈ k := adjoin_map_mem_subalgebra σ₂.symm (by
            rintro _ (rfl | ⟨i, rfl⟩)
            exacts [z₂.symm ▸ hT.2.1, (r₂ i).symm ▸ hT.2.2 i ▸ (y i).2]) b hb
          simp [hσ _ this]⟩, by funext i; cases i <;> simp⟩
    have := product_sum_eval K
    obtain ⟨B, -, hB⟩ := hc0 a component_x A' coeff_map_ideal_image
    have up : A' ^ c0 a ≤ A' ^ c1 := pow_le_pow_right₀ (by linarith) (hc1 a component_x)
    rcases (hB (𝔲 ⊔ theta_series_sub) union_finset T₀ K (fun i => ⟨_, lift_affine_point (.inr i)⟩) (fun i => ⟨_, lift_affine_point (.inl i)⟩) (property_closed_under_sup hu hu₁)
      ⟨matrix_conjugate.2.1, def_index_map hT.2.1, fun i => (e_map_i_idempotent i).symm⟩ ⟨h₀.1, def_index_map hT.2.1, h₀.2.2⟩).1 with w | n
    · refine wt_monotone (((wt k).2.2.2 K _ _ (S.card * S.card) def_index_map).2 (iterated_shift_composition.trans (by
        rw [mul_comm, ← Finset.card_product]; exact Nat.mul_le_mul_right _ Finset.card_image_le)) w) ?_ ?_
      · rintro O ⟨-, σ, i, -, s⟩
        refine ⟨⟨σ, i, funext fun j => ?_⟩, trivial⟩
        rw [e_map_i_idempotent, σ₁.injective ((s₂ j).trans (s j).symm), RingEquiv.apply_symm_apply, h₀.2.2]
      · rw [Nat.cast_mul]
        refine mul_le_mul_of_nonneg_left (add_le_add (div_le_div_of_nonneg_right ?_ (by linarith)) up) (by positivity)
        exact height_bound_under_sigma h0 σ₂.symm h₀.2.2 (fun i => congrArg σ₂.symm (h₀.2.2 i)) (hq a component_x.le)
    · refine absurd (count_monotonicity (tr σ₂.symm T union_finset 𝔲 _ hu z₂ ⟨hT'.1, hT.1, same_norm_implies_conj ?_⟩ matrix_conjugate (count_monotonicity n up)) ?_) nb
      · rw [conjugate_commutes_with_sigma]; exact funext fun i => (r₂ i).symm
      · have := Nat.cast_nonneg (α := ℝ) M
        linarith
  · rintro O - ⟨⟨σ, i, e⟩, v⟩
    refine ⟨_, nonconstant_ideal (σ.symm.trans σ₁) fun b hb => ?_, v, σ, i, e, fun _ => rfl⟩
    have := ring_equiv_agree_on_adjoin σ.symm σ₁.symm (by
      rintro _ (rfl | ⟨j, rfl⟩)
      exacts [(height_bind_le i v e).1.trans (height_bind_le i₁ v₁ e₁).1.symm, ((height_bind_le i v e).2 j).trans ((height_bind_le i₁ v₁ e₁).2 j).symm]) b hb
    simp [this]
theorem bounded_index_existence (E : Ext) (h0 : quotient_ker_one_minus_sigma_mod_range) (wt : flat_instance_indexed_norm_entropy_fiber) (entropy_bound_function : height_bounds_and_theta_series_approximation.bilinear_evaluation_property) (card_bound_2 : pair_product_compatibility_axioms) (rc : height_bounds_and_theta_series_approximation.uniform_bound_27) (gamma_existence_2 : height_bounds_and_theta_series_approximation.height_or_bound_dichotomy) (d1 : height_bounds_and_theta_series_approximation.submodule_floor_bound)
    (d2 : height_bounds_and_theta_series_approximation.inductive_height_descent_bound) {M R : ℕ} (hR : approximation_growth_bounds.growth_param_conditions R) (hr : r ≤ R) (hM : M ≤ R) (g : ℕ) : g ≤ R →
    (∀ a ≤ g, height_bounds_and_theta_series_approximation.Lw a M ∧ height_bounds_and_theta_series_approximation.algebraic_closure_interpolation_property a r M R) → height_bounds_and_theta_series_approximation.valuation_subring_bounded_condition 31 (approximation_growth_bounds.iterated_power_tower_bounded_height_finiteness (198 * (g + 1)) (approximation_growth_bounds.E 71 R)) g r M fun _ _ _ => True := by
  induction g using Nat.strong_induction_on with
  | _ g ih =>
  intro hg lv
  have l := (lv g le_rfl).1
  have h_mu_property : ∀ a ≤ g, hypothesis_structure_nonzero_weights a M := fun a ha => ((lv a ha).1.2.1 a (.inl rfl)).imp fun _ x => x.imp fun _ y => y.1
  have M0 : 0 < M := (h_mu_property g le_rfl).elim fun _ x => x.elim fun _ y => y.compatible_structure_canonical_family.1
  have matrix_map_K_to_C : ∀ a ≤ g, Fintype.card (coefficient_sum_type a r M) ^ 2 ≤ approximation_growth_bounds.E 71 R := fun a ha => by
    have := ha.trans hg
    exact (approximation_growth_bounds.approximate_function (k := 70) hR (by repeat' first | (apply approximation_growth_bounds.Le.mu_applied_to_base; with_reducible assumption) | (apply approximation_growth_bounds.Le.le_transitive_in_level; with_reducible assumption; decide) | (apply approximation_growth_bounds.Le.self_2; decide) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.Le.le_fin_card | apply approximation_growth_bounds.Le.le_sum_card_x | apply approximation_growth_bounds.Le.le_prod_card | apply approximation_growth_bounds.Le.le_option_card | apply approximation_growth_bounds.Le.le_subtype_card | apply approximation_growth_bounds.Le.le_fun_card)))
  have u0 := approximation_growth_bounds.iterate_extensive (198 * g) (approximation_growth_bounds.E 71 R)
  have u1 := u0.trans (approximation_growth_bounds.iterate_extensive 99 _)
  have bool_flag_fin4 := step_increment_structure_compatibility_and_submodule_decomposition E h0 wt entropy_bound_function card_bound_2 l (hR.E 70) (approximation_growth_bounds.le_R_implies_le_E _ hg) (approximation_growth_bounds.le_R_implies_le_E _ hr) (approximation_growth_bounds.le_R_implies_le_E _ hM)
    (rc g M l r R hR hg hr hM (lv g le_rfl).2)
  rw [approximation_growth_bounds.E_add_cancel] at bool_flag_fin4
  obtain ⟨c2, k_leq_R_bound, d2⟩ := d2 g M h_mu_property r R hR hg hr hM
  obtain ⟨cp, bp, dp⟩ := main_estimate_structure_compatibility_and_submodule_decomposition h0 wt E.b.2.2.2.2.2 M0 (Dvd.dvd.trans (by norm_num) l.1) ((hR.E 71).iterated_power_tower_bounded_height_finiteness _)
    ((approximation_growth_bounds.le_R_implies_le_E _ hM).trans u0) ((approximation_growth_bounds.up k_leq_R_bound).trans u0) (fun a ha => (matrix_map_K_to_C a ha).trans u0)
    (fun a ha => ⟨monotone_in_indices (ih a ha (ha.le.trans hg) fun x y => lv x (y.trans ha.le)) le_rfl
      (approximation_growth_bounds.iterated_op_monotone (by omega) _), (h_mu_property a ha.le).elim fun _ x => x.elim fun _ y => y.p_adic_main_theorem⟩) d2
  obtain ⟨tuple_x, sign_form, bool_flag_fin4⟩ := bool_flag_fin4
  obtain ⟨cd, extract_witness_from_existential_bounded_field_degree_framework, gamma_existence_2⟩ := gamma_existence_2 g M l r R hR hg hr hM (lv g le_rfl).2
  obtain ⟨c1, bound_iterated, d1⟩ := d1 g r R hR hg hr
  obtain ⟨q, trace_of_triple_product, hq⟩ : ∃ q ≤ approximation_growth_bounds.E 71 R, Fintype.card (coefficient_sum_type g r M) ^ 2 ≤ q := ⟨_, le_rfl, matrix_map_K_to_C g le_rfl⟩
  replace sign_form := sign_form.trans u1
  replace extract_witness_from_existential_bounded_field_degree_framework := (approximation_growth_bounds.up extract_witness_from_existential_bounded_field_degree_framework).trans u1
  replace bound_iterated := (approximation_growth_bounds.up bound_iterated).trans u1
  replace trace_of_triple_product := trace_of_triple_product.trans u1
  have p1 := ((polynomial_growth_bounds_5.const q).add polynomial_growth_bounds_5.one_2).mul polynomial_growth_bounds_5.identity_is_polynomial_growth
  obtain ⟨c, quarter_min, hc⟩ := ((((p1.pow tuple_x).add (p1.pow cd)).add (((p1.pow cd).add polynomial_growth_bounds_5.identity_is_polynomial_growth).pow cp)).add
    (p1.add (((p1.pow cd).add polynomial_growth_bounds_5.iterate_R_ge_two).pow c1))).bound_witness (approximation_growth_bounds.le_ninety_nine_bound_approximation_growth_bounds (((hR.E 71).iterated_power_tower_bounded_height_finiteness (198 * g)).iterated_power_tower_bounded_height_finiteness 99) (by repeat' first | (apply approximation_growth_bounds.Le.mu_applied_to_base; with_reducible assumption) | (apply approximation_growth_bounds.Le.le_transitive_in_level; with_reducible assumption; decide) | (apply approximation_growth_bounds.Le.self_2; decide) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.Le.le_fin_card | apply approximation_growth_bounds.Le.le_sum_card_x | apply approximation_growth_bounds.Le.le_prod_card | apply approximation_growth_bounds.Le.le_option_card | apply approximation_growth_bounds.Le.le_subtype_card | apply approximation_growth_bounds.Le.le_fun_card)))
  rw [approximation_growth_bounds.polynomial_ring_hom_composition, approximation_growth_bounds.polynomial_ring_hom_composition, show 99 + 99 + 198 * g = 198 * (g + 1) by ring] at quarter_min
  clear sign_form extract_witness_from_existential_bounded_field_degree_framework bound_iterated trace_of_triple_product bp k_leq_R_bound u1 u0 matrix_map_K_to_C
  refine ⟨c, quarter_min, fun A A2 => ?_⟩
  replace quarter_min := fun x y B => approximation_growth_bounds.le_power_sum_bound (j := 27 + 2) (x := x) (A := A) (y := y) (B := B) ((hR.E 71).iterated_power_tower_bounded_height_finiteness _) (approximation_growth_bounds.iterate_extensive _ _) quarter_min
  have hc := (hc A A2).2
  beta_reduce at hc
  have q0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have coeff_map_ideal_image : 2 ≤ ((q : ℝ) + 1) * A := A2.trans (le_mul_of_one_le_left (zero_le_two.trans A2) (le_add_of_nonneg_left q0))
  have ax_schining_main : 0 ≤ (((q : ℝ) + 1) * A) ^ tuple_x := by positivity
  have matrix_determinant_diophantine_approximation : 0 ≤ (((q : ℝ) + 1) * A) ^ cd := by positivity
  have descent_approximation_framework : 0 ≤ ((((q : ℝ) + 1) * A) ^ cd + A) ^ cp := by positivity
  have smoothness_elimination_density : 0 ≤ ((((q : ℝ) + 1) * A) ^ cd + 2) ^ c1 := by positivity
  replace quarter_min := fun B => quarter_min (((q : ℝ) + 1) * A) _ B (by linarith) (by linarith) ((Nat.floor_le smoothness_elimination_density).trans (by linarith))
  obtain ⟨B, le_power_sum_bound, bool_flag_fin4⟩ := bool_flag_fin4 _ coeff_map_ideal_image
  refine ⟨B + ⌊((((q : ℝ) + 1) * A) ^ cd + 2) ^ c1⌋₊, quarter_min B le_power_sum_bound, fun 𝔲 T T' k _ y y' hu hT hT' => ?_⟩
  clear quarter_min le_power_sum_bound
  have y0_in_domain_X := ht_nonneg_height_degree_bounds_3 y
  rcases gamma_existence_2 _ coeff_map_ideal_image T' k y' hT' with w | height_data_distance
  · have key : ∀ Q : ValuationSubring ℂ → Prop, p_adic_condition k (fun O => inner_derivation_mod (scaling_factor_existence (theta_series_lie_algebra.co M T)) (scaling_factor_existence (theta_series_lie_algebra.co M T')) O ∧
        divisibility_and_valuation_minimization M T' O ∧ Q O) (ht y / ((q + 1) * A) + ((q + 1) * A) ^ tuple_x) →
        p_adic_condition k (fun O => inner_derivation_mod (scaling_factor_existence (theta_series_lie_algebra.co M T)) (scaling_factor_existence (theta_series_lie_algebra.co M T')) O ∧ True ∧ Q O) (ht y / A + A ^ c) := fun Q h =>
      wt_vanishes_off_diagonal (by positivity) fun _ ⟨⟨σ, _, e⟩, _⟩ => wt_monotone (valuation_subring_additive wt h w fun O _ x =>
        (em (divisibility_and_valuation_minimization M T' O)).imp_left fun z => ⟨x.1, z, x.2.2⟩) (fun _ => id) (by
          have a := div_le_div_of_nonneg_right (height_bound_under_sigma h0 σ hT.2.2 (fun i => (hT'.2.2 i).trans (congrFun e i)) hq)
            (zero_le_two.trans coeff_map_ideal_image)
          have b : ht y / ((q + 1) * A) + q * ht y / ((q + 1) * A) = ht y / A := by field_simp; ring
          linarith)
    obtain ⟨r1, r2⟩ := bool_flag_fin4 𝔲 T T' k y y' hu hT hT'
    exact ⟨r1.imp (fun h => wt_monotone (key (fun _ => True) (wt_monotone h (fun _ x => ⟨x.1, x.2.1⟩) le_rfl))
      (fun _ x => ⟨x.1, trivial, trivial⟩) le_rfl) fun h => count_monotonicity h (by linarith),
      r2.imp (key _) fun h => nat_relation_monotone_in_bound h (Nat.le_add_right _ _)⟩
  · refine ⟨(dp _ (by linarith) 𝔲 T T' k y y' hu hT hT' (relation_monotone_in_real_arg height_data_distance (le_add_of_nonneg_right (by linarith : 0 ≤ A)))).imp
      (fun h => wt_monotone h (fun _ x => x.1) ?_) fun h => count_monotonicity h (by linarith),
      .inr (nat_relation_monotone_in_bound (d1 _ 𝔲 hu T' hT'.1 height_data_distance) (Nat.le_add_left _ _))⟩
    have := div_le_div_of_nonneg_left y0_in_domain_X (by linarith : 0 < A) (le_add_of_nonneg_left matrix_determinant_diophantine_approximation)
    linarith
end theta_series_lie_algebra.derivation_eval_structure
end
