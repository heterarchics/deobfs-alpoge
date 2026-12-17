import Proofs.derivation_valuation_bounds
import Proofs.valuation_sign_approximation

noncomputable section
namespace bounded_height_framework.valuation_geometric_conditions.derivation_valuation_bounds
open Classical bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework bounded_height_framework.valuation_dichotomy_main Equiv

section
variable {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [CharZero F] [Algebra K F]
  {D : Derivation K F F} {u : Fin 4 → F} {S : complex_structure_derivation_valuation_complex 2 K F D} {L Θ : Γ} {d : S.Dir} {q : F → F} {T : Set F}
  {v : Valuation F Γ}
local notation "ι" => algebraMap K F

theorem two_element_finset (hY : edge_valuation_divisibility_condition) (s : valuation_dichotomy_main.sub_equiv_inductive D u) (hC : transcendental_degree_one_with_rational_algebraic K F) (hA : valuation_divisibility_property_valuation_dichotomy_main K u fun _ e => e = 0 ∨ 7 ≤ e)
    (hn : def_property_L_Theta u S L Θ) (E : valuation_admissibility_condition S q T d v) (hx : def_set_F_extended D (S.δ d) u ⊆ T) (lie_algebra_padic_definitions : ∀ i j, u i / u j ∈ T) :
    (∀ m c, (S.w d (permuted_b u m 0) = S.w d (permuted_b u m 1) → v ((one_le_I1 D (permuted_b u m) + ι c) ^ 7) ≤ 1) ∧
      (element_in_image_of_embedding (S.w d) (permuted_b u m) → v (ratio_to_the_seventh D (permuted_b u m) (ι c)) ≤ 1) ∧ (S.w d (permuted_b u m 0) < S.w d (permuted_b u m 1) →
        v (monomial_product_eval_multilinear_expansion_and_weighted_bounds D (permuted_b u m) (ι c)) ≤ 1 ∧ (v (monomial_product_eval_multilinear_expansion_and_weighted_bounds D (permuted_b u m) (ι c)) = 1 → ∀ i, to_fin_conversion v u i = 0 ∨ to_fin_conversion v u i = 8) ∧
        (valuation_int_part (S.w d (permuted_b u m 0 / permuted_b u m 1)) = 8 → lam D (permuted_b u m) ∈ T →
          v (test_polynomial D (permuted_b u m) 1 - scaled_lambda D (permuted_b u m) (ι c) - lam_sq_over_56 D (permuted_b u m)) < v (lam_sq_over_56 D (permuted_b u m))))) ∧
    ((¬ ∃ m, S.w d (permuted_b u m 0) < S.w d (permuted_b u m 1)) → v (main_test_function D u) ≤ 1 ∧ ∀ i, to_fin_conversion v u i = 0) := by
  obtain ⟨boolean_component_weight, ⟨t, ht⟩, h3, h4, bounded_vanishing_extends⟩ := E
  have hE : ∀ g ∈ v.valuationSubring, D g ∈ v.valuationSubring := fun g hg => by simpa using scaled_deriv_in_valuation_subring boolean_component_weight h3 1 g hg
  have eval_mv_poly_map := hY K F D u s S L Θ hn hA d q ⟨v, boolean_component_weight, ⟨t, ht⟩, h3, h4, fun g hg => bounded_vanishing_extends g (hx hg)⟩
  have O := hn.2.2.2.2.2.2 d
  have z := weight_bound_implies_property s O.2.1
  have un : ∀ i j, valuation_int_part (S.w d (u i / u j)) = 0 → v (u i / u j) = 1 := fun i j h =>
    log_zero_implies_valuation_one boolean_component_weight (div_ne_zero (s.ne i) (s.ne j)) ((bounded_vanishing_extends _ (lie_algebra_padic_definitions i j)).1.symm.trans h)
  have representation_data_extension : ∀ i j, S.w d (u i) = S.w d (u j) → v (u i / u j) = 1 := fun i j h =>
    un i j (by rw [equal_weight_implies_quotient_weight_one (s.ne j) h, one_valuation_int_part_algebraic_laws])
  have normalized_valuation_ratio_core_diophantine_approximation : ∀ p, (∀ i, v (u i / u p) ≤ 1) → ∀ i, to_fin_conversion v u i = valuation_int_part (v (u i / u p)) := fun p h i => by
    rw [valuation_dichotomy_main.to_fin_conversion, ← valuation_min_char_fin4.2 fun j => (div_le_one₀ (zero_lt_iff.2 (v.ne_zero_iff.2 (s.ne p)))).1 (map_div₀ v _ _ ▸ h j),
      valuation_div_ordered_group_valuation (s.ne i) (s.ne p)]
  have involution_perm : ∀ p, S.w d (u p) = norm_sup (S.w d) u → ∀ i, to_fin_conversion v u i = valuation_int_part (v (u i / u p)) := fun p h =>
    normalized_valuation_ratio_core_diophantine_approximation p fun i => (bounded_vanishing_extends _ (lie_algebra_padic_definitions i p)).2 (valuation_conditions_imply_le_one (h ▸ z.le i))
  refine ⟨fun m c => ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩, fun h => ?_⟩
  · exact (pow_mem (add_mem (deriv_unit_valuation_subring hE (representation_data_extension _ _ h)) (algebra_map_in_valuation_subring boolean_component_weight c)) 7 : _ ∈ v.valuationSubring)
  · obtain ⟨-, e2, ratio_bilinear_derivation_difference⟩ := (z.permuted_b m).small (h.1.trans_le ((z.permuted_b m).le 3))
    exact valuation_bound_ratio_to_seventh_power boolean_component_weight ht hE (derivation_condition_preserved_under s m).1 (algebra_map_in_valuation_subring boolean_component_weight c) (representation_data_extension _ _ (e2.trans ratio_bilinear_derivation_difference.symm)) fun i => by
      have := hA v boolean_component_weight ⟨t, ht⟩ (scaled_chain_ratio_function m i)
      rwa [involution_perm _ ratio_bilinear_derivation_difference] at this
  · obtain ⟨-, e2, ratio_bilinear_derivation_difference⟩ := (z.permuted_b m).strict_order_case_weight_pattern h
    obtain ⟨m1, -, max_val_second_pair, -⟩ := transform_membership_and_weight_properties s O h
    have n := (derivation_condition_preserved_under s m).1
    have h1 : v (permuted_b u m 1 / permuted_b u m 3) = 1 := un _ _ (eval_mv_poly_map _ m1).1
    have h2 : v (permuted_b u m 2 / permuted_b u m 3) = 1 := representation_data_extension _ _ (e2.trans ratio_bilinear_derivation_difference.symm)
    have o : ∀ j, to_fin_conversion v u (scaled_chain_ratio_function m j) = valuation_int_part (v (permuted_b u m j / permuted_b u m 3)) := fun j => involution_perm _ ratio_bilinear_derivation_difference _
    have approx_zero_diophantine_approximation_main_3 : to_fin_conversion v u (scaled_chain_ratio_function m 0) = valuation_int_part (v (permuted_b u m 0 / permuted_b u m 1)) := by
      rw [o, ← div_mul_div_cancel₀ (n 1), map_mul, h1, mul_one]
    obtain ⟨a1, a2, a3⟩ := valuation_gap_conditional_implications boolean_component_weight ht hE n (algebra_map_in_valuation_subring boolean_component_weight c) h1 h2 (approx_zero_diophantine_approximation_main_3 ▸ hA v boolean_component_weight ⟨t, ht⟩ (scaled_chain_ratio_function m 0))
    refine ⟨a1, fun y i => ?_, fun y hl => a3 ((bounded_vanishing_extends _ (lie_algebra_padic_definitions _ _)).1.symm.trans y) ?_ ?_⟩
    · obtain ⟨j, rfl⟩ := index_perm_surjective m i
      fin_cases j
      · exact approx_zero_diophantine_approximation_main_3.symm ▸ a2 y
      · exact .inl ((o 1).trans (by rw [h1, one_valuation_int_part_algebraic_laws]))
      · exact .inl ((o 2).trans (by rw [h2, one_valuation_int_part_algebraic_laws]))
      · exact .inl ((o 3).trans (by rw [div_self (n 3), map_one, one_valuation_int_part_algebraic_laws]))
    · exact log_zero_implies_valuation_one boolean_component_weight (fun e => hn.1 (by rw [← max_val_second_pair, e, map_zero])) (by rw [← (bounded_vanishing_extends _ hl).1, max_val_second_pair, hn.2.1])
    · exact valuation_derivation_core.valuation_sign_and_approximation.modular_count_bound hC boolean_component_weight (fun e => by simp [e, zero_valuation_int_part_algebraic_laws] at ht)
        (derivative_element (E := D) (m := 1) boolean_component_weight ht hE (fun e => by simp [e, zero_valuation_int_part_algebraic_laws] at ht) ht).1 h1.le
  · obtain ⟨a, e0, e2⟩ := no_strict_order_implies_identity_and_equal_weights h
    have h1 : v (u 1 / u 3) = 1 := un _ _ (eval_mv_poly_map u (by simp [a])).1
    have h0 := representation_data_extension _ _ e0
    have h2 := representation_data_extension _ _ e2
    have al : ∀ i, v (u i / u 3) = 1 := fun i => by
      fin_cases i
      exacts [(by rw [← div_mul_div_cancel₀ (s.ne 1), map_mul, h0, h1, mul_one] : v (u 0 / u 3) = 1), h1, h2,
        representation_data_extension 3 3 rfl]
    refine ⟨(truncated_weighted_vector hE (deriv_unit_valuation_subring hE h1) (deriv_unit_valuation_subring hE h0) (zero_mem _) (by simpa using nat_inverse_in_valuation_subring boolean_component_weight 7) ?_).1,
      fun i => by rw [normalized_valuation_ratio_core_diophantine_approximation 3 fun j => (al j).le, al, one_valuation_int_part_algebraic_laws]⟩
    show v _ ≤ 1
    rw [wt, map_mul, map_div₀ v (_ ^ 2), map_pow, map_pow, h0, h1, h2]; simp
end

theorem _root_.bounded_height_framework.valuation_geometric_conditions.opaque_main_result : condition_valuation_geometric_conditions_3 := by
  intro hY K F _ _ _ _ _ D u s hC hA k
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  let κ := fun m => algebraMap K F (sign_of_bool k m)
  refine ⟨{2, main_test_function D u} ∪ Set.range (fun p : Fin 4 × Fin 4 => u p.1 / u p.2) ∪ ⋃ m, {g | g ∈ candidate_list D (permuted_b u m) (κ m)},
    ((Set.toFinite _).union (Set.finite_range _)).union (Set.finite_iUnion fun m => List.finite_toSet _), ?_⟩
  rintro B T C L Θ hB hT hN ⟨x0, d0, v0, schwarz_lemma_monotonicity, z0, drop_first_var_aeval⟩
  have p_adic_density_averaging : ∀ e, main_test_function D u ∈ bounded_degree_condition_witness_weighted_valuation C e := fun e => (hT _ _).2 (.inl (.inl (.inr rfl)))
  have lie_algebra_padic_definitions : ∀ e i j, u i / u j ∈ bounded_degree_condition_witness_weighted_valuation C e := fun e i j => (hT _ _).2 (.inl (.inr ⟨(i, j), rfl⟩))
  have tower_monotone_upper : ∀ e m (j : Fin 6), (candidate_list D (permuted_b u m) (κ m)).get j ∈ bounded_degree_condition_witness_weighted_valuation C e := fun e m j =>
    (hT _ _).2 (.inr (Set.mem_iUnion.2 ⟨m, List.get_mem _ _⟩))
  have h_prob_indep_2 : ∀ i, u i ∈ B := fun i => hB (.inl (.inl ⟨i, rfl⟩))
  have dir := C.star_nonempty_dirs s fun g hg => hB (.inl hg)
  obtain ⟨h_zero_smul, h_one_mem_l, h_theta_ne_zero, h_surj, h_fifth_component, -⟩ := (hN x0).1
  have adjoint_action_eigenvalue_bounds := fun x => (hN x).1.2.2.2.2.2.1
  have ideal_witness_finite_set_property := fun e : residue_ball_data C => (hN e.1).1.2.2.2.2.2.2 e.2
  have derivation_pair_in_closure := fun x => weight_bound_implies_property s (adjoint_action_eigenvalue_bounds x).2.1
  have total_scale := fun e => weight_bound_implies_property s (ideal_witness_finite_set_property e).2.1
  have n := fun m => (derivation_condition_preserved_under s m).1
  obtain ⟨τ, c0, c1⟩ : ∃ τ, (∀ x, (C.S x).base_valuation 2 = τ) ∧ ∀ e, W C e 2 = τ := by
    have a := valuation_of_algebra_map_eq C 2 (fun e => by rw [map_ofNat]; exact (hT _ _).2 (.inl (.inl (.inl rfl)))) x0
    have b := fun e : residue_ball_data C => weight_eq_on_algebra_map (C.S e.1) e.2 2
    simp only [map_ofNat] at a b
    exact ⟨_, a, fun e => (b e).trans (a _)⟩
  have sc_inv_lam_pow_le_one : τ < 1 := c0 x0 ▸ (S_valuations_of_two_are_unit (C.S x0)).1
  have h_intro_19 : τ ≠ 0 := c0 x0 ▸ (Valuation.ne_zero_iff _).2 two_ne_zero
  have h_theta_prod_id : valuation_int_part τ = 0 := c0 x0 ▸ (C.S x0).valuation_int_zero 2
  have covering_property_fast_growing_bounds_algebraic : ∀ a b c : ℕ, τ ^ a * Θ ^ b * L ^ c ≠ 0 := fun a b c => by simp [h_intro_19, h_theta_ne_zero, h_zero_smul]
  have three_le_two_pow_I1 : ∀ a b : ℕ, valuation_int_part (τ ^ a * Θ ^ b) = 0 := fun a b => by
    rw [second_component_multiplicative (pow_ne_zero _ h_intro_19) (pow_ne_zero _ h_theta_ne_zero), residue_pow h_intro_19, residue_pow h_theta_ne_zero, h_theta_prod_id, h_surj]; simp
  have h_deficiency : ∀ a b c : ℕ, valuation_int_part (τ ^ a * Θ ^ b * L ^ c) = 0 := fun a b c => by
    rw [second_component_multiplicative (by simp [h_intro_19, h_theta_ne_zero]) (pow_ne_zero _ h_zero_smul), residue_pow h_zero_smul, three_le_two_pow_I1, h_one_mem_l]; simp
  have cross : ∀ e e', C.Edge e e' → ∀ i j, W C e' (u i) < W C e' (u j) ↔ W C e (u i) < W C e (u j) :=
    fun e e' he i j => by rw [← not_le, ← not_le, edge_valuation_ratio_equivalence C he (s.ne i) (lie_algebra_padic_definitions e j i)]
  have h_edge_dynamical_equiv : ∀ e e', C.Edge e e' → ∀ m, element_in_image_of_embedding (W C e') (permuted_b u m) ↔ element_in_image_of_embedding (W C e) (permuted_b u m) :=
    fun e e' he m => and_congr (cross e e' he _ _) (cross e e' he _ _)
  have en := fun (e : residue_ball_data C) v (E : valuation_admissibility_condition (C.S e.1) (C.q e.1 e.2) (bounded_degree_condition_witness_weighted_valuation C e) e.2 v) =>
    two_element_finset hY s hC hA (hN e.1).1 E (hT _ _).1 (lie_algebra_padic_definitions e)
  have topologically_generates : ∀ (e : residue_ball_data C) m g, g ∈ bounded_degree_condition_witness_weighted_valuation C e → (∀ R : Subalgebra K F, (one_le_I1 D (permuted_b u m) + κ m) ^ 7 ∈ R ∧
      ratio_to_the_seventh D (permuted_b u m) (κ m) ∈ R ∧ main_test_function D (permuted_b u m) ∈ R ∧ monomial_product_eval_multilinear_expansion_and_weighted_bounds D (permuted_b u m) (κ m) ∈ R → g ∈ R) →
      (∀ v, valuation_admissibility_condition (C.S e.1) (C.q e.1 e.2) (bounded_degree_condition_witness_weighted_valuation C e) e.2 v → v g ≤ 1) → (∃ e', C.Edge e e') ∨ 0 ≤ valuation_int_part (W C e g) := by
    intro e m g hg hf he
    rcases C.kinds e.1 e.2 with h | ⟨R, r1, r2⟩ | ⟨v, E⟩
    · exact .inl h
    · exact .inr (r2 g (hf R (higher_power_membership (fun g h => (r2 g h).1) (fun i => r1 _ (h_prob_indep_2 _)) (R.algebraMap_mem _)))).2.2.2
    · exact .inr (((valuation_le_one_iff_log_nonneg_valuation_geometric_conditions E.1).1 (he v E)).trans_eq (E.2.2.2.2 g hg).1.symm)
  have shift_by_neg_mean : ∀ x d m, element_in_image_of_embedding ((C.S x).w d) (permuted_b u m) → (∀ d', element_in_image_of_embedding ((C.S x).w d') (permuted_b u m)) ∨
      ∀ i, (C.S x).base_valuation (u i) = norm_sup (C.S x).base_valuation u := fun x d m h => by
    refine (Classical.em (element_in_image_of_embedding (C.S x).base_valuation (permuted_b u m))).imp (fun a d' => ⟨complex_structure_derivation_valuation_complex.valuation_order_respects_height _ d' a.1, complex_structure_derivation_valuation_complex.valuation_order_respects_height _ d' a.2⟩) fun a i => ?_
    obtain ⟨j, rfl⟩ := index_perm_surjective m i
    refine ((derivation_pair_in_closure x).permuted_b m).all a (((derivation_pair_in_closure x).permuted_b m).ex.elim (fun e => le_antisymm (((derivation_pair_in_closure x).permuted_b m).le 3) ?_) id) j
    exact e ▸ complex_structure_derivation_valuation_complex.valuation_min_monotone _ d h.2.le
  have g1 : one_le_I1 D (permuted_b u 2) + κ 2 - (one_le_I1 D (permuted_b u 1) + κ 1) = weight_function_sum_of_ratios D u := by
    show derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) + κ 1 - (derivative_ratio_valuation_dichotomy_main D (u 1 / u 0) + κ 1) = _
    rw [weight_function_sum_of_ratios, quotient_rule_derivation_valuation_bounds_3 (s.ne 1) (s.ne 0), quotient_rule_derivation_valuation_bounds_3 (s.ne 0) (s.ne 1)]; ring
  have h_kronecker_bound_7 : ∀ x, (∀ i, (C.S x).base_valuation (u i) = norm_sup (C.S x).base_valuation u) →
      (C.S x).base_valuation (1 * weight_function_sum_of_ratios D u ^ 7) ≤ τ ^ 7 * Θ ^ 4 * L ^ 7 ∧ (C.S x).base_valuation (1 * (-weight_function_sum_of_ratios D u) ^ 7) ≤ τ ^ 7 * Θ ^ 4 * L ^ 7 :=
    fun x h => by
      rw [one_mul, one_mul, map_pow, map_pow, Valuation.map_neg, and_self, ← c0 x]
      refine (hN x).2 ?_
      rw [min_pair_ratio, h, h, h, h, max_self, min_self, div_self (h 0 ▸ (Valuation.ne_zero_iff _).2 (s.ne 0))]
  have e_two_arg_function : W C ⟨x0, d0⟩ (u 0) < norm_sup (W C ⟨x0, d0⟩) u := ((total_scale ⟨x0, d0⟩).le 0).lt_of_ne fun e => z0.ne (valuation_min_char_fin4.2 fun j =>
    (div_le_one₀ (zero_lt_iff.2 (v0.ne_zero_iff.2 (s.ne 0)))).1 (map_div₀ v0 _ _ ▸
      (schwarz_lemma_monotonicity.2.2.2.2 _ (lie_algebra_padic_definitions ⟨x0, d0⟩ j 0)).2 (valuation_conditions_imply_le_one (((total_scale ⟨x0, d0⟩).le j).trans e.ge))))
  obtain ⟨A1, A2, coeff_map_ideal_image⟩ := (total_scale ⟨x0, d0⟩).small e_two_arg_function
  have homogeneous_ideal_membership : ¬ element_in_image_of_embedding (W C ⟨x0, d0⟩) (permuted_b u 2) := fun h => h.1.not_ge (A1.le.trans A2.ge)
  have I : ∀ e, W C e (if element_in_image_of_embedding (W C e) (permuted_b u 2) then (one_le_I1 D (permuted_b u 1) + κ 1) ^ 7 else (one_le_I1 D (permuted_b u 2) + κ 2) ^ 7) ≤
      τ ^ 7 * Θ ^ 4 * L ^ 7 := by
    refine (weight_dichotomy C _ (covering_property_fast_growing_bounds_algebraic _ _ _) (h_deficiency _ _ _) (fun e => .inr ?_) (fun e e' he => if_congr (h_edge_dynamical_equiv e e' he 2) rfl rfl)
      (fun x d d' h => ?_) fun e => ?_).resolve_right fun h => ?_
    · split_ifs
      exacts [tower_monotone_upper e 1 2, tower_monotone_upper e 2 2]
    · by_cases a : element_in_image_of_embedding (W C ⟨x, d⟩) (permuted_b u 2) <;> by_cases b : element_in_image_of_embedding (W C ⟨x, d'⟩) (permuted_b u 2) <;>
        simp only [a, b, if_true, if_false] at h ⊢
      · rw [sub_self, map_zero]; exact zero_le'.trans_lt h
      · have := (h_kronecker_bound_7 x ((shift_by_neg_mean x d 2 a).resolve_left fun y => b (y d'))).1
        rw [← g1] at this
        have := valuation_binomial_inequality (C.S x).base_valuation (this.trans_lt (by rwa [one_mul]))
        rwa [one_mul, one_mul] at this
      · have := (h_kronecker_bound_7 x ((shift_by_neg_mean x d' 2 b).resolve_left fun y => a (y d))).2
        rw [← g1, neg_sub] at this
        have := valuation_binomial_inequality (C.S x).base_valuation (this.trans_lt (by rwa [one_mul]))
        rwa [one_mul, one_mul] at this
      · rw [sub_self, map_zero]; exact zero_le'.trans_lt h
    · split_ifs with a
      · have := ((total_scale e).permuted_b 2).small (a.1.trans_le ((total_scale e).le 1))
        exact topologically_generates e 1 _ (tower_monotone_upper e 1 2) (fun _ h => h.1) fun v E => ((en e v E).1 1 _).1 (this.2.2.trans this.2.1.symm)
      · refine topologically_generates e 2 _ (tower_monotone_upper e 2 2) (fun _ h => h.1) fun v E => ((en e v E).1 2 _).1 ?_
        have := (total_scale e).ex.elim (fun y => ((total_scale e).permuted_b 2).all a y 1) id
        exact ((total_scale e).t2.2 this).trans this.symm
    · obtain ⟨h1, h2⟩ := h ⟨x0, d0⟩
      simp only [if_neg homogeneous_ideal_membership] at h1 h2
      have residual_vector : (one_le_I1 D (permuted_b u 2) + κ 2) ^ 7 ≠ 0 := fun e => by rw [e, map_zero] at h1; exact not_lt_zero' h1
      have parameter_y_at_least_one := log_zero_implies_valuation_one schwarz_lemma_monotonicity.1 residual_vector ((schwarz_lemma_monotonicity.2.2.2.2 _ (tower_monotone_upper ⟨x0, d0⟩ 2 2)).1.symm.trans h2)
      have y2 := log_zero_implies_valuation_one schwarz_lemma_monotonicity.1 (div_ne_zero (s.ne 2) (s.ne 3)) ((schwarz_lemma_monotonicity.2.2.2.2 _ (lie_algebra_padic_definitions ⟨x0, d0⟩ 2 3)).1.symm.trans
        (by rw [equal_weight_implies_quotient_weight_one (s.ne 3) (A2.trans coeff_map_ideal_image.symm), one_valuation_int_part_algebraic_laws]))
      rw [map_div₀, div_eq_one_iff_eq (v0.ne_zero_iff.2 (s.ne 3))] at y2
      have h_zero_set_cover := drop_first_var_aeval y2
      rw [sub_eq_add_neg, ← map_neg] at h_zero_set_cover
      rw [map_pow] at parameter_y_at_least_one
      exact (pow_lt_one₀ zero_le' h_zero_set_cover (by norm_num)).ne parameter_y_at_least_one
  have U : ∀ x, (∀ i, (C.S x).base_valuation (u i) = norm_sup (C.S x).base_valuation u) → ∀ m,
      (C.S x).base_valuation (one_le_I1 D (permuted_b u m) + κ m) ^ 7 ≤ τ ^ 7 * Θ ^ 4 * L ^ 7 := fun x h => by
    obtain ⟨d⟩ := dir x
    have a := weight_le_of_val_zero_le (C.S x) d (h_deficiency _ _ _) (I ⟨x, d⟩)
    have b : (C.S x).base_valuation (1 * (one_le_I1 D (permuted_b u 1) + κ 1) ^ 7) ≤ τ ^ 7 * Θ ^ 4 * L ^ 7 ∧
        (C.S x).base_valuation (1 * (one_le_I1 D (permuted_b u 2) + κ 2) ^ 7) ≤ τ ^ 7 * Θ ^ 4 * L ^ 7 := by
      split_ifs at a <;> rw [← one_mul (_ ^ 7 : F)] at a
      · exact ⟨a, by rw [sub_eq_iff_eq_add.1 g1]; exact (weight_bound_sum_pow _ _ _ _ 7).trans (max_le (h_kronecker_bound_7 x h).1 a)⟩
      · refine ⟨?_, a⟩
        rw [show one_le_I1 D (permuted_b u 1) + κ 1 = -weight_function_sum_of_ratios D u + (one_le_I1 D (permuted_b u 2) + κ 2) by rw [← g1]; ring]
        exact (weight_bound_sum_pow _ _ _ _ 7).trans (max_le (h_kronecker_bound_7 x h).2 a)
    rw [one_mul, one_mul, map_pow, map_pow] at b
    have r : ∀ i j, derivative_ratio_valuation_dichotomy_main D (u i / u j) + algebraMap K F k = -(derivative_ratio_valuation_dichotomy_main D (u j / u i) + algebraMap K F (-k)) := fun i j => by
      rw [quotient_rule_derivation_valuation_bounds_3 (s.ne i) (s.ne j), quotient_rule_derivation_valuation_bounds_3 (s.ne j) (s.ne i), map_neg]; ring
    intro m
    fin_cases m
    exacts [(congrArg (· ^ 7) ((congrArg _ (r 0 1)).trans (Valuation.map_neg _ _))).trans_le b.1, b.1, b.2,
      (congrArg (· ^ 7) ((congrArg _ (r 3 2)).trans (Valuation.map_neg _ _))).trans_le b.2]
  have II : ∀ m e, element_in_image_of_embedding (W C e) (permuted_b u m) → W C e (ratio_to_the_seventh D (permuted_b u m) (κ m)) ≤ τ ^ 7 * Θ ^ 4 * L ^ 7 := fun m => by
    rcases weight_dichotomy C (fun e => if element_in_image_of_embedding (W C e) (permuted_b u m) then ratio_to_the_seventh D (permuted_b u m) (κ m) else 0) (covering_property_fast_growing_bounds_algebraic 7 4 7) (h_deficiency _ _ _)
      (fun e => by split_ifs; exacts [.inr (tower_monotone_upper e m 3), .inl rfl]) (fun e e' he => if_congr (h_edge_dynamical_equiv e e' he m) rfl rfl)
      (fun x d d' h => by
        have a : element_in_image_of_embedding ((C.S x).w d) (permuted_b u m) := by_contra fun a => by
          rw [if_neg a, map_zero] at h; exact not_lt_zero' h
        rw [if_pos a] at h ⊢
        rcases shift_by_neg_mean x d m a with y | y
        · rw [if_pos (y d'), sub_self, map_zero]; exact zero_le'.trans_lt h
        · have e : ∀ i, (C.S x).base_valuation (permuted_b u m i / permuted_b u m 3) = 1 := fun i => equal_weight_implies_quotient_weight_one (n m 3) ((y _).trans (y _).symm)
          rw [ratio_to_the_seventh, map_mul, map_div₀ _ (_ * _), map_mul, map_pow, e, e, e, mul_one, div_one, one_mul] at h
          exact absurd h (U x y m).not_gt)
      (fun e => by
        split_ifs with a
        · exact topologically_generates e m _ (tower_monotone_upper e m 3) (fun _ h => h.2.1) fun v E => ((en e v E).1 m _).2.1 a
        · exact .inr (by rw [map_zero, zero_valuation_int_part_algebraic_laws])) with h | h
    · exact fun e a => by simpa only [if_pos a] using h e
    have a : ∀ x d, (C.S x).w d (permuted_b u m 2) = norm_sup ((C.S x).w d) u ∧ (C.S x).w d (permuted_b u m 3) = norm_sup ((C.S x).w d) u :=
      fun x d => (((total_scale ⟨x, d⟩).permuted_b m).small (LT.lt.trans_le (by_contra fun a => by
        have := (h ⟨x, d⟩).1
        rw [if_neg fun y : element_in_image_of_embedding _ _ => a y.1, map_zero] at this
        exact not_lt_zero' this) (((total_scale ⟨x, d⟩).permuted_b m).le 3))).2
    obtain ⟨i, j, hm⟩ := s.coprime_quadruple_derivative_nonzero
    obtain ⟨i, rfl⟩ := index_perm_surjective m i
    obtain ⟨j, rfl⟩ := index_perm_surjective m j
    rcases map_scalar_mult (n m) ⟨i, j, hm⟩ with y | y | y <;> obtain ⟨x, d, y⟩ := C.full _ (h_prob_indep_2 _) _ (h_prob_indep_2 _) y
    exacts [absurd y (((total_scale ⟨x, d⟩).le _).trans (a x d).1.ge).not_gt,
      absurd y (((total_scale ⟨x, d⟩).le _).trans (a x d).2.ge).not_gt, absurd y (((total_scale ⟨x, d⟩).le _).trans (a x d).2.ge).not_gt]
  have lqlam_eq_j : ∀ m e, W C e (κ m) ≤ L := by
    have relative_measure_of_cell_submodule : ∀ {g}, W C ⟨x0, d0⟩ g = L → g ≠ 0 := fun h e => h_zero_smul (by rw [← h, e, map_zero])
    have t1 := (c1 ⟨x0, d0⟩).trans_lt sc_inv_lam_pow_le_one
    have a : W C ⟨x0, d0⟩ (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)) ≤ L := by
      by_cases y : W C ⟨x0, d0⟩ (u 1) < W C ⟨x0, d0⟩ (u 0)
      · obtain ⟨-, -, max_val_second_pair, implication_chain_2⟩ := transform_membership_and_weight_properties s (ideal_witness_finite_set_property ⟨x0, d0⟩) (m := 1) y
        exact (weight_bound_ratio_le_discriminant (n 1) (derivation_condition_preserved_under s 1).2.1 t1 ((total_scale ⟨x0, d0⟩).permuted_b 1) y.le coeff_map_ideal_image (relative_measure_of_cell_submodule max_val_second_pair) h_fifth_component.le implication_chain_2).trans_eq max_val_second_pair
      · obtain ⟨max_val_second_pair, -, implication_chain_2, -⟩ := ideal_witness_finite_set_property ⟨x0, d0⟩
        rw [show sorted_index_map ((C.S x0).w d0) u = u by
          unfold sorted_index_map; rw [if_neg y, if_neg (A2.trans coeff_map_ideal_image.symm).not_gt]; rfl] at max_val_second_pair implication_chain_2
        exact (weight_bound_ratio_le_discriminant s.ne (derivation_condition_preserved_under s 0).2.1 t1 (total_scale ⟨x0, d0⟩) (not_lt.1 y) coeff_map_ideal_image (relative_measure_of_cell_submodule max_val_second_pair) h_fifth_component.le implication_chain_2).trans_eq max_val_second_pair
    have b := I ⟨x0, d0⟩
    rw [if_neg homogeneous_ideal_membership, map_pow] at b
    have c := (W C ⟨x0, d0⟩).map_sub_le (le_of_pow7_le_pow7 (b.trans (drop (mul_comm _ _) (mul_le_one'
      (pow_le_one₀ zero_le' sc_inv_lam_pow_le_one.le) (pow_le_one₀ zero_le' h_fifth_component.le))))) a
    rw [show one_le_I1 D (permuted_b u 2) + κ 2 - derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) = κ 2 from add_sub_cancel_left _ _] at c
    intro m e
    have f : W C e (κ 2) ≤ L := ((weight_eq_on_algebra_map _ e.2 _).trans ((valuation_of_algebra_map_eq C _ (fun e => tower_monotone_upper e 2 0) x0 e.1).trans
      (weight_eq_on_algebra_map _ d0 _).symm)).trans_le c
    have f' : W C e (algebraMap K F k) ≤ L := by rw [← Valuation.map_neg, ← map_neg]; exact f
    fin_cases m
    exacts [f', f, f, f']
  obtain ⟨f, f1, f2⟩ : ∃ f : residue_ball_data C → F, (∀ e m, W C e (permuted_b u m 0) < W C e (permuted_b u m 1) → f e = monomial_product_eval_multilinear_expansion_and_weighted_bounds D (permuted_b u m) (κ m)) ∧
      ∀ e, (¬ ∃ m, W C e (permuted_b u m 0) < W C e (permuted_b u m 1)) → f e = main_test_function D u :=
    ⟨fun e => if h : ∃ m, W C e (permuted_b u m 0) < W C e (permuted_b u m 1) then monomial_product_eval_multilinear_expansion_and_weighted_bounds D (permuted_b u h.choose) (κ h.choose) else main_test_function D u,
      fun e m h => by
        have y : ∃ m, W C e (permuted_b u m 0) < W C e (permuted_b u m 1) := ⟨m, h⟩
        simp only [dif_pos y, (total_scale e).floor_div_unique y.choose_spec h], fun e h => dif_neg h⟩
  have mid : ∀ x d, (¬ ∃ m, (C.S x).base_valuation (permuted_b u m 0) < (C.S x).base_valuation (permuted_b u m 1)) → ∃ a y r, f ⟨x, d⟩ = a * y ^ 4 ∧
      main_test_function D u = a * (y + r) ^ 4 ∧ (C.S x).base_valuation (a * r ^ 4) ≤ τ ^ 12 * Θ ^ 2 * L ^ 12 := fun x d h => by
    by_cases y : ∃ m, (C.S x).w d (permuted_b u m 0) < (C.S x).w d (permuted_b u m 1)
    swap
    · exact ⟨_, _, 0, f2 ⟨x, d⟩ y, by rw [add_zero]; rfl, by simp⟩
    obtain ⟨m, y⟩ := y
    obtain ⟨e1, e2, ratio_bilinear_derivation_difference⟩ := ((total_scale ⟨x, d⟩).permuted_b m).strict_order_case_weight_pattern y
    obtain ⟨-, -, max_val_second_pair, implication_chain_2⟩ := transform_membership_and_weight_properties s (ideal_witness_finite_set_property ⟨x, d⟩) y
    refine ⟨_, _, scaled_lambda D (permuted_b u m) (κ m), f1 ⟨x, d⟩ m y, by rw [sub_add_cancel]; exact (derivation_condition_preserved_under s m).2.2.symm, ?_⟩
    rw [← c0 x]
    exact w_antitone (n m) (S_valuations_of_two_are_unit _).1 ((complex_structure_derivation_valuation_complex.valuation_min_monotone _ d y.le).eq_of_not_lt fun a => h ⟨m, a⟩)
      (le_antisymm (complex_structure_derivation_valuation_complex.valuation_min_monotone _ d (e2.trans ratio_bilinear_derivation_difference.symm).le) (complex_structure_derivation_valuation_complex.valuation_min_monotone _ d (e2.trans ratio_bilinear_derivation_difference.symm).ge)) h_theta_ne_zero h_fifth_component.le
      (weight_ge_of_val_zero_ge _ d h_surj (implication_chain_2 (ratio_bilinear_derivation_difference.trans ((total_scale ⟨x, d⟩).permuted_b m).weight_level_equals_N.symm)).1) (weight_le_of_val_zero_le _ d h_one_mem_l max_val_second_pair.le)
      (by rw [c0 x]; exact weight_le_of_val_zero_le _ d (h_deficiency _ _ _) (II m ⟨x, d⟩ ⟨(y.trans e1).trans_eq ratio_bilinear_derivation_difference.symm, e1.trans_eq ratio_bilinear_derivation_difference.symm⟩))
  have param_power : ∀ e, f e ∈ bounded_degree_condition_witness_weighted_valuation C e := fun e => (Classical.em _).elim (fun ⟨m, y⟩ => f1 e m y ▸ tower_monotone_upper e m 4) fun y => f2 e y ▸ p_adic_density_averaging e
  refine (weight_dichotomy C f (covering_property_fast_growing_bounds_algebraic 12 2 12) (h_deficiency _ _ _) (fun e => .inr (param_power e)) (fun e e' he => ?_) (fun x d d' h => ?_)
    fun e => ?_).symm.imp (fun h x d v E => ?_) fun h x => ?_
  · exact (Classical.em _).elim (fun ⟨m, y⟩ => (f1 e' m ((cross e e' he _ _).2 y)).trans (f1 e m y).symm) fun y =>
      (f2 e' fun ⟨m, a⟩ => y ⟨m, (cross e e' he _ _).1 a⟩).trans (f2 e y).symm
  · by_cases y : ∃ m, (C.S x).base_valuation (permuted_b u m 0) < (C.S x).base_valuation (permuted_b u m 1)
    · obtain ⟨m, y⟩ := y
      rw [f1 ⟨x, d'⟩ m (complex_structure_derivation_valuation_complex.valuation_order_respects_height _ d' y), ← f1 ⟨x, d⟩ m (complex_structure_derivation_valuation_complex.valuation_order_respects_height _ d y), sub_self, map_zero]
      exact zero_le'.trans_lt h
    obtain ⟨a, z, r, e1, e2, ratio_bilinear_derivation_difference⟩ := mid x d y
    obtain ⟨a', z', r', bounded_rational_projection_from_linear_map, bounded_height_and_index_main_implication, nonzero_weight_existence_main_implication_chains_2⟩ := mid x d' y
    have g23_has_valuation_one := valuation_binomial_inequality (C.S x).base_valuation (a := a) (x := z) (y := z + r) (n := 4)
      (by rw [add_sub_cancel_left, ← e1]; exact ratio_bilinear_derivation_difference.trans_lt h)
    rw [← e1, ← e2] at g23_has_valuation_one
    have product_le_exponential := Valuation.map_eq_of_sub_lt _ g23_has_valuation_one
    have card_le_two_pow_threshold := valuation_binomial_inequality (C.S x).base_valuation (a := a') (x := z' + r') (y := z') (n := 4)
      (by rw [sub_add_cancel_left, Even.neg_pow (by decide), ← bounded_height_and_index_main_implication, product_le_exponential]; exact nonzero_weight_existence_main_implication_chains_2.trans_lt h)
    rw [← bounded_rational_projection_from_linear_map, ← bounded_height_and_index_main_implication, product_le_exponential] at card_le_two_pow_threshold
    rw [← sub_add_sub_cancel _ (main_test_function D u)]
    exact Valuation.map_add_lt _ card_le_two_pow_threshold g23_has_valuation_one
  · by_cases y : ∃ m, W C e (permuted_b u m 0) < W C e (permuted_b u m 1)
    · obtain ⟨m, y⟩ := y
      rw [f1 e m y]
      exact topologically_generates e m _ (tower_monotone_upper e m 4) (fun _ h => h.2.2.2) fun v E => (((en e v E).1 m _).2.2 y).1
    · rw [f2 e y]
      exact topologically_generates e 0 _ (p_adic_density_averaging e) (fun _ h => (derivation_condition_preserved_under s 0).2.2 ▸ h.2.2.1) fun v E => ((en e v E).2 y).1
  · by_cases y : ∃ m, (C.S x).w d (permuted_b u m 0) < (C.S x).w d (permuted_b u m 1)
    · obtain ⟨m, y⟩ := y
      refine (((en ⟨x, d⟩ v E).1 m _).2.2 y).2.1 (f1 ⟨x, d⟩ m y ▸ log_zero_implies_valuation_one E.1 (fun e => ?_)
        ((E.2.2.2.2 _ (param_power ⟨x, d⟩)).1.symm.trans (h ⟨x, d⟩).2))
      have := (h ⟨x, d⟩).1
      rw [e, map_zero] at this
      exact not_lt_zero' this
    · exact fun i => .inl (((en ⟨x, d⟩ v E).2 y).2 i)
  have st : ∀ d m, (C.S x).w d (permuted_b u m 0) < (C.S x).w d (permuted_b u m 1) → def_weighted_product_term D ((C.S x).w d) (permuted_b u m) ≤ τ ^ 4 * Θ ^ 2 :=
    fun d m y => by
      obtain ⟨-, -, max_val_second_pair, implication_chain_2⟩ := transform_membership_and_weight_properties s (ideal_witness_finite_set_property ⟨x, d⟩) y
      rw [← c1 ⟨x, d⟩]
      exact main_weight_bound_conclusion (n m) ((S_valuations_of_two_are_unit _).2 d) ((total_scale ⟨x, d⟩).permuted_b m) y h_zero_smul max_val_second_pair h_fifth_component.le implication_chain_2 (lqlam_eq_j m ⟨x, d⟩)
        (by rw [c1 ⟨x, d⟩, ← f1 ⟨x, d⟩ m y]; exact h ⟨x, d⟩)
  have sc_inv_lam_pow_c : ∀ w δ, One D w δ u L Θ → (¬ ∃ m, w (permuted_b u m 0) < w (permuted_b u m 1)) → w (main_test_function D u) ≤ τ ^ 12 * Θ ^ 2 * L ^ 12 →
      def_case_split_term D w u ≤ τ ^ 4 * Θ ^ 2 := fun w δ o y b => by
    obtain ⟨a, e0, e2⟩ := no_strict_order_implies_identity_and_equal_weights y
    have l := o.1
    rw [a] at l
    have e := weight_lam_identity (w := w) s.ne fun e => h_zero_smul (by rw [← l, e, map_zero])
    rw [if_neg e0.not_lt, l] at e
    rw [def_case_split_term, if_pos e2, a]
    exact (Top_H_cancel (pow_ne_zero 12 h_zero_smul) (e.trans_le b)).trans
      (mul_le_mul' (pow_le_pow_of_le_one zero_le' sc_inv_lam_pow_le_one.le (by norm_num)) le_rfl)
  refine ⟨⟨?_, fun d => ?_⟩, fun d => (C.kinds x d).imp_right fun determinant_nat_abs b hb K_Co_no_le_D1 => ?_⟩
  · obtain ⟨d⟩ := dir x
    rw [c0 x]
    by_cases y : ∃ m, (C.S x).base_valuation (permuted_b u m 0) < (C.S x).base_valuation (permuted_b u m 1)
    · obtain ⟨m, y⟩ := y
      have a := st d m (complex_structure_derivation_valuation_complex.valuation_order_respects_height _ d y)
      rw [def_weighted_product_term, if_pos (complex_structure_derivation_valuation_complex.valuation_order_respects_height _ d y)] at a
      rw [(transform_membership_and_weight_properties s (adjoint_action_eigenvalue_bounds x) y).2.1, def_weighted_product_term, if_pos y]
      exact weight_le_of_val_zero_le _ d (three_le_two_pow_I1 _ _) a
    · obtain ⟨a, z, r, e1, e2, ratio_bilinear_derivation_difference⟩ := mid x d y
      exact sc_inv_lam_pow_c _ _ (adjoint_action_eigenvalue_bounds x) y (e2 ▸ (weight_bound_sum_pow _ _ _ _ 4).trans (max_le (e1 ▸ weight_le_of_val_zero_le _ d (h_deficiency _ _ _) (h ⟨x, d⟩)) ratio_bilinear_derivation_difference))
  · rw [c0 x]
    by_cases y : ∃ m, (C.S x).w d (permuted_b u m 0) < (C.S x).w d (permuted_b u m 1)
    · obtain ⟨m, y⟩ := y
      rw [(transform_membership_and_weight_properties s (ideal_witness_finite_set_property ⟨x, d⟩) y).2.1]
      exact st d m y
    · exact sc_inv_lam_pow_c _ _ (ideal_witness_finite_set_property ⟨x, d⟩) y (f2 ⟨x, d⟩ y ▸ h ⟨x, d⟩)
  obtain ⟨m, y, rfl⟩ := (total_scale ⟨x, d⟩).ratio_reduction hb fun e => by
    by_cases index_three : b 1 = 0
    · simp [index_three, zero_valuation_int_part_algebraic_laws] at K_Co_no_le_D1
    · rw [equal_weight_implies_quotient_weight_one index_three e, one_valuation_int_part_algebraic_laws] at K_Co_no_le_D1; omega
  rcases determinant_nat_abs with determinant_nat_abs | ⟨v, E⟩
  · rw [valuation_div_ordered_group_valuation (n m 0) (n m 1), S_w_direction_vanishing determinant_nat_abs (a := permuted_b u m 0) (h_prob_indep_2 _), S_w_direction_vanishing determinant_nat_abs (a := permuted_b u m 1) (h_prob_indep_2 _)] at K_Co_no_le_D1
    omega
  have a := (((en ⟨x, d⟩ v E).1 m (sign_of_bool k m)).2.2 y).2.2 K_Co_no_le_D1 (tower_monotone_upper ⟨x, d⟩ m 1)
  have b : (C.S x).w d (test_polynomial D (permuted_b u m) 1 - scaled_lambda D (permuted_b u m) (κ m)) = (C.S x).w d (lam_sq_over_56 D (permuted_b u m)) := by
    by_cases e : test_polynomial D (permuted_b u m) 1 - scaled_lambda D (permuted_b u m) (κ m) - lam_sq_over_56 D (permuted_b u m) = 0
    · rw [sub_eq_zero.1 e]
    refine Valuation.map_eq_of_sub_lt _ (not_le.1 fun c => a.not_ge ?_)
    have : v (_ / _) ≤ 1 := (E.2.2.2.2 _ (tower_monotone_upper ⟨x, d⟩ m 5)).2 (valuation_conditions_imply_le_one c)
    rwa [map_div₀, div_le_one₀ (zero_lt_iff.2 (v.ne_zero_iff.2 e))] at this
  obtain ⟨-, e2, ratio_bilinear_derivation_difference⟩ := ((total_scale ⟨x, d⟩).permuted_b m).strict_order_case_weight_pattern y
  have max_val_second_pair := (transform_membership_and_weight_properties s (ideal_witness_finite_set_property ⟨x, d⟩) y).2.2.1
  have relative_measure_of_cell_submodule : lam D (permuted_b u m) ≠ 0 := fun e => h_zero_smul (by rw [← max_val_second_pair, e, map_zero])
  have c := h ⟨x, d⟩
  have n1 := n m 1
  have norm_of_two_eq_half := n m 2
  have degree_triple := n m 3
  rw [f1 ⟨x, d⟩ m y, monomial_product_eval_multilinear_expansion_and_weighted_bounds, map_mul, map_pow, b, ← map_pow, ← map_mul, show wt (permuted_b u m) * lam_sq_over_56 D (permuted_b u m) ^ 4 =
    permuted_b u m 0 * permuted_b u m 1 * (ratio_over_lam D (permuted_b u m) ^ 2 / 8) ^ 4 / permuted_b u m 3 ^ 2 * lam D (permuted_b u m) ^ 12 /
      (7 ^ 4 * (permuted_b u m 2 / permuted_b u m 3) ^ 3) by rw [wt, lam_sq_over_56, ratio_over_lam, one_le_I1]; field_simp; ring, map_div₀ _ (_ * _ ^ 12),
    map_mul, map_mul, map_pow, map_pow, map_pow, max_val_second_pair, (weight_two_lt_one_implies_seven_and_six_seven ((S_valuations_of_two_are_unit _).2 d)).1, equal_weight_implies_quotient_weight_one degree_triple (e2.trans ratio_bilinear_derivation_difference.symm),
    one_pow, one_pow, mul_one, div_one] at c
  rw [show (8 : F) = 2 ^ 3 by norm_num] at c ⊢
  rw [map_pow (C.S x).base_valuation, c0 x, ← pow_mul]
  exact Top_H_cancel (pow_ne_zero 12 h_zero_smul) c

end bounded_height_framework.valuation_geometric_conditions.derivation_valuation_bounds
