import Proofs.valuation_edge_dichotomy

noncomputable section
namespace bounded_height_framework.valuation_geometric_conditions
open Classical bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework bounded_height_framework.valuation_dichotomy_main

variable {K F : Type} [Field K] [IsAlgClosed K] [Field F] [CharZero F] [Algebra K F] {D E : Derivation K F F}
  {u θ η : Fin 4 → F} {B : Set F} {T : (F → F) → (F → F) → Set F} {C : search_tree_structure D B T} {m : Fin 4} {t : Γ}
local notation "ι" => algebraMap K F
omit [IsAlgClosed K] [CharZero F] in
theorem edge_property_structure.lower_tail_sup {build_step_result : C.V → Prop} {A : residue_ball_data C → Prop} (R : edge_property_structure C build_step_result A) (f : (F → F) → F) {Y : Γ} (covering_property_fast_growing_bounds_algebraic : Y ≠ 0)
    (hY : valuation_int_part Y = 0) (hT : ∀ e, f (frobenius_lift_quotient_rule C e) ∈ bounded_degree_condition_witness_weighted_valuation C e) (hC : ∀ x, ¬ build_step_result x → ∀ d d', A ⟨x, d⟩ → Y ≤ (C.S x).base_valuation (f ((C.S x).δ d)) →
      (C.S x).base_valuation (f ((C.S x).δ d') - f ((C.S x).δ d)) < (C.S x).base_valuation (f ((C.S x).δ d)))
    (hB : ∀ e : residue_ball_data C, build_step_result e.1 → A e → W C e (f (frobenius_lift_quotient_rule C e)) < Y)
    (hN : ∀ e, A e → (∃ e', C.Edge e e') ∨ 0 ≤ valuation_int_part (W C e (f (frobenius_lift_quotient_rule C e)))) (e : residue_ball_data C) (h : A e) :
    W C e (f (frobenius_lift_quotient_rule C e)) < Y := by
  have k := R.le f covering_property_fast_growing_bounds_algebraic hY hT (fun x a d d' b c => hC x a d d' b c.le) (fun e a b => weight_le_of_val_zero_le _ _ hY (hB e a b).le) hN
  refine (k e h).lt_of_ne fun z => ?_
  obtain ⟨e', a, b⟩ := (R.top f hY hT hC k).valuation_bound_for_eta ⟨h, z⟩
  exact (hB e' a b.1).ne b.2
namespace extended_structure_prop_valuation_geometric_conditions
variable (h : extended_structure_prop_valuation_geometric_conditions E u θ η C t) (hz : ∀ x m, valid_encoding_structure_conditional_midpoint_protocol u m (C.S x).base_valuation → (C.S x).base_valuation (indicator_pair_gaussian_flat_zeta_2 (permute_fin4 m u) * test_polynomial E (permute_fin4 m u) (permute_fin4 m θ) ^ 4) ≤ t ^ 12)
include h
omit [IsAlgClosed K] in
theorem norm_of_four_lt_t (x : C.V) : (C.S x).base_valuation 4 < t := by
  rw [show (4 : F) = 2 * 2 by norm_num, map_mul, h.two]; exact mul_lt_of_lt_one_left h.t_pos h.t_lt_one
include hz
omit [IsAlgClosed K] in
theorem power_seventh_valuation_bound {x : C.V} (a : valid_encoding_structure_conditional_midpoint_protocol u m (C.S x).base_valuation) {y : F} (p : main_hypothesis_structure_valuation_geometric_conditions_2 E (permute_fin4 m u) (permute_fin4 m θ) (permute_fin4 m η) (C.S x).base_valuation y) :
    (C.S x).base_valuation (y ^ 7 * test_polynomial E (permute_fin4 m u) (permute_fin4 m θ)) ≤ (C.S x).base_valuation 8 := by
  have k := hz x m a
  rw [map_mul, indicator_pair_gaussian_flat_zeta_2, map_div₀, map_mul, map_pow, p.g1, p.g2, mul_one, one_pow, div_one, p.nested_aeval_evaluation_map, ← map_mul, ← h.s_x_pow_two_eq_t_pow_n x] at k
  refine le_of_pow_le_pow_left₀ four_ne_zero zero_le' ?_
  rw [← map_pow, ← map_pow]
  exact ((congrArg (C.S x).base_valuation (by ring)).trans_le k).trans_eq (congrArg (C.S x).base_valuation (by norm_num))
omit [IsAlgClosed K] in
theorem shift_label {x : C.V} (a : valid_encoding_structure_conditional_midpoint_protocol u m (C.S x).base_valuation) {y : F} (p : main_hypothesis_structure_valuation_geometric_conditions_2 E (permute_fin4 m u) (permute_fin4 m θ) (permute_fin4 m η) (C.S x).base_valuation y) (d d' : (C.S x).Dir) :
    (C.S x).base_valuation (finsupp_zmod_p_pow E (permute_fin4 m u) (permute_fin4 m θ) (permute_fin4 m η) ((C.S x).δ d') 1 - finsupp_zmod_p_pow E (permute_fin4 m u) (permute_fin4 m θ) (permute_fin4 m η) ((C.S x).δ d) 1) ≤ t ∧
    (C.S x).base_valuation (neg_u_ratio (permute_fin4 m u) 0 * (expression_valuation_geometric_conditions_5 E (permute_fin4 m u) (permute_fin4 m θ) (permute_fin4 m η) ((C.S x).δ d') - expression_valuation_geometric_conditions_5 E (permute_fin4 m u) (permute_fin4 m θ) (permute_fin4 m η) ((C.S x).δ d)) ^ 4) < t ^ 4 ∧
    (y = 1 → (C.S x).base_valuation (lambda_squared_times_ratio E (permute_fin4 m u) (permute_fin4 m θ) (permute_fin4 m η) ((C.S x).δ d') - lambda_squared_times_ratio E (permute_fin4 m u) (permute_fin4 m θ) (permute_fin4 m η) ((C.S x).δ d)) < t) ∧
    (C.S x).base_valuation (majorant_and_smoothness E (permute_fin4 m u) ((C.S x).δ d') - majorant_and_smoothness E (permute_fin4 m u) ((C.S x).δ d)) ≤ t * max 1 ((C.S x).base_valuation (difference_of_coordinate_projections E (permute_fin4 m u) 0 3)) := by
  obtain ⟨c, c0, hc⟩ := h.sc
  obtain ⟨φ, hφ⟩ := delta_approximation_exists (C.S x) d d'
  obtain ⟨a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := p.shift (h.power_seventh_valuation_bound hz a p) (δ := (C.S x).δ d) (δ' := (C.S x).δ d') (φ := φ / ι c) fun g => by
    rw [hc, Derivation.smul_apply, Algebra.smul_def, ← mul_assoc, div_mul_cancel₀ _ ((map_ne_zero _).2 c0)]
    exact hφ g
  rw [h.two] at a1 a_le_t_minus_invR_times_J_with_Q
  refine ⟨a1, ?_, fun z => (a3 z).trans_lt (h.norm_of_four_lt_t x), a_le_t_minus_invR_times_J_with_Q⟩
  rw [map_mul, p.nested_aeval_evaluation_map, ← map_mul, show (28 : ℕ) = 7 * 4 from rfl, pow_mul, ← mul_pow, map_pow]
  exact pow_lt_pow_left₀ (a2.trans_lt (h.norm_of_four_lt_t x)) zero_le' four_ne_zero
theorem weight_of_special_elements_equals_one {e : residue_ball_data C} (a : valid_encoding_structure_conditional_midpoint_protocol u m (W C e)) : W C e (cross_diff_1_2 E (permute_fin4 m u)) = 1 ∧ W C e (difference_of_coordinate_projections E (permute_fin4 m u) 1 3) = 1 := by
  obtain ⟨y, p⟩ := h.scaled_base_point a.up
  have a1 := h.W_C_e_of_cross_index_eq_one e (by decide) p.p1
  have a3 := h.W_C_e_of_cross_index_eq_one (m := m) e (i := 2) (j := 1) (by decide) ((congrArg (C.S e.1).base_valuation (by simp only [difference_minus_theta_gap, difference_of_coordinate_projections]; ring)).trans_le
    ((C.S e.1).base_valuation.map_sub_le p.p2 p.p1))
  have k : W C e (-(difference_of_coordinate_projections E (permute_fin4 m u) 1 3 * difference_of_coordinate_projections E (permute_fin4 m u) 2 3 * (difference_of_coordinate_projections E (permute_fin4 m u) 2 3 - difference_of_coordinate_projections E (permute_fin4 m u) 1 3))) = 1 := by
    rw [Valuation.map_neg, map_mul, map_mul, a1, h.W_C_e_of_cross_index_eq_one e (by decide) p.p2, one_mul, one_mul, ← a3]
    simp only [difference_of_coordinate_projections, sub_sub_sub_cancel_right]
  exact ⟨((W C e).map_eq_of_sub_lt ((weight_lt_of_val_zero_lt _ _ one_valuation_int_part_algebraic_laws ((p.discriminant_like_expression_bounded (h.power_seventh_valuation_bound hz a.up p)).trans_lt p.two)).trans_eq k.symm)).trans k, a1⟩
omit [IsAlgClosed K] [CharZero F] hz in
theorem valuation_of_f_equals_one {e : residue_ball_data C} {v : Valuation F Γ} {z f : F} {n : ℕ} (c : valuation_data_structure_valuation_geometric_conditions E u θ η C m e v z n) (hf : f ∈ candidate_list E (permute_fin4 m u) (permute_fin4 m θ) (permute_fin4 m η) (frobenius_lift_quotient_rule C e))
    {Y : Γ} (covering_property_fast_growing_bounds_algebraic : Y ≠ 0) (hY : valuation_int_part Y = 0) (a : W C e f = Y) : v f = 1 :=
  log_zero_implies_valuation_one c.pl (fun z => covering_property_fast_growing_bounds_algebraic (by rw [← a, z, map_zero])) ((c.tm _ (h.membership_in_edge_valuation_dichotomy e m hf)).1.symm.trans ((congrArg valuation_int_part a).trans hY))
theorem valuation_subring_and_power_bound {e : residue_ball_data C} {v : Valuation F Γ} {z : F} {n : ℕ} (c : valuation_data_structure_valuation_geometric_conditions E u θ η C m e v z n) (a : valid_encoding_structure_conditional_midpoint_protocol u m (W C e)) :
    frobenius_lift_quotient_rule C e (neg_u_ratio (permute_fin4 m u) 0) / neg_u_ratio (permute_fin4 m u) 0 ∈ v.valuationSubring ∧ v (neg_u_ratio (permute_fin4 m u) 0 * expression_valuation_geometric_conditions_5 E (permute_fin4 m u) (permute_fin4 m θ) (permute_fin4 m η) (frobenius_lift_quotient_rule C e) ^ 4) ≤ 1 ∧
      (n ≠ 0 → v (neg_u_ratio (permute_fin4 m u) 0 * expression_valuation_geometric_conditions_5 E (permute_fin4 m u) (permute_fin4 m θ) (permute_fin4 m η) (frobenius_lift_quotient_rule C e) ^ 4) = 1 → n = 8) := by
  have x0 : frobenius_lift_quotient_rule C e (neg_u_ratio (permute_fin4 m u) 0) / neg_u_ratio (permute_fin4 m u) 0 ∈ v.valuationSubring := by
    show v _ ≤ 1
    rw [map_div₀, div_le_one₀ (valuation_pos_nonzero v (c.reg.tofour_element_configuration.permuted_u_nonzero 0))]; exact c.hd _
  obtain ⟨r, hr, e0⟩ := valuation_le_implies_subring_multiple (c.hd (entries_in_ring_of_integers E (permute_fin4 m u)))
  obtain ⟨b, g23_has_valuation_one, b', product_le_exponential, e1⟩ := c.reg.linear_expression (fun z => by simpa [z] using (h.weight_of_special_elements_equals_one hz a).1) hr (zero_mem _)
    (by linear_combination e0) x0
  have := lead (X := expression_valuation_geometric_conditions_5 E (permute_fin4 m u) (permute_fin4 m θ) (permute_fin4 m η) (frobenius_lift_quotient_rule C e)) c.pl c.ht c.reg.lifted_point_value (c.reg.tofour_element_configuration.permuted_u_nonzero 0) c.hm (neg_mem c.reg.threshold_count.2.1) g23_has_valuation_one product_le_exponential
    (by rwa [c.reg.tofour_element_configuration.eval_of_permuted_equals_coefficient]) c.or
  exact ⟨x0, this.1, this.2.1⟩
omit [IsAlgClosed K] in
theorem polynomial_condition_for_vertex {x : C.V} (a : row_op_closed_property u (C.S x)) (m : Fin 4) : main_hypothesis_structure_valuation_geometric_conditions_3 E (C.S x) (permute_fin4 m u) (permute_fin4 m θ) (permute_fin4 m η) (C.q x) := by
  have b := h.tokey_hypotheses_bundle.constant_color_count a
  have g : ∀ i, neg_u_ratio (permute_fin4 m u) i = -u (permute_fin4 m id i) / u (permute_fin4 m id 3) := fun i => by rw [neg_u_ratio, perm_commutes_with_indexing u m i, perm_commutes_with_indexing u m 3]
  refine ⟨h.one_satisfies_edge_valuation_dichotomy b m, h.power_seventh_valuation_bound hz (b.all_equal_implies_nondegenerate m) (h.one_satisfies_edge_valuation_dichotomy b m), C.frob x, ?_, fun d => ?_, fun i => ?_, ?_⟩
  · choose s k hk using h.hs x
    exact ⟨fun i => s (permute_fin4 m id i) (permute_fin4 m id 3), fun i => k (permute_fin4 m id i) (permute_fin4 m id 3), fun d i => by
      rw [perm_commutes_with_indexing θ m i, perm_commutes_with_indexing θ m 3, perm_commutes_with_indexing η m i, perm_commutes_with_indexing η m 3]; exact hk _ _ d⟩
  · rw [g, g, g]
    exact ⟨h.hH x b d _ _ _ (perm_is_injective m _ _ (by decide)) (perm_is_injective m _ _ (by decide)) (perm_is_injective m _ _ (by decide)),
      h.hH x b d _ _ _ (perm_is_injective m _ _ (by decide)) (perm_is_injective m _ _ (by decide)) (perm_is_injective m _ _ (by decide))⟩
  · obtain ⟨⟨c1, e1⟩, -⟩ := h.residue_ball_center (permute_fin4 m id i)
    obtain ⟨⟨c2, e2⟩, -⟩ := h.residue_ball_center (permute_fin4 m id 3)
    exact ⟨c1 - c2, by rw [perm_commutes_with_indexing θ m i, perm_commutes_with_indexing θ m 3, e1, e2, map_sub]⟩
  · obtain ⟨i, j, -, c⟩ := a
    have k : ∀ m i : Fin 4, permute_fin4 m id (permute_fin4 m id i) = i := by decide
    exact ⟨permute_fin4 m id i, permute_fin4 m id j, by rw [perm_commutes_with_indexing u m (permute_fin4 m id i), perm_commutes_with_indexing u m (permute_fin4 m id j), k, k]; exact c⟩
theorem contradiction_from_weight_bound (hw : ∀ e m, cost_structure u m (W C e) → W C e (indicator_pair_gaussian_flat_zeta_2 (permute_fin4 m u) * test_polynomial E (permute_fin4 m u) (permute_fin4 m θ) ^ 4) ≤ t ^ 12) : False := by
  have N := h.tokey_hypotheses_bundle
  haveI := C.finite
  have d0 := fun x => (N.star_nonempty_dirs x).some
  obtain ⟨x0, refinement_with_imaginary_part_condition, top⟩ := Set.exists_max_image {x | row_op_closed_property u (C.S x)}
    (fun x => max t ((C.S x).base_valuation (lambda_squared_times_ratio E u θ η ((C.S x).δ (d0 x))))) (Set.toFinite _) (N.mv.elim fun e a => ⟨e.1, a⟩)
  obtain ⟨Y, hY⟩ : ∃ Y, Y = max t ((C.S x0).base_valuation (lambda_squared_times_ratio E u θ η ((C.S x0).δ (d0 x0)))) := ⟨_, rfl⟩
  rw [← hY] at top
  have norm_via_algebra_map : t ≤ Y := hY ▸ le_max_left _ _
  have covering_property_fast_growing_bounds_algebraic := h.t_pos.trans_le norm_via_algebra_map
  obtain ⟨y, hy⟩ : ∃ y : K, (C.S x0).base_valuation (ι y) = Y := by
    rcases max_choice t ((C.S x0).base_valuation (lambda_squared_times_ratio E u θ η ((C.S x0).δ (d0 x0)))) with c | c <;> rw [hY, c]
    exacts [⟨2, by rw [map_ofNat, h.two]⟩, ((C.S x0).scale _).imp fun _ z => z.symm]
  have h_deficiency : valuation_int_part Y = 0 := by rw [← hy, (C.S x0).valuation_int_zero]
  have val_int_pow_zero : valuation_int_part (Y ^ 4) = 0 := by rw [← hy, ← map_pow, (C.S x0).valuation_int_zero]
  have la : ∀ x, row_op_closed_property u (C.S x) → ∀ d m,
      (C.S x).base_valuation (lambda_squared_times_ratio E (permute_fin4 m u) (permute_fin4 m θ) (permute_fin4 m η) ((C.S x).δ d) - lambda_squared_times_ratio E u θ η ((C.S x).δ (d0 x))) < Y ∧
      (C.S x).base_valuation (expression_valuation_geometric_conditions_5 E (permute_fin4 m u) (permute_fin4 m θ) (permute_fin4 m η) ((C.S x).δ d) - lambda_squared_times_ratio E u θ η ((C.S x).δ (d0 x))) < Y ∧
      (C.S x).base_valuation (lambda_squared_times_ratio E (permute_fin4 m u) (permute_fin4 m θ) (permute_fin4 m η) ((C.S x).δ d)) ≤ Y ∧ (C.S x).base_valuation (finsupp_zmod_p_pow E (permute_fin4 m u) (permute_fin4 m θ) (permute_fin4 m η) ((C.S x).δ d) 1) ≤ Y := fun x a d m => by
    have v := h.polynomial_condition_for_vertex hz a 0
    have g23_has_valuation_one : (C.S x).base_valuation (lambda_squared_times_ratio E (permute_fin4 m u) (permute_fin4 m θ) (permute_fin4 m η) ((C.S x).δ d) - lambda_squared_times_ratio E u θ η ((C.S x).δ d)) < t :=
      (v.pt.approximation_error_bound_under_permutation v.hz (delta_weight_additive _ d) m).trans_lt (h.norm_of_four_lt_t x)
    have product_le_exponential : (C.S x).base_valuation (lambda_squared_times_ratio E u θ η ((C.S x).δ d) - lambda_squared_times_ratio E u θ η ((C.S x).δ (d0 x))) < t :=
      (h.shift_label hz ((N.constant_color_count a).all_equal_implies_nondegenerate 0) v.pt (d0 x) d).2.2.1 rfl
    have card_le_two_pow_threshold := ((C.S x).base_valuation.map_add_lt g23_has_valuation_one product_le_exponential).trans_le norm_via_algebra_map
    rw [sub_add_sub_cancel] at card_le_two_pow_threshold
    have complex_expression_le_bound := (C.S x).base_valuation.map_add_le card_le_two_pow_threshold.le ((le_max_right _ _).trans (top x a))
    rw [sub_add_cancel] at complex_expression_le_bound
    obtain ⟨bound_le_two_pow_threshold, poly_struct_invariance⟩ := (h.polynomial_condition_for_vertex hz a m).valuation_bounds_for_delta_expressions d ((h.two x).trans_le norm_via_algebra_map) complex_expression_le_bound
    have p_adic_quotient_comp := (C.S x).base_valuation.map_add_lt poly_struct_invariance card_le_two_pow_threshold
    rw [sub_add_sub_cancel] at p_adic_quotient_comp
    exact ⟨card_le_two_pow_threshold, p_adic_quotient_comp, complex_expression_le_bound, bound_le_two_pow_threshold⟩
  have valuation_module : ∀ {A : residue_ball_data C → Prop} (m : Fin 4), edge_property_structure C (fun x => row_op_closed_property u (C.S x)) A → (∀ e, A e → valid_encoding_structure_conditional_midpoint_protocol u m (W C e)) →
      ∀ e, A e → W C e (finsupp_zmod_p_pow E (permute_fin4 m u) (permute_fin4 m θ) (permute_fin4 m η) (frobenius_lift_quotient_rule C e) 1) ≤ Y := fun m R o => R.le (fun δ => finsupp_zmod_p_pow E (permute_fin4 m u) (permute_fin4 m θ) (permute_fin4 m η) δ 1) covering_property_fast_growing_bounds_algebraic.ne' h_deficiency
    (fun e => h.membership_in_edge_valuation_dichotomy e m (by simp [candidate_list])) (fun x _ d d' a b => by
      obtain ⟨z, p⟩ := h.scaled_base_point (o _ a).up
      exact ((h.shift_label hz (o _ a).up p d d').1.trans norm_via_algebra_map).trans_lt b) (fun e a _ => (la e.1 a e.2 m).2.2.2)
    fun e a => h.fin (o e a) (h.membership_in_edge_valuation_dichotomy e m (by simp [candidate_list])) (fun R r _ g => r.threshold_count.2.2 g) fun v z n c =>
      c.reg.threshold_count.2.2 (unit_valuation_inverse_in_subring (h.valuation_of_f_equals_one c (by simp [candidate_list]) one_ne_zero one_valuation_int_part_algebraic_laws (h.weight_of_special_elements_equals_one hz (o e a)).1))
  have continuous_linear_map_pi_proj := N.distinguished_transfer_to_edges.le (fun δ => lambda_squared_times_ratio E (permute_fin4 0 u) (permute_fin4 0 θ) (permute_fin4 0 η) δ) covering_property_fast_growing_bounds_algebraic.ne' h_deficiency (fun e => h.membership_in_edge_valuation_dichotomy e 0 (by simp [candidate_list]))
    (fun x _ d d' a b => (((h.shift_label hz (a.all_equal_implies_nondegenerate 0).up (h.one_satisfies_edge_valuation_dichotomy (fun i => max_valuation_transfer_to_canonical _ d (a i)) 0) d d').2.2.1 rfl).trans_le norm_via_algebra_map).trans b)
    (fun e a _ => (la e.1 a e.2 0).2.2.1) fun e a => h.fin (a.all_equal_implies_nondegenerate 0) (h.membership_in_edge_valuation_dichotomy e 0 (by simp [candidate_list]))
      (fun R r g _ => (r.higher_power_membership g).2.2.2.1) fun v z n c => (c.reg.higher_power_membership (h.zero_and_inverse_in_valuation_subring c a)).2.2.2.1
  have discriminant_coeff : ∀ m x, ¬ row_op_closed_property u (C.S x) → ∀ d d', cost_structure u m (W C ⟨x, d⟩) →
      Y ^ 4 ≤ (C.S x).base_valuation (neg_u_ratio (permute_fin4 m u) 0 * expression_valuation_geometric_conditions_5 E (permute_fin4 m u) (permute_fin4 m θ) (permute_fin4 m η) ((C.S x).δ d) ^ 4) → (C.S x).base_valuation (neg_u_ratio (permute_fin4 m u) 0 * expression_valuation_geometric_conditions_5 E (permute_fin4 m u) (permute_fin4 m θ) (permute_fin4 m η) ((C.S x).δ d') ^ 4 -
        neg_u_ratio (permute_fin4 m u) 0 * expression_valuation_geometric_conditions_5 E (permute_fin4 m u) (permute_fin4 m θ) (permute_fin4 m η) ((C.S x).δ d) ^ 4) < (C.S x).base_valuation (neg_u_ratio (permute_fin4 m u) 0 * expression_valuation_geometric_conditions_5 E (permute_fin4 m u) (permute_fin4 m θ) (permute_fin4 m η) ((C.S x).δ d) ^ 4) := fun m x _ d d' a b => by
    obtain ⟨z, p⟩ := h.scaled_base_point (N.implies_E _ m a).up
    exact valuation_binomial_inequality _ (((h.shift_label hz (N.implies_E _ m a).up p d d').2.1.trans_le (pow_le_pow_left' norm_via_algebra_map 4)).trans_le b)
  have root_threshold := fun m => (N.valuation_transfer_to_edges m).le (fun δ => neg_u_ratio (permute_fin4 m u) 0 * expression_valuation_geometric_conditions_5 E (permute_fin4 m u) (permute_fin4 m θ) (permute_fin4 m η) δ ^ 4) (pow_pos covering_property_fast_growing_bounds_algebraic 4).ne' val_int_pow_zero
    (fun e => h.membership_in_edge_valuation_dichotomy e m (by simp [candidate_list])) (fun x a d d' b c => discriminant_coeff m x a d d' b c.le) (fun e a _ => by
      have := (C.S e.1).base_valuation.map_add_le (la e.1 a e.2 m).2.1.le ((le_max_right _ _).trans (top _ a))
      rw [sub_add_cancel] at this
      rw [map_mul, (N.constant_color_count a).permuted_u_nonzero h.ne, one_mul, map_pow]; exact pow_le_pow_left' this 4)
    fun e a => h.fin (N.implies_E e m a) (h.membership_in_edge_valuation_dichotomy e m (by simp [candidate_list]))
      (fun R r g _ => (r.higher_power_membership g).2.2.2.2.1 fun z => by simpa [z] using (h.weight_of_special_elements_equals_one hz (N.implies_E e m a)).1)
      fun v z n c => (h.valuation_subring_and_power_bound hz c (N.implies_E e m a)).2.1
  obtain ⟨e0, m, s0, drop_first_var_aeval⟩ : ∃ (e : residue_ball_data C) (m : Fin 4), cost_structure u m (W C e) ∧ W C e (neg_u_ratio (permute_fin4 m u) 0 * expression_valuation_geometric_conditions_5 E (permute_fin4 m u) (permute_fin4 m θ) (permute_fin4 m η) (frobenius_lift_quotient_rule C e) ^ 4) = Y ^ 4 := by
    obtain ⟨L, hL⟩ : ∃ L, L = lambda_squared_times_ratio E u θ η ((C.S x0).δ (d0 x0)) * ι y⁻¹ := ⟨_, rfl⟩
    have sc : ∀ (w : Valuation F Γ) x, w (ι y) = Y → w (x * ι y⁻¹) = w x / Y := fun w x a => by
      rw [map_inv₀, ← div_eq_mul_inv, map_div₀, a]
    have weight_value_nonzero_at := fun d => (weight_eq_on_algebra_map (C.S x0) d y).trans hy
    have L1 : (C.S x0).base_valuation L ≤ 1 := by rw [hL, sc _ _ hy, div_le_one₀ covering_property_fast_growing_bounds_algebraic, hY]; exact le_max_right _ _
    have galois_topology_filter : ∀ {X}, (C.S x0).base_valuation (X - lambda_squared_times_ratio E u θ η ((C.S x0).δ (d0 x0))) < Y → (C.S x0).base_valuation (X * ι y⁻¹ - L) < 1 :=
      fun a => by rwa [hL, ← sub_mul, sc _ _ hy, div_lt_one₀ covering_property_fast_growing_bounds_algebraic]
    have upper_sub := N.constant_color_count refinement_with_imaginary_part_condition
    have prob_ind_bounds : ∀ j, (C.S x0).base_valuation (neg_u_ratio u j) = 1 := (product_space_construction (h.one_satisfies_edge_valuation_dichotomy upper_sub 0)).1
    have val : ∀ d m {X}, valid_encoding_structure_conditional_midpoint_protocol u m ((C.S x0).w d) → (C.S x0).base_valuation L = 1 →
        (C.S x0).base_valuation (X - lambda_squared_times_ratio E u θ η ((C.S x0).δ (d0 x0))) < Y → (C.S x0).w d (neg_u_ratio u 0 * neg_u_ratio u 1 * neg_u_ratio u 2 * L ^ 4) =
          (C.S x0).w d (neg_u_ratio (permute_fin4 m u) 0 * X ^ 4) / Y ^ 4 * (C.S x0).w d (neg_u_ratio u (permute_fin4 m id 3)) ^ 4 := fun d m X a b c => by
      rw [product_identity_under_m h.ne m, map_mul, map_mul, map_mul, map_mul, map_mul, a.quartic_mixed_bound h.ne (i := 1) (by decide),
        a.quartic_mixed_bound h.ne (i := 2) (by decide), map_pow, map_pow, map_pow, ← of_target _ d ((galois_topology_filter c).trans_eq b.symm), sc _ _ (weight_value_nonzero_at d),
        mul_one, mul_one, div_pow, mul_right_comm, mul_div_assoc]
    have char_coeff_map_range : (C.S x0).base_valuation L < 1 → (C.S x0).base_valuation (neg_u_ratio u 0 * neg_u_ratio u 1 * neg_u_ratio u 2 * L ^ 4) < 1 := fun a => by
      rw [map_mul, map_mul, map_mul, prob_ind_bounds, prob_ind_bounds, prob_ind_bounds, map_pow, one_mul, one_mul, one_mul]
      exact pow_lt_one₀ zero_le' a four_ne_zero
    have v : main_hypothesis_structure_valuation_geometric_conditions_3 E (C.S x0) u θ η (C.q x0) := h.polynomial_condition_for_vertex hz refinement_with_imaginary_part_condition 0
    obtain ⟨d, i, g23_has_valuation_one, product_le_exponential, card_le_two_pow_threshold⟩ := v.exit ((C.set_deriv_val_cond x0).imp fun _ a => ⟨a.1, a.2.1, fun g permuted_u_nonzero b d =>
        ⟨(a.2.2 g permuted_u_nonzero b d).1, (a.2.2 g permuted_u_nonzero b d).2.1, fun z => z.elim⟩⟩) (y := y⁻¹) (L := L)
      (show (C.S x0).base_valuation _ ≤ 1 by rwa [sc _ _ hy, div_le_one₀ covering_property_fast_growing_bounds_algebraic, h.two]) L1
      (by
        rw [hL, sc _ _ hy, sc _ _ hy, div_eq_one_iff_eq covering_property_fast_growing_bounds_algebraic.ne', div_eq_one_iff_eq covering_property_fast_growing_bounds_algebraic.ne', h.two, hY]
        exact (max_choice _ _).imp Eq.symm Eq.symm)
      (fun d => galois_topology_filter (la x0 refinement_with_imaginary_part_condition d 0).1) (fun d a => by
        have a' : ∀ i, (C.S x0).w d (u i) = (C.S x0).w d (u 3) := fun i => by
          have := a i
          rwa [neg_u_ratio, map_div₀, Valuation.map_neg, div_eq_one_iff_eq (valuation_pos_nonzero _ (h.ne 3)).ne'] at this
        have un : all_valuations_equal u (W C ⟨x0, d⟩) := fun i => valuation_min_char_fin4.2 fun j => ((a' j).trans (a' i).symm).le
        refine ⟨L1.lt_or_eq.elim (fun c => (weight_lt_of_val_zero_lt _ d one_valuation_int_part_algebraic_laws c).le) fun c => ?_, ?_⟩
        · rw [← of_target _ d ((galois_topology_filter (la x0 refinement_with_imaginary_part_condition d 0).1).trans_eq c.symm), sc _ _ (weight_value_nonzero_at d), div_le_one₀ covering_property_fast_growing_bounds_algebraic]; exact continuous_linear_map_pi_proj _ un
        · rw [sc _ _ (weight_value_nonzero_at d), div_le_one₀ covering_property_fast_growing_bounds_algebraic]; exact valuation_module 0 N.distinguished_transfer_to_edges (fun _ z => z.all_equal_implies_nondegenerate 0) _ un)
      fun d => by
        rcases L1.lt_or_eq with c | c
        · exact ⟨3, by
            rw [← map_pow]; exact (complex_structure_derivation_valuation_complex.valuation_order_respects_height _ d ((char_coeff_map_range c).trans_eq (by rw [map_pow, prob_ind_bounds, one_pow]))).le⟩
        rcases equal_or_strict_dom ((C.S x0).w d) u with a | ⟨m, a⟩
        · refine ⟨_, (val d 0 (a.all_equal_implies_nondegenerate 0) c (la x0 refinement_with_imaginary_part_condition d 0).1).trans_le (mul_le_of_le_one_left' ?_)⟩
          rw [div_le_one₀ (pow_pos covering_property_fast_growing_bounds_algebraic 4), map_mul, a.permuted_u_nonzero h.ne, one_mul, map_pow]
          exact pow_le_pow_left' (continuous_linear_map_pi_proj ⟨x0, d⟩ a) 4
        · exact ⟨_, (val d m (N.implies_E ⟨x0, d⟩ m a) c (la x0 refinement_with_imaginary_part_condition d m).2.1).trans_le
            (mul_le_of_le_one_left' ((div_le_one₀ (pow_pos covering_property_fast_growing_bounds_algebraic 4)).2 (root_threshold m ⟨x0, d⟩ a)))⟩
    rw [neg_u_ratio, map_div₀, Valuation.map_neg, div_lt_one₀ (valuation_pos_nonzero _ (h.ne 3))] at g23_has_valuation_one
    have a : cost_structure u i (W C ⟨x0, d⟩) := g23_has_valuation_one.trans_le (max_valuation_upper_bound _ _ _)
    rw [val d i (N.implies_E _ i a) (L1.lt_or_eq.resolve_left fun c => card_le_two_pow_threshold.not_gt (weight_lt_of_val_zero_lt _ d one_valuation_int_part_algebraic_laws (char_coeff_map_range c)))
      (la x0 refinement_with_imaginary_part_condition d i).2.1] at card_le_two_pow_threshold
    exact ⟨⟨x0, d⟩, i, a, le_antisymm (root_threshold i _ a) ((one_le_div₀ (pow_pos covering_property_fast_growing_bounds_algebraic 4)).1
      (card_le_two_pow_threshold.trans (mul_le_of_le_one_right' (pow_le_one' (product_le_exponential _) 4))))⟩
  have R := (N.valuation_transfer_to_edges m).top (fun δ => neg_u_ratio (permute_fin4 m u) 0 * expression_valuation_geometric_conditions_5 E (permute_fin4 m u) (permute_fin4 m θ) (permute_fin4 m η) δ ^ 4) val_int_pow_zero (fun e => h.membership_in_edge_valuation_dichotomy e m (by simp [candidate_list])) (discriminant_coeff m) (root_threshold m)
  have h_cubic_analytic_bound : ∀ {e v z n}, valuation_data_structure_valuation_geometric_conditions E u θ η C m e v z n → cost_structure u m (W C e) ∧ W C e (neg_u_ratio (permute_fin4 m u) 0 * expression_valuation_geometric_conditions_5 E (permute_fin4 m u) (permute_fin4 m θ) (permute_fin4 m η) (frobenius_lift_quotient_rule C e) ^ 4) = Y ^ 4 →
      n = 0 ∨ n = 8 := fun c a => (Classical.em _).imp_right fun n0 => (h.valuation_subring_and_power_bound hz c (N.implies_E _ m a.1)).2.2 n0
    (h.valuation_of_f_equals_one c (by simp [candidate_list]) (pow_pos covering_property_fast_growing_bounds_algebraic 4).ne' val_int_pow_zero a.2)
  have permuted_u_nonzero : ∀ e, cost_structure u m (W C e) → W C e (neg_u_ratio (permute_fin4 m u) 0) < 1 := fun e a => ((N.implies_E e m a).permuted_u_nonzero h.ne).2.2 a
  have subtype_mem_t := R.lower_tail_sup (fun _ => neg_u_ratio (permute_fin4 m u) 0 * difference_of_coordinate_projections E (permute_fin4 m u) 0 3 ^ 8) one_ne_zero one_valuation_int_part_algebraic_laws (fun e => h.membership_in_edge_valuation_dichotomy e m (by simp [candidate_list]))
    (fun _ _ _ _ _ a => T_r_determine_point (zero_lt_one.trans_le a)) (fun e a b => by
      rw [map_mul, map_pow, h.W_C_e_of_cross_index_eq_one e (by decide) ((product_space_construction (h.one_satisfies_edge_valuation_dichotomy (N.constant_color_count a) m)).2 0 (by decide)).1, one_pow, mul_one]
      exact permuted_u_nonzero e b.1)
    fun e a => h.fin (N.implies_E e m a.1) (h.membership_in_edge_valuation_dichotomy e m (by simp [candidate_list])) (fun R r g _ => (r.higher_power_membership g).2.2.2.2.2.1) fun v z n c => by
      simpa [c.reg.tofour_element_configuration.eval_of_permuted_equals_coefficient] using valuation_bound_on_polynomial_power c.pl c.ht c.reg.lifted_point_value (c.reg.tofour_element_configuration.permuted_u_nonzero 0) c.hm (one_mem _) (zero_mem _)
        ((h_cubic_analytic_bound c a).imp_right Eq.ge)
  have h_vanishing_cardinality := R.lower_tail_sup (fun δ => neg_u_ratio (permute_fin4 m u) 0 * majorant_and_smoothness E (permute_fin4 m u) δ ^ 8) (pow_pos h.t_pos 8).ne' (h.tod 8) (fun e => h.membership_in_edge_valuation_dichotomy e m (by simp [candidate_list]))
    (fun x nb d d' a b => by
      have o := (N.implies_E _ m a.1).up
      obtain ⟨z, p⟩ := h.scaled_base_point o
      refine valuation_binomial_inequality _ (lt_of_lt_of_le ?_ b)
      rw [map_mul, map_pow]
      refine (mul_le_mul' le_rfl (pow_le_pow_left' (h.shift_label hz o p d d').2.2.2 8)).trans_lt ?_
      rw [mul_pow, mul_left_comm]
      refine mul_lt_of_lt_one_right (pow_pos h.t_pos 8) ?_
      rcases max_choice 1 ((C.S x).base_valuation (difference_of_coordinate_projections E (permute_fin4 m u) 0 3)) with c | c <;> rw [c]
      · rw [one_pow, mul_one]; exact (o.permuted_u_nonzero h.ne).2.2 (N.no_distinguished_dir_valuation nb a.1)
      · rw [← map_pow, ← map_mul]; exact canonical_valuation_bound _ d one_valuation_int_part_algebraic_laws fun d' => subtype_mem_t ⟨x, d'⟩ (R.inner x nb d d' a))
    (fun e a b => by
      rw [map_mul, map_pow]
      exact (mul_le_mul' le_rfl (pow_le_pow_left' (((h.polynomial_condition_for_vertex hz a m).delta_symbol_half e.2).trans_eq (h.level_weight e)) 8)).trans_lt
        (mul_lt_of_lt_one_left (pow_pos h.t_pos 8) (permuted_u_nonzero e b.1)))
    fun e a => h.fin (N.implies_E e m a.1) (h.membership_in_edge_valuation_dichotomy e m (by simp [candidate_list])) (fun R r g _ => (r.higher_power_membership g).2.2.2.2.2.2) fun v z n c => by
      have := valuation_bound_on_polynomial_power c.pl c.ht c.reg.lifted_point_value (c.reg.tofour_element_configuration.permuted_u_nonzero 0) c.hm (neg_mem (c.reg.all 1 (by decide)).2.2.2)
        (mul_mem (h.valuation_subring_and_power_bound hz c (N.implies_E e m a.1)).1 (c.reg.all 1 (by decide)).1) ((h_cubic_analytic_bound c a).imp_right Eq.ge)
      rw [c.reg.tofour_element_configuration.eval_of_permuted_equals_coefficient] at this
      exact (congrArg v (by rw [majorant_and_smoothness]; ring)).trans_le this
  have t1 := fun e => h.tm e m 1 (by simp [candidate_list]) (neg_u_ratio (permute_fin4 m u) 0) (by simp [candidate_list])
  have fin := R.le (fun _ => 1 / neg_u_ratio (permute_fin4 m u) 0) one_ne_zero one_valuation_int_part_algebraic_laws t1 (fun _ _ _ _ _ => T_r_determine_point)
    (fun e a _ => by rw [map_div₀, (N.constant_color_count a).permuted_u_nonzero h.ne, map_one, div_one])
    (fun e a => h.fin (N.implies_E e m a.1) (t1 e) (fun R _ g _ => by rw [one_div]; exact g.2) fun v z n c => by
      have o := N.implies_E e m a.1
      rcases h_cubic_analytic_bound c a with rfl | rfl
      · rw [map_div₀, log_zero_implies_valuation_one c.pl (c.reg.tofour_element_configuration.permuted_u_nonzero 0) c.hm, map_one, div_one]
      refine ((last_active_index c.pl c.ht c.reg c.hd c.hm (fun x hx y hy b => ?_)
        (h.valuation_of_f_equals_one c (by simp [candidate_list]) one_ne_zero one_valuation_int_part_algebraic_laws (h.weight_of_special_elements_equals_one hz o).1) (h.valuation_of_f_equals_one c (by simp [candidate_list]) one_ne_zero one_valuation_int_part_algebraic_laws (h.weight_of_special_elements_equals_one hz o).2)
        (h.valuation_of_f_equals_one c (by simp [candidate_list]) (pow_pos covering_property_fast_growing_bounds_algebraic 4).ne' val_int_pow_zero a.2) ((h.level_weight e).trans_lt h.t_lt_one) (h.weight_of_special_elements_equals_one hz o).1 (h.weight_of_special_elements_equals_one hz o).2
        ((h.level_weight e).trans_le norm_via_algebra_map) ?_ (valuation_module m (N.valuation_transfer_to_edges m) (fun e => N.implies_E e m) e a.1) (by rw [h.level_weight]; exact h_vanishing_cardinality e a)).ne a.2).elim
      · rcases eq_or_ne y 0 with rfl | residual_vector
        · rw [map_zero] at b ⊢; exact valuation_pos_nonzero _ (v.ne_zero_iff.1 b.ne')
        · refine lt_of_not_ge fun k => b.not_ge ?_
          have := (c.tm _ (h.tm e m x hx y hy)).2 (by rwa [map_div₀, div_le_one₀ (valuation_pos_nonzero _ residual_vector)])
          rwa [map_div₀, div_le_one₀ (valuation_pos_nonzero _ residual_vector)] at this
      · have := hw e m a.1
        rw [map_mul, indicator_pair_gaussian_flat_zeta_2, map_div₀, map_mul, map_pow, o.quartic_mixed_bound h.ne (i := 1) (by decide), o.quartic_mixed_bound h.ne (i := 2) (by decide),
          mul_one, one_pow, div_one, ← map_mul] at this
        rwa [h.level_weight]) e0 ⟨s0, drop_first_var_aeval⟩
  rw [map_div₀, map_one, div_le_one₀ (valuation_pos_nonzero _ ((h.dt.permute_fin4 m).permuted_u_nonzero 0))] at fin
  exact fin.not_gt (permuted_u_nonzero e0 s0)
omit hz in
theorem valuation_component_zero_or_eight {e : residue_ball_data C} {v : Valuation F Γ} (b : valuation_admissibility_condition (C.S e.1) (C.q e.1 e.2) (bounded_degree_condition_witness_weighted_valuation C e) e.2 v) (i : Fin 4) :
    to_fin_conversion v u i = 0 ∨ to_fin_conversion v u i = 8 := by
  by_cases a : cost_structure u i (W C e)
  · obtain ⟨z, n, c⟩ := h.exists_z_n_satisfying_condition (h.implies_E e i a) b
    have := h.step_at.resolve_left (fun k => h.contradiction_from_weight_bound k.2 k.1) e i a v z n c
    rw [c.ord]; omega
  · left
    rw [to_fin_conversion, min_index_valuation_eq h.ne (fun i j => (b.2.2.2.2 _ (h.alg_closed_sqrt e i j)).2) (le_antisymm (max_valuation_upper_bound _ _ _) (not_lt.1 a)), sub_self]
end extended_structure_prop_valuation_geometric_conditions

end bounded_height_framework.valuation_geometric_conditions
