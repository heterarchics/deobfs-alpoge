import Proofs.valuation_dichotomy

namespace bounded_height_framework.valuation_dichotomy_main
open bounded_height_framework.derivation_valuation_complex Classical

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

noncomputable def descent_tuple_construction (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) : F :=
  if with_gamma_self_bound w v then (if w (derivative_ratio_valuation_dichotomy_main D (v 0 / v 1)) < w (derivative_ratio_valuation_dichotomy_main D (v 0 / v 3)) then (v 3 / v 1) ^ 2 * pp_element D v 2 3 1
    else (pp_element D v 1 3 3)⁻¹ * pp_element D v 0 1 3 ^ 2) else pp_element D v 2 3 1

theorem sub_equiv_inductive.derivation_ratio_identities {v : Fin 4 → F} (s : sub_equiv_inductive D v) : derivative_ratio_valuation_dichotomy_main D (v 0 / v 1) = derivative_ratio_valuation_dichotomy_main D (v 0 / v 3) - derivative_ratio_valuation_dichotomy_main D (v 1 / v 3) ∧
    v 0 * derivative_ratio_valuation_dichotomy_main D (v 0 / v 3) + v 1 * derivative_ratio_valuation_dichotomy_main D (v 1 / v 3) + v 2 * derivative_ratio_valuation_dichotomy_main D (v 2 / v 3) = 0 := by
  have h := congrArg D s.all_four_holds
  simp only [map_add, map_zero] at h
  simp only [valuation_quotient_rule_pairing_valuation_bounds (s.ne _) (s.ne _)]
  refine ⟨by ring, ?_⟩
  have := s.ne 0; have := s.ne 1; have := s.ne 2; have := s.ne 3
  field_simp
  linear_combination v 3 * h - D (v 3) * s.all_four_holds

theorem rank_mono_x {a b : Γ} (ha : a ≠ 0) (h : a ≤ b) : log_cubed_bound a ≤ log_cubed_bound b :=
  ((lex_order_le_iff_lex_order_valuation_injectivity ha fun z => ha (by simpa [z] using h)).1 h).elim le_of_lt fun c => c.1.le

theorem algebraic_expression_for_z {a b c x y z : F} (hb : b ≠ 0) (hc : c ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) (h : a * x + b * y + c * z = 0) :
    z = -(b * y * (1 - -(a * x ^ 7) / (b * y ^ 7) * (1 - (x - y) / x) ^ 6)) / c := by
  have e : 1 - (x - y) / x = y / x := by field_simp; ring
  have f : b * y * (1 - -(a * x ^ 7) / (b * y ^ 7) * (y / x) ^ 6) = b * y + a * x := by field_simp; ring
  rw [e, f, eq_div_iff hc]; linear_combination h

theorem field_fraction_identity {a b c d x y t T : F} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0)
    (ht : t ≠ 0) : (d / b) ^ 2 * (b⁻¹ ^ 2 * (c * (d * (-(b * y * T) / c) ^ 7))) =
    -((d⁻¹ ^ 2 * (b * (d * y ^ 7)))⁻¹ * (d⁻¹ ^ 2 * (a * (b * t ^ 7))) ^ 2 * (T / (t / x) ^ 2) ^ 7) *
      ((d / c) ^ 6 / (-(a * x ^ 7) / (b * y ^ 7)) ^ 2) := by
  first | (field_simp; done) | (field_simp; ring)

theorem main_result_conjunction_implies_opaque : conjunction_implies_opaque_result_def := by
  rintro hA hB' hC hD ⟨hL, -, -, -, -, -, -, -, -, hE⟩ K F _ _ _ _ _ D u s f B hB C σ x0 ⟨-, ty⟩ m -
  have sub : ∀ δ q, closure_set D δ u ⊆ permuted_extended_span_set D δ q u := fun δ q => (hE K F D u s 1 1 δ q).2.1
  have bs : ∀ x, ∃ t, alg_indep_data_algebraic_independence_bounding (C.S x) t := fun x => have ⟨t, h, _⟩ := C.set_deriv_val_cond x; ⟨t, h⟩
  have hq : ∀ x, ∃ q, q_add_mul_structure (C.S x).base_valuation (C.S x).δ0 q := fun x =>
    have ⟨t, h⟩ := bs x; hL.1.1 K F D u s _ _ t (S_valuations_of_two_are_unit _).1 (C.S x).alpha_idempotent_on_projection h.1
  choose q0 hq using hq
  have product_cardinality_term := s.bounded_equiv σ
  have cross_term_matrix := fun x d => hL.2.1 K F D u s _ _ _ ((S_valuations_of_two_are_unit (C.S x)).2 d) ((C.S x).ap d) (C.frob x d)
  have reflection_fixes_v := fun x d k => type_index_characterization hL hE s _ (bs x) (hq x) (C.frob x) (ty x) d (σ k)
  have galois_stability_and_eigenvalue_rigidity := fun x d => case_split_valuation_conditions hA hB' hC hD hL product_cardinality_term ((S_valuations_of_two_are_unit (C.S x)).2 d) ((C.S x).ap d) (C.frob x d) fun k => by
    rw [perm_invariance_of_valuation_dichotomy_main σ ((cross_term_matrix x d).2.1 σ), (reflection_fixes_v x d k).2]; simp
  have ackermann_13 := fun x => case_split_valuation_conditions hA hB' hC hD hL product_cardinality_term (S_valuations_of_two_are_unit (C.S x)).1 (C.S x).alpha_idempotent_on_projection (hq x) fun k => by
    rw [perm_invariance_of_valuation_dichotomy_main σ ((hL.2.1 K F D u s _ _ _ (S_valuations_of_two_are_unit _).1 (C.S x).alpha_idempotent_on_projection (hq x)).2.1 σ),
      (reflection_fixes_v x (C.star_nonempty_dirs s hB x).some k).1]; simp
  have p_is_nonunit := fun w => perm_invariance_of w u σ
  have shift_odd_indexed_linear_map := edge_or_valuation_bound_valuation_dichotomy_main s.ne f hB C sub
  have mu := fun δ a => mem_of_list_in_construction one_pos (mem_derivation_set D δ u (σ a))
  have deg_lex_monomial_order := fun δ a b => mem_of_list_in_construction one_pos (ratio_in_span_of_derivatives (D := D) δ u (σ a) (σ b))
  have membership_predicate_from_set_family := fun δ a b c => pp_element_in_level_set (D := D) δ s.ne (σ a) (σ b) (σ c)
  have nm := fun i => not_special_when_uniform s.ne (C.S x0) (i := σ i)
  have triple_y_one_one_y_inv := fun i j => C.full _ (hB (.inl ⟨σ i, rfl⟩)) _ (hB (.inl ⟨σ j, rfl⟩))
  set v := u ∘ σ
  obtain ⟨one_le_I1, three_le_two_pow_I1⟩ := product_cardinality_term.derivation_ratio_identities
  have v0 := product_cardinality_term.ne 0; have v1 := product_cardinality_term.ne 1; have v2 := product_cardinality_term.ne 2; have v3 := product_cardinality_term.ne 3
  have analytic_family_q_expansion : ¬ with_gamma_self_bound (C.S x0).base_valuation v := fun o => nm 3 (fun d =>
    (with_gamma_self_bound.stdBasis_x product_cardinality_term ⟨complex_structure_derivation_valuation_complex.valuation_order_respects_height _ d o.1, complex_structure_derivation_valuation_complex.valuation_order_respects_height _ d o.2⟩).2.trans (p_is_nonunit _)) m
  obtain ⟨d0, valuation_int_zero⟩ : ∃ d, with_gamma_self_bound ((C.S x0).w d) v := by
    by_contra c; exact nm 1 (fun d => ((galois_stability_and_eigenvalue_rigidity x0 d).2 fun o => c ⟨d, o⟩).2.1.trans (p_is_nonunit _)) m
  have ne : pp_element D v 0 1 3 ≠ 0 ∧ pp_element D v 1 3 3 ≠ 0 := by
    have := ((galois_stability_and_eigenvalue_rigidity x0 d0).1 valuation_int_zero).1
    rw [(cross_term_matrix x0 d0).2.1] at this
    constructor <;> intro z <;> exact (cross_term_matrix x0 d0).1 (by rw [← this, z]; simp)
  have h_u0_u1_ne_zero : derivative_ratio_valuation_dichotomy_main D (v 0 / v 1) ≠ 0 := fun z => ne.1 (by simp [pp_element, z])
  have h_cubic_bound_5 : derivative_ratio_valuation_dichotomy_main D (v 1 / v 3) ≠ 0 := fun z => ne.2 (by simp [pp_element, z])
  have p0_ne_p3 : derivative_ratio_valuation_dichotomy_main D (v 0 / v 3) ≠ 0 := fun z => ne.2 (by simpa [pp_element, z] using (((galois_stability_and_eigenvalue_rigidity x0 d0).1 valuation_int_zero).2).symm)
  have quartic_expression : ∀ x d, with_gamma_self_bound ((C.S x).w d) v → (C.S x).w d (-(v 0 * derivative_ratio_valuation_dichotomy_main D (v 0 / v 3) ^ 7) / (v 1 * derivative_ratio_valuation_dichotomy_main D (v 1 / v 3) ^ 7)) = 1 :=
    fun x d o => by
      rw [show -(v 0 * derivative_ratio_valuation_dichotomy_main D (v 0 / v 3) ^ 7) / (v 1 * derivative_ratio_valuation_dichotomy_main D (v 1 / v 3) ^ 7) = -(pp_element D v 0 3 3 / pp_element D v 1 3 3) by
        unfold pp_element; field_simp, Valuation.map_neg, map_div₀, ((galois_stability_and_eigenvalue_rigidity x d).1 o).2, div_self (by simpa using ne.2)]
  have u_sum_ne_zero : pp_element D v 2 3 1 ≠ 0 := by
    intro z
    have z : derivative_ratio_valuation_dichotomy_main D (v 2 / v 3) = 0 := by simpa [pp_element, v1, v2, v3] using z
    obtain ⟨x, d, lt⟩ := triple_y_one_one_y_inv 0 1 fun c => h_u0_u1_ne_zero (by rw [derivative_ratio_valuation_dichotomy_main]; exact div_eq_zero_iff.2 (.inl c))
    by_cases o : with_gamma_self_bound ((C.S x).w d) v
    · have := quartic_expression x d o
      rw [show derivative_ratio_valuation_dichotomy_main D (v 0 / v 3) = -(v 1 * derivative_ratio_valuation_dichotomy_main D (v 1 / v 3)) / v 0 by field_simp; linear_combination three_le_two_pow_I1 - v 2 * z,
        show -(v 0 * (-(v 1 * derivative_ratio_valuation_dichotomy_main D (v 1 / v 3)) / v 0) ^ 7) / (v 1 * derivative_ratio_valuation_dichotomy_main D (v 1 / v 3) ^ 7) = (v 1 / v 0) ^ 6 by
          field_simp, map_pow, pow_eq_one_iff_of_nonneg zero_le' (by norm_num), map_div₀,
        div_eq_one_iff_eq (by simpa)] at this
      exact lt.ne' this
    · exact lt.ne (((galois_stability_and_eigenvalue_rigidity x d).2 o).1.trans ((galois_stability_and_eigenvalue_rigidity x d).2 o).2.1.symm)
  have z0 : ∀ w, descent_tuple_construction D w v ≠ 0 := fun w => by unfold descent_tuple_construction; split_ifs <;> simp [*]
  have dom : ∀ x d, log_cubed_bound ((C.S x).w d (descent_tuple_construction D ((C.S x).w d) v)) = log_cubed_bound ((C.S x).w d (descent_tuple_construction D (C.S x).base_valuation v)) ∧
      (C.S x).w d (descent_tuple_construction D (C.S x).base_valuation v) ≤ (C.S x).w d (descent_tuple_construction D ((C.S x).w d) v) ∧ (¬ with_gamma_self_bound (C.S x).base_valuation v → with_gamma_self_bound ((C.S x).w d) v →
      (C.S x).w d (descent_tuple_construction D (C.S x).base_valuation v) < (C.S x).w d (descent_tuple_construction D ((C.S x).w d) v)) := by
    intro x d
    by_cases o : with_gamma_self_bound (C.S x).base_valuation v
    · have valuation_int_part : ∀ d, with_gamma_self_bound ((C.S x).w d) v := fun d => ⟨complex_structure_derivation_valuation_complex.valuation_order_respects_height (C.S x) d o.1, complex_structure_derivation_valuation_complex.valuation_order_respects_height (C.S x) d o.2⟩
      simp only [descent_tuple_construction, o, valuation_int_part d, if_true, not_true, false_imp_iff, and_true]
      split_ifs with r sum_three_permuted_u_equals_one sum_three_permuted_u_equals_one
      · exact ⟨rfl, le_rfl⟩
      · have monomial_weight : ∀ w : Valuation F Γ, w (derivative_ratio_valuation_dichotomy_main D (v 0 / v 1) / derivative_ratio_valuation_dichotomy_main D (v 0 / v 3)) < 1 ↔ w (derivative_ratio_valuation_dichotomy_main D (v 0 / v 1)) < w (derivative_ratio_valuation_dichotomy_main D (v 0 / v 3)) :=
          fun w => by rw [map_div₀, div_lt_one₀ (zero_lt_iff.2 (by simpa))]
        obtain ⟨e0, -, t1, t2⟩ := valuation_bound_for_eta (C.S x) d (fun d => quartic_expression x d (valuation_int_part d)) ((monomial_weight _).2 r) fun c => sum_three_permuted_u_equals_one ((monomial_weight _).1 c)
        have e1 := quartic_expression x d (valuation_int_part d)
        generalize hη : derivative_ratio_valuation_dichotomy_main D (v 0 / v 1) / derivative_ratio_valuation_dichotomy_main D (v 0 / v 3) = η at e0 t1 t2
        generalize he : -(v 0 * derivative_ratio_valuation_dichotomy_main D (v 0 / v 3) ^ 7) / (v 1 * derivative_ratio_valuation_dichotomy_main D (v 1 / v 3) ^ 7) = e at t1 t2 e1
        generalize hT : 1 - e * (1 - η) ^ 6 = T at t1 t2
        have h23 : derivative_ratio_valuation_dichotomy_main D (v 2 / v 3) = -(v 1 * derivative_ratio_valuation_dichotomy_main D (v 1 / v 3) * T) / v 2 := by
          rw [← hT, ← hη, ← he, one_le_I1]; exact algebraic_expression_for_z v1 v2 p0_ne_p3 h_cubic_bound_5 three_le_two_pow_I1
        have id : (v 3 / v 1) ^ 2 * pp_element D v 2 3 1 = -((pp_element D v 1 3 3)⁻¹ * pp_element D v 0 1 3 ^ 2 * (T / η ^ 2) ^ 7) *
            ((v 3 / v 2) ^ 6 / e ^ 2) := by
          unfold pp_element; rw [h23, ← hη, ← he]; exact field_fraction_identity v0 v1 v2 v3 p0_ne_p3 h_cubic_bound_5 h_u0_u1_ne_zero
        have eta_pos : (C.S x).w d η ^ 2 ≠ 0 := pow_ne_zero _ ((Valuation.ne_zero_iff _).2 (hη ▸ div_ne_zero h_u0_u1_ne_zero p0_ne_p3))
        have log_cubed_zero_2 : log_cubed_bound ((C.S x).w d η ^ 2) = 0 := by rw [← map_pow, (C.S x).size, map_pow, e0, one_pow, log_cubed_bound_at_one_is_zero_valuation_residue_and_edge_descent]
        have parameter_y_at_least_one : 1 ≤ (C.S x).w d (T / η ^ 2) := by rw [map_div₀, map_pow, one_le_div₀ (zero_lt_iff.2 eta_pos)]; exact t1
        have residual_vector : (C.S x).w d (T / η ^ 2) ≠ 0 := (zero_lt_one.trans_le parameter_y_at_least_one).ne'
        have ly : log_cubed_bound ((C.S x).w d (T / η ^ 2)) = 0 := by
          have a := first_component_multiplicative residual_vector eta_pos
          rw [show (C.S x).w d (T / η ^ 2) * (C.S x).w d η ^ 2 = (C.S x).w d T by
            rw [map_div₀, map_pow, div_mul_cancel₀ _ eta_pos], log_cubed_zero_2] at a
          have b := rank_mono_x eta_pos t1
          have c := rank_mono_x ((zero_lt_iff.2 eta_pos).trans_le t1).ne' t2
          rw [log_cubed_bound_at_one_is_zero_valuation_residue_and_edge_descent] at c; linarith
        have product_le_c_m_sq_both_le_m : (C.S x).w d ((v 3 / v 2) ^ 6 / e ^ 2) = 1 := by
          rw [map_div₀, map_pow, map_pow, e1, map_div₀, ((valuation_int_part d).stdBasis_x product_cardinality_term).1, div_self (by simpa)]; simp
        have product_le_c_m_sq_one_le_cm : (C.S x).w d ((v 3 / v 1) ^ 2 * pp_element D v 2 3 1) =
            (C.S x).w d ((pp_element D v 1 3 3)⁻¹ * pp_element D v 0 1 3 ^ 2) * (C.S x).w d (T / η ^ 2) ^ 7 := by
          rw [id, map_mul, product_le_c_m_sq_both_le_m, mul_one, Valuation.map_neg, map_mul, map_pow]
        rw [product_le_c_m_sq_one_le_cm]
        exact ⟨by rw [first_component_multiplicative (by simp [ne]) (pow_ne_zero _ residual_vector), valuation_pow_gamma_ordered_group_construction residual_vector, ly]; simp,
          le_mul_of_one_le_right' (one_le_pow₀ parameter_y_at_least_one)⟩
      · exact absurd (complex_structure_derivation_valuation_complex.valuation_order_respects_height (C.S x) d sum_three_permuted_u_equals_one) r
      · exact ⟨rfl, le_rfl⟩
    · by_cases valuation_int_part : with_gamma_self_bound ((C.S x).w d) v
      swap
      · simp [descent_tuple_construction, o, valuation_int_part]
      obtain ⟨primrec_snd_unpair, witt_vector_generator_root_height_bounds_3_2⟩ := valuation_int_part.stdBasis_x product_cardinality_term
      have weight_vector_root_height_bounds_3_3 : (C.S x).base_valuation (v 3) = norm_sup (C.S x).base_valuation v := valuation_min_char_fin4.2 fun j => complex_structure_derivation_valuation_complex.valuation_min_monotone (C.S x) d (valuation_min_char_fin4.1 witt_vector_generator_root_height_bounds_3_2 j)
      have between_points_inequality : (C.S x).base_valuation (v 2) = norm_sup (C.S x).base_valuation v := valuation_min_char_fin4.2 fun j => complex_structure_derivation_valuation_complex.valuation_min_monotone (C.S x) d (valuation_min_char_fin4.1 (primrec_snd_unpair.trans witt_vector_generator_root_height_bounds_3_2) j)
      obtain ⟨-, period_matrix_col0, r⟩ := (ackermann_13 x).2 o
      simp only [descent_tuple_construction, o, valuation_int_part, complex_structure_derivation_valuation_complex.valuation_order_respects_height (C.S x) d (r between_points_inequality weight_vector_root_height_bounds_3_3), if_true, if_false]
      have lt : (C.S x).w d (pp_element D v 2 3 1) < (C.S x).w d ((v 3 / v 1) ^ 2 * pp_element D v 2 3 1) := by
        rw [map_mul, map_pow, map_div₀]
        exact lt_mul_of_one_lt_left (zero_lt_iff.2 (by simpa))
          (one_lt_pow₀ ((one_lt_div₀ (zero_lt_iff.2 (by simpa))).2 valuation_int_part.2) (by norm_num))
      refine ⟨?_, lt.le, fun _ _ => lt⟩
      rw [(C.S x).size, (C.S x).size, map_mul, map_pow, map_div₀, weight_vector_root_height_bounds_3_3.trans period_matrix_col0.symm, div_self (by simpa), one_pow, one_mul]
  have approx_disturbance_bound : ∀ x d, valuation_int_part ((C.S x).w d (descent_tuple_construction D ((C.S x).w d) v)) ≤ valuation_int_part ((C.S x).w d (descent_tuple_construction D (C.S x).base_valuation v)) := fun x d =>
    (((lex_order_le_iff_lex_order_valuation_injectivity (by simp [z0]) (by simp [z0])).1 (dom x d).2.1).resolve_left (dom x d).1.not_gt).2
  have flat : ∀ x, (∀ d, 0 ≤ valuation_int_part ((C.S x).w d (descent_tuple_construction D ((C.S x).w d) v))) → ∀ d, valuation_int_part ((C.S x).w d (descent_tuple_construction D (C.S x).base_valuation v)) = 0 :=
    fun x h => nonneg_finsupp_sum_zero_implies_zero ((C.S x).fin _) (fun a => (h a).trans (approx_disturbance_bound x a)) ((C.S x).sum _).le
  obtain ⟨Y, -, h_deficiency, hY⟩ := C.max (fun e => (C.S e.1).w e.2 (descent_tuple_construction D ((C.S e.1).w e.2) v)) (fun _ => True)
    (fun _ _ _ _ => trivial) (fun x d _ _ => ⟨fun d' => ⟨by simp [z0], by
      rw [(dom x d).1, (dom x d').1, (C.S x).size, (C.S x).size]⟩,
      fun h d' => le_antisymm (flat x h d' ▸ approx_disturbance_bound x d') (h d')⟩)
    (fun e e' he n => by
      obtain ⟨-, -, l, -, t⟩ := C.edge e e' he
      have c : ∀ a b : F, a ∈ bounded_integer_span_derivation_valuation_complex 1 (test_list D ((C.S e.1).δ e.2) u) → b ∈ bounded_integer_span_derivation_valuation_complex 1 (test_list D ((C.S e.1).δ e.2) u) →
          ((C.S e'.1).w e'.2 a < (C.S e'.1).w e'.2 b ↔ (C.S e.1).w e.2 a < (C.S e.1).w e.2 b) := fun a b ha hb => by
        rw [← not_le, ← not_le, valuation_order_agreement_on_elements (fun g hg => (t g (sub _ _ hg)).2.2) (sublist_monotone (by norm_num) hb)
          (sublist_monotone (by norm_num) ha)]
      have z : descent_tuple_construction D ((C.S e'.1).w e'.2) v = descent_tuple_construction D ((C.S e.1).w e.2) v :=
        if_congr (and_congr (c _ _ (mu _ 0) (mu _ 3)) (c _ _ (mu _ 1) (mu _ 3)))
          (if_congr (c _ _ (deg_lex_monomial_order _ 0 1) (deg_lex_monomial_order _ 0 3)) rfl rfl) rfl
      rw [z]
      refine C.edge_valuation_difference_bound he (sub _ _ ?_) n
      unfold descent_tuple_construction
      split_ifs
      · exact sublist_monotone (by norm_num) (mem_mul_of_mem_levels (pow_ne_zero 2 (div_ne_zero v3 v1)) (membership_power_in_scaled_level 2 (quotient_in_span_set one_pos
          (mem_derivation_set D _ u (σ 3)) (mem_derivation_set D _ u (σ 1)) v1)) (membership_predicate_from_set_family _ 2 3 1))
      · exact sublist_monotone (by norm_num) (mem_mul_of_mem_levels (inv_ne_zero ne.2) (membership_closed_under_inverse (membership_predicate_from_set_family _ 1 3 3)) (membership_power_in_scaled_level 2 (membership_predicate_from_set_family _ 0 1 3)))
      · exact sublist_monotone (by norm_num) (membership_predicate_from_set_family _ 2 3 1))
    (fun ⟨x, d⟩ => (shift_odd_indexed_linear_map ⟨x, d⟩).imp_right fun ⟨h1, h2⟩ => by
      by_cases o : with_gamma_self_bound ((C.S x).w d) v
      swap
      · rw [descent_tuple_construction, if_neg o]; exact (h2 _ _ _ (((galois_stability_and_eigenvalue_rigidity x d).2 o).2.1.trans (p_is_nonunit _)) u_sum_ne_zero).1
      have degree_triple := (o.stdBasis_x product_cardinality_term).2.trans (p_is_nonunit _)
      have a := congrArg valuation_int_part ((galois_stability_and_eigenvalue_rigidity x d).1 o).1
      rw [(cross_term_matrix x d).2.1, show valuation_int_part (total_rank_sum D ((C.S x).w d) ((C.S x).δ d) u) = 0 from (ty x).1 d, residue_pow (by simp [ne]),
        second_component_multiplicative (by simp [ne]) (by simp [ne])] at a
      have b : 0 ≤ valuation_int_part ((C.S x).w d (pp_element D v 0 1 3)) ∧ _ ≤ valuation_int_part ((C.S x).w d (pp_element D v 0 1 3)) := h2 _ _ _ degree_triple ne.1
      have c : 0 ≤ valuation_int_part ((C.S x).w d (pp_element D v 1 3 3)) := (h2 _ _ _ degree_triple ne.2).1
      rw [descent_tuple_construction, if_pos o]
      split_ifs with r
      · have e1 := quartic_expression x d o
        have : (C.S x).w d (derivative_ratio_valuation_dichotomy_main D (v 1 / v 3)) = (C.S x).w d (derivative_ratio_valuation_dichotomy_main D (v 0 / v 3)) :=
          Valuation.map_eq_of_sub_lt _ (by rwa [Valuation.map_sub_swap, ← one_le_I1])
        rw [map_div₀, div_eq_one_iff_eq (by simp [v1, h_cubic_bound_5]), Valuation.map_neg, map_mul, map_mul, map_pow, map_pow, this] at e1
        have e2 : (C.S x).w d (u (σ 0)) = (C.S x).w d (u (σ 1)) := mul_right_cancel₀ (by simp [p0_ne_p3]) e1
        have norm_of_two_eq_half : pp_element D v 2 3 3 ≠ 0 := by simpa [pp_element, v1, v2, v3] using u_sum_ne_zero
        have g : 0 ≤ valuation_int_part ((C.S x).w d (pp_element D v 2 3 3)) := (h2 _ _ _ degree_triple norm_of_two_eq_half).1
        have k := h1 (σ 1)
        simp only [to_fin_conversion, e2, ← degree_triple] at b k
        rw [show (v 3 / v 1) ^ 2 * pp_element D v 2 3 1 = (v 3 / v 1) ^ 4 * pp_element D v 2 3 3 by unfold pp_element; field_simp, map_mul,
          second_component_multiplicative (by simp [v1, v3]) (by simpa), map_pow, residue_pow (by simp [v1, v3]), valuation_div_ordered_group_valuation v3 v1]
        change valuation_int_part ((C.S x).w d (v 1)) - valuation_int_part ((C.S x).w d (v 3)) = 0 ∨ 7 ≤ valuation_int_part ((C.S x).w d (v 1)) - valuation_int_part ((C.S x).w d (v 3)) at k
        change _ ∧ valuation_int_part ((C.S x).w d (v 1)) - valuation_int_part ((C.S x).w d (v 3)) + (valuation_int_part ((C.S x).w d (v 1)) - valuation_int_part ((C.S x).w d (v 3))) - 7 ≤ _ at b
        push_cast at a ⊢; omega
      · rw [← div_eq_inv_mul, valuation_div_ordered_group_valuation (pow_ne_zero _ ne.1) ne.2, map_pow, residue_pow (by simp [ne])]
        push_cast at a ⊢; omega)
    (e0 := ⟨x0, d0⟩) (by simp [z0]) trivial
  have all := fun d => (congrArg valuation_int_part (hY ⟨x0, d⟩)).trans h_deficiency
  have := (((lex_order_lt_iff_lex_order_valuation_injectivity (by simp [z0]) (by simp [z0])).1 ((dom x0 d0).2.2 analytic_family_q_expansion valuation_int_zero)).resolve_left (dom x0 d0).1.not_gt).2
  rw [flat x0 (fun d => (all d).ge) d0] at this
  exact this.ne (all d0)

end bounded_height_framework.valuation_dichotomy_main
