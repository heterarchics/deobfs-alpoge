import Proofs.valuation_tuple_dominance

noncomputable section
namespace bounded_height_framework.valuation_geometric_conditions
open Classical bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework bounded_height_framework.valuation_dichotomy_main

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D E : Derivation K F F} {u θ η : Fin 4 → F}
  {B : Set F} {T : (F → F) → (F → F) → Set F} {C : search_tree_structure D B T} {m : Fin 4} {t : Γ}
local notation "ι" => algebraMap K F
variable (C E u θ η t) in
structure extended_structure_prop_valuation_geometric_conditions : Prop extends key_hypotheses_bundle u C where
  dt : four_element_configuration E u θ η
  sc : ∃ c : K, c ≠ 0 ∧ E = c • D
  local_vector : valuation_divisibility_property_valuation_dichotomy_main K u fun _ e => e = 0 ∨ 7 ≤ e
  bs : ∀ m, u m ∈ B ∧ cross_diff_1_2 E (permute_fin4 m u) ∈ B
  residue_ball_center : ∀ i, (∃ c, θ i = ι c) ∧ ∃ c, η i = ι c
  tm : ∀ e m, ∀ x ∈ candidate_list E (permute_fin4 m u) (permute_fin4 m θ) (permute_fin4 m η) (frobenius_lift_quotient_rule C e), ∀ y ∈ candidate_list E (permute_fin4 m u) (permute_fin4 m θ) (permute_fin4 m η) (frobenius_lift_quotient_rule C e), x / y ∈ bounded_degree_condition_witness_weighted_valuation C e
  two : ∀ x, (C.S x).base_valuation 2 = t
  representation_data_extension : ∀ x i j, i ≠ j → (C.S x).base_valuation (θ i - θ j) = 1
  pp : ∀ x i j, (C.S x).base_valuation (u i) = norm_sup (C.S x).base_valuation u → (C.S x).base_valuation (u j) = norm_sup (C.S x).base_valuation u →
    (C.S x).base_valuation (difference_minus_theta_gap E u θ i j) ≤ (C.S x).base_valuation 2
  hs : ∀ x i j, ∃ (s : F) (k : K), ∀ d, s * s = θ i - θ j ∧ 2 * s * (C.S x).δ d s = η i - η j + 2 * ι k ∧
    ι k ∈ (C.S x).base_valuation.valuationSubring
  hH : ∀ x, all_valuations_equal u (C.S x).base_valuation → ∀ d i j k, i ≠ j → i ≠ k → j ≠ k →
    (C.S x).base_valuation (submodule_x E ((C.S x).δ d) (C.q x d) (-u i / u k) (-u j / u k)) < 1
variable (C E u θ η m) in
structure valuation_data_structure_valuation_geometric_conditions (e : residue_ball_data C) (v : Valuation F Γ) (z : F) (n : ℕ) : Prop where
  pl : theory_with_continuous_lub K v
  ht : valuation_int_part (v z) = 1
  reg : valuation_subring_closure_valuation_geometric_conditions E (permute_fin4 m u) (permute_fin4 m θ) (permute_fin4 m η) (frobenius_lift_quotient_rule C e) v.valuationSubring
  hd : ∀ g, v (frobenius_lift_quotient_rule C e g) ≤ v g
  hm : valuation_int_part (v (neg_u_ratio (permute_fin4 m u) 0)) = n
  or : n = 0 ∨ 7 ≤ n
  tm : ∀ g ∈ bounded_degree_condition_witness_weighted_valuation C e, valuation_int_part (W C e g) = valuation_int_part (v g) ∧ (W C e g ≤ 1 → v g ≤ 1)
  ok : valid_encoding_structure_conditional_midpoint_protocol u m v
  ord : to_fin_conversion v u m = n
namespace extended_structure_prop_valuation_geometric_conditions
variable (h : extended_structure_prop_valuation_geometric_conditions E u θ η C t)
include h
theorem membership_in_edge_valuation_dichotomy (e : residue_ball_data C) (m : Fin 4) {x : F} (hx : x ∈ candidate_list E (permute_fin4 m u) (permute_fin4 m θ) (permute_fin4 m η) (frobenius_lift_quotient_rule C e)) : x ∈ bounded_degree_condition_witness_weighted_valuation C e := by
  simpa using h.tm e m x hx 1 (by simp [candidate_list])
theorem case_analysis_map {σ : Type} [SetLike σ F] {O : σ} (a : ∀ c, ι c ∈ O) (m i : Fin 4) : permute_fin4 m θ i ∈ O ∧ permute_fin4 m η i ∈ O := by
  obtain ⟨⟨c, e⟩, c', e'⟩ := h.residue_ball_center (permute_fin4 m id i)
  rw [perm_commutes_with_indexing θ, perm_commutes_with_indexing η, e, e']
  exact ⟨a c, a c'⟩
theorem exists_z_n_satisfying_condition {e : residue_ball_data C} (a : valid_encoding_structure_conditional_midpoint_protocol u m (W C e)) {v : Valuation F Γ} (b : valuation_admissibility_condition (C.S e.1) (C.q e.1 e.2) (bounded_degree_condition_witness_weighted_valuation C e) e.2 v) :
    ∃ z n, valuation_data_structure_valuation_geometric_conditions E u θ η C m e v z n := by
  obtain ⟨g23_has_valuation_one, ⟨z, product_le_exponential⟩, card_le_two_pow_threshold, complex_expression_le_bound, bound_le_two_pow_threshold⟩ := b
  have ok : valid_encoding_structure_conditional_midpoint_protocol u m v := fun i hi => min_index_valuation_eq h.ne (fun i j => (bound_le_two_pow_threshold _ (h.alg_closed_sqrt e i j)).2) (a i hi)
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le ((valuation_le_one_iff_log_nonneg_valuation_geometric_conditions g23_has_valuation_one).1 (ok.permuted_u_nonzero h.ne).1)
  have o : to_fin_conversion v u m = n := by
    rw [← hn, valuation_dichotomy_main.to_fin_conversion, ← ok _ (cyclic_shift_nonzero_neq_zero (i := 3) (by decide)), ← valuation_div_ordered_group_valuation (h.ne _) (h.ne _), ok.neg_u_ratio, perm_sends_zero_to_m, map_div₀,
      ok _ (cyclic_shift_nonzero_neq_zero (i := 3) (by decide))]
  obtain ⟨c, -, hc⟩ := h.sc
  refine ⟨z, n, g23_has_valuation_one, product_le_exponential, ⟨h.dt.permute_fin4 m, fun g hg => ?_, fun g hg => (complex_expression_le_bound g).1.trans hg,
    fun i hi => ⟨(ok.quartic_mixed_bound h.ne hi).le, unit_valuation_inverse_in_subring (ok.quartic_mixed_bound h.ne hi)⟩, h.case_analysis_map (algebra_map_in_valuation_subring g23_has_valuation_one) m, by simpa using nat_inverse_in_valuation_subring g23_has_valuation_one 7⟩,
    fun g => (complex_expression_le_bound g).1, hn, ?_, bound_le_two_pow_threshold, ok, o⟩
  · rw [hc]; exact scaled_deriv_in_valuation_subring g23_has_valuation_one card_le_two_pow_threshold c g hg
  · have := h.local_vector v g23_has_valuation_one ⟨z, product_le_exponential⟩ m
    rw [o] at this
    omega
theorem fin {e : residue_ball_data C} (a : valid_encoding_structure_conditional_midpoint_protocol u m (W C e)) {f : F} (hf : f ∈ bounded_degree_condition_witness_weighted_valuation C e)
    (hR : ∀ R : Subalgebra K F, valuation_subring_closure_valuation_geometric_conditions E (permute_fin4 m u) (permute_fin4 m θ) (permute_fin4 m η) (frobenius_lift_quotient_rule C e) R → neg_u_ratio (permute_fin4 m u) 0 ∈ R ∧ (neg_u_ratio (permute_fin4 m u) 0)⁻¹ ∈ R → (cross_diff_1_2 E (permute_fin4 m u))⁻¹ ∈ R → f ∈ R)
    (boolean_component_weight : ∀ v z n, valuation_data_structure_valuation_geometric_conditions E u θ η C m e v z n → v f ≤ 1) : (∃ e', C.Edge e e') ∨ 0 ≤ valuation_int_part (W C e f) := by
  refine (C.kinds e.1 e.2).imp_right fun b => ?_
  rcases b with ⟨R, r1, r2⟩ | ⟨v, b⟩
  · have g : ∀ i, neg_u_ratio (permute_fin4 m u) i ∈ R ∧ (neg_u_ratio (permute_fin4 m u) i)⁻¹ ∈ R := fun i => by
      rw [neg_u_ratio, inv_div, div_neg, div_eq_mul_inv, div_eq_mul_inv, perm_commutes_with_indexing u m i, perm_commutes_with_indexing u m 3]
      exact ⟨mul_mem (neg_mem (r1 _ (h.bs _).1).1) (r1 _ (h.bs _).1).2,
        neg_mem (mul_mem (r1 _ (h.bs _).1).1 (r1 _ (h.bs _).1).2)⟩
    obtain ⟨c, -, hc⟩ := h.sc
    refine (r2 f (hR R ⟨h.dt.permute_fin4 m, fun g hg => ?_, fun g hg => (r2 g hg).2.1, fun i _ => g i,
      h.case_analysis_map R.algebraMap_mem m, ?_⟩ (g 0) (r1 _ (h.bs m).2).2)).2.2.2
    · rw [hc, Derivation.smul_apply]; exact R.smul_mem (r2 g hg).1 c
    · have := R.algebraMap_mem (7 : K)⁻¹
      rwa [map_inv₀, map_ofNat] at this
  · obtain ⟨z, n, c⟩ := h.exists_z_n_satisfying_condition a b
    rw [(c.tm f hf).1]; exact (valuation_le_one_iff_log_nonneg_valuation_geometric_conditions c.pl).1 (boolean_component_weight v z n c)
theorem s_x_pow_two_eq_t_pow_n (x : C.V) (n : ℕ) : (C.S x).base_valuation (2 ^ n) = t ^ n := by rw [map_pow, h.two]
theorem tod (n : ℕ) : valuation_int_part (t ^ n) = 0 := by rw [← h.s_x_pow_two_eq_t_pow_n C.root, (C.S _).valuation_int_zero]
theorem t_lt_one : t < 1 := (h.two C.root).symm.trans_lt valuation_derivation_core.two_has_norm_lt_one
theorem level_weight (e : residue_ball_data C) : W C e 2 = t := by
  have := weight_eq_on_algebra_map _ e.2 2
  rwa [map_ofNat, h.two] at this
theorem conditional_select {x : C.V} (a : valid_encoding_structure_conditional_midpoint_protocol u m (C.S x).base_valuation) {i : Fin 4} (hi : i ≠ 0) : (C.S x).base_valuation (difference_minus_theta_gap E (permute_fin4 m u) (permute_fin4 m θ) i 3) ≤ (C.S x).base_valuation 2 := by
  rw [bilinear_form_shift_invariance]; exact h.pp x _ _ (a _ (cyclic_shift_nonzero_neq_zero hi)) (a _ (cyclic_shift_nonzero_neq_zero (by decide)))
theorem y_satisfies {x : C.V} (a : valid_encoding_structure_conditional_midpoint_protocol u m (C.S x).base_valuation) {y : F} (e : (C.S x).base_valuation (neg_u_ratio (permute_fin4 m u) 0) = (C.S x).base_valuation (y ^ 28))
    (b : (C.S x).base_valuation (y ^ 4 * entries_in_ring_of_integers E (permute_fin4 m u)) ≤ (C.S x).base_valuation 2) : main_hypothesis_structure_valuation_geometric_conditions_2 E (permute_fin4 m u) (permute_fin4 m θ) (permute_fin4 m η) (C.S x).base_valuation y :=
  ⟨h.dt.permute_fin4 m, valuation_derivation_core.two_has_norm_lt_one, (pow_le_one_iff_of_nonneg (a := (C.S x).base_valuation y) zero_le' (by norm_num : 28 ≠ 0)).1
    (((map_pow _ _ _).symm.trans e.symm).trans_le (a.permuted_u_nonzero h.ne).1), e, a.quartic_mixed_bound h.ne (by decide), a.quartic_mixed_bound h.ne (by decide),
    fun i j c => by rw [perm_commutes_with_indexing θ m i, perm_commutes_with_indexing θ m j]; exact h.representation_data_extension x _ _ (perm_is_injective m i j c), h.conditional_select a (by decide),
    h.conditional_select a (by decide), b⟩
theorem one_satisfies_edge_valuation_dichotomy {x : C.V} (a : all_valuations_equal u (C.S x).base_valuation) (m : Fin 4) : main_hypothesis_structure_valuation_geometric_conditions_2 E (permute_fin4 m u) (permute_fin4 m θ) (permute_fin4 m η) (C.S x).base_valuation 1 :=
  h.y_satisfies (a.all_equal_implies_nondegenerate m) (by rw [a.permuted_u_nonzero h.ne, one_pow, map_one]) (by
    have b : (C.S x).base_valuation (difference_minus_theta_gap E (permute_fin4 m u) (permute_fin4 m θ) 0 3) ≤ (C.S x).base_valuation 2 := by rw [bilinear_form_shift_invariance]; exact h.pp x _ _ (a _) (a _)
    exact (congrArg (C.S x).base_valuation (by linear_combination -(h.dt.permute_fin4 m).linear_relation)).trans_le ((C.S x).base_valuation.map_add_le
      ((C.S x).base_valuation.map_sub_le b (h.conditional_select (a.all_equal_implies_nondegenerate m) (i := 1) (by decide))) (h.conditional_select (a.all_equal_implies_nondegenerate m) (i := 2) (by decide))))
theorem W_C_e_of_cross_index_eq_one (e : residue_ball_data C) {i j : Fin 4} (c : i ≠ j) (a : (C.S e.1).base_valuation (difference_minus_theta_gap E (permute_fin4 m u) (permute_fin4 m θ) i j) ≤ (C.S e.1).base_valuation 2) :
    W C e (difference_of_coordinate_projections E (permute_fin4 m u) i j) = 1 := by
  have b := h.representation_data_extension e.1 _ _ (perm_is_injective m i j c)
  obtain ⟨⟨c1, e1⟩, -⟩ := h.residue_ball_center (permute_fin4 m id i)
  obtain ⟨⟨c2, e2⟩, -⟩ := h.residue_ball_center (permute_fin4 m id j)
  rw [difference_minus_theta_gap, perm_commutes_with_indexing θ m i, perm_commutes_with_indexing θ m j] at a
  rw [e1, e2, ← map_sub] at a b
  exact (of_target _ e.2 ((a.trans_lt valuation_derivation_core.two_has_norm_lt_one).trans_eq b.symm)).trans ((weight_eq_on_algebra_map _ _ _).trans b)
variable [CharZero F]
theorem t_pos : 0 < t := (valuation_pos_nonzero (C.S C.root).base_valuation two_ne_zero).trans_eq (h.two _)
theorem scaled_base_point [IsAlgClosed K] {x : C.V} (a : valid_encoding_structure_conditional_midpoint_protocol u m (C.S x).base_valuation) : ∃ y, main_hypothesis_structure_valuation_geometric_conditions_2 E (permute_fin4 m u) (permute_fin4 m θ) (permute_fin4 m η) (C.S x).base_valuation y := by
  rcases key_hypotheses_bundle.implies_disjunction a with b | b
  · exact ⟨1, h.one_satisfies_edge_valuation_dichotomy b m⟩
  obtain ⟨d⟩ := h.tokey_hypotheses_bundle.star_nonempty_dirs x
  have k := weight_le_of_val_zero_le _ d (h.tod 7) ((h.tokey_hypotheses_bundle.valuation_transfer_to_edges m).le (fun _ => neg_u_ratio (permute_fin4 m u) 0 * entries_in_ring_of_integers E (permute_fin4 m u) ^ 7) (pow_pos h.t_pos 7).ne' (h.tod 7)
    (fun e => h.membership_in_edge_valuation_dichotomy e m (by simp [candidate_list])) (fun _ _ _ _ _ => T_r_determine_point) (fun e c _ => by
      have c' := h.tokey_hypotheses_bundle.constant_color_count c
      rw [map_mul, c'.permuted_u_nonzero h.ne, one_mul, map_pow, ← h.two e.1]
      exact pow_le_pow_left' (by simpa using (h.one_satisfies_edge_valuation_dichotomy c' m).poly_grade) 7)
    (fun e c => h.fin (h.implies_E e m c) (h.membership_in_edge_valuation_dichotomy e m (by simp [candidate_list])) (fun R r g _ => (r.higher_power_membership g).1) fun v z n c => by
      have := valuation_bound_on_polynomial_power c.pl c.ht c.reg.lifted_point_value (c.reg.tofour_element_configuration.permuted_u_nonzero 0) c.hm (one_mem _)
        (sub_mem (c.reg.all 2 (by decide)).1 (c.reg.all 1 (by decide)).1) c.or
      rw [c.reg.tofour_element_configuration.eval_of_permuted_equals_coefficient] at this
      exact (congrArg v (by rw [entries_in_ring_of_integers]; ring)).trans_le this) ⟨x, d⟩ (b.make_residue_ball_data d))
  obtain ⟨c, hc⟩ := (C.S x).scale (neg_u_ratio (permute_fin4 m u) 0)
  obtain ⟨r, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c (by norm_num : 0 < 28)
  rw [map_pow] at hc
  refine ⟨_, h.y_satisfies a hc (le_of_pow_le_pow_left₀ (by norm_num : 7 ≠ 0) zero_le' ?_)⟩
  rw [map_mul, hc, ← map_mul] at k
  rw [h.two, ← map_pow]
  exact (congrArg (C.S x).base_valuation (by ring)).trans_le k
omit h in
theorem valuation_bound_on_product {e : residue_ball_data C} {v : Valuation F Γ} {z : F} {n : ℕ} (c : valuation_data_structure_valuation_geometric_conditions E u θ η C m e v z n) (hu : ∀ i, u i ≠ 0) :
    v (indicator_pair_gaussian_flat_zeta_2 (permute_fin4 m u) * test_polynomial E (permute_fin4 m u) (permute_fin4 m θ) ^ 4) ≤ 1 ∧ (n ≠ 0 → v (indicator_pair_gaussian_flat_zeta_2 (permute_fin4 m u) * test_polynomial E (permute_fin4 m u) (permute_fin4 m θ) ^ 4) = 1 → n = 8) := by
  obtain ⟨b, g23_has_valuation_one, b', product_le_exponential, e1⟩ := c.reg.elliptic_curve_x_map
  have := lead (X := test_polynomial E (permute_fin4 m u) (permute_fin4 m θ)) c.pl c.ht c.reg.lifted_point_value (c.reg.tofour_element_configuration.permuted_u_nonzero 0) c.hm (c.reg.all 1 (by decide)).1 g23_has_valuation_one product_le_exponential
    (by rwa [c.reg.tofour_element_configuration.eval_of_permuted_equals_coefficient]) c.or
  rw [map_mul, indicator_pair_gaussian_flat_zeta_2, map_div₀, map_mul, map_pow, c.ok.quartic_mixed_bound hu (i := 1) (by decide), c.ok.quartic_mixed_bound hu (i := 2) (by decide), mul_one,
    one_pow, div_one, ← map_mul]
  exact ⟨this.1, this.2.1⟩
theorem zero_and_inverse_in_valuation_subring {e : residue_ball_data C} {v : Valuation F Γ} {z : F} {n : ℕ} (c : valuation_data_structure_valuation_geometric_conditions E u θ η C m e v z n) (a : all_valuations_equal u (W C e)) :
    neg_u_ratio (permute_fin4 m u) 0 ∈ v.valuationSubring ∧ (neg_u_ratio (permute_fin4 m u) 0)⁻¹ ∈ v.valuationSubring :=
  have b := all_valuations_equal.permuted_u_nonzero (w := v) (fun i => min_index_valuation_eq h.ne (fun i j => (c.tm _ (h.alg_closed_sqrt e i j)).2) (a i)) h.ne m
  ⟨b.le, unit_valuation_inverse_in_subring b⟩
theorem step_at : ((∀ e m, cost_structure u m (W C e) → W C e (indicator_pair_gaussian_flat_zeta_2 (permute_fin4 m u) * test_polynomial E (permute_fin4 m u) (permute_fin4 m θ) ^ 4) ≤ t ^ 12) ∧
    ∀ x m, valid_encoding_structure_conditional_midpoint_protocol u m (C.S x).base_valuation → (C.S x).base_valuation (indicator_pair_gaussian_flat_zeta_2 (permute_fin4 m u) * test_polynomial E (permute_fin4 m u) (permute_fin4 m θ) ^ 4) ≤ t ^ 12) ∨
    ∀ e m, cost_structure u m (W C e) → ∀ v z n, valuation_data_structure_valuation_geometric_conditions E u θ η C m e v z n → n = 0 ∨ n = 8 := by
  refine (h.tokey_hypotheses_bundle.meet_step_sub (fun m => indicator_pair_gaussian_flat_zeta_2 (permute_fin4 m u) * test_polynomial E (permute_fin4 m u) (permute_fin4 m θ) ^ 4) (indicator_pair_gaussian_flat_zeta_2 (permute_fin4 0 u) * expression_valuation_geometric_conditions_7 E (permute_fin4 0 u) ^ 4) (pow_pos h.t_pos 12).ne' (h.tod 12)
    (fun e m => ⟨h.membership_in_edge_valuation_dichotomy e m (by simp [candidate_list]), h.membership_in_edge_valuation_dichotomy e 0 (by simp [candidate_list])⟩) (fun x m a b => ?_)
    (fun e m c => h.fin (h.implies_E e m c) (h.membership_in_edge_valuation_dichotomy e m (by simp [candidate_list])) (fun R r g _ => (r.higher_power_membership g).2.2.1)
      fun v z n c => (valuation_bound_on_product c h.ne).1)
    fun e c => h.fin (c.all_equal_implies_nondegenerate 0) (h.membership_in_edge_valuation_dichotomy e 0 (by simp [candidate_list])) (fun R r g _ => (r.higher_power_membership g).2.1)
      fun v z n k => (k.reg.higher_power_membership (h.zero_and_inverse_in_valuation_subring k c)).2.1).imp_right fun a e m b v z n c => ?_
  · have p := h.one_satisfies_edge_valuation_dichotomy a m
    obtain ⟨s, hs, e_image_finset⟩ := valuation_le_implies_subring_multiple p.zeta_eval_pair
    have := p.seven_inverse_in_valuation_subring; have := unit_valuation_inverse_in_subring p.g2
    have : difference_of_coordinate_projections E (permute_fin4 m u) 1 3 ∈ (C.S x).base_valuation.valuationSubring := p.g13_has_valuation_one.le
    have : neg_u_ratio (permute_fin4 m u) 0 ∈ (C.S x).base_valuation.valuationSubring := (a.permuted_u_nonzero h.ne m).le
    have : neg_u_ratio (permute_fin4 m u) 1 ∈ (C.S x).base_valuation.valuationSubring := p.g1.le
    rw [one_pow, one_mul] at e_image_finset
    have k : (C.S x).base_valuation (indicator_pair_gaussian_flat_zeta_2 (permute_fin4 m u) * (test_polynomial E (permute_fin4 m u) (permute_fin4 m θ) - expression_valuation_geometric_conditions_7 E (permute_fin4 m u)) ^ 4) ≤ t ^ 12 := (le_of_log_le_log
      (r := neg_u_ratio (permute_fin4 m u) 0 * neg_u_ratio (permute_fin4 m u) 1 * (neg_u_ratio (permute_fin4 m u) 2)⁻¹ ^ 3 * (3 * 7⁻¹ * difference_of_coordinate_projections E (permute_fin4 m u) 1 3 * s ^ 2) ^ 4) (by vr)
      (by rw [test_polynomial, e_image_finset, indicator_pair_gaussian_flat_zeta_2]; ring)).trans_eq (h.s_x_pow_two_eq_t_pow_n x 12)
    rw [h.dt.invariant_of_f_and_val_pow4 0, ← h.dt.invariant_of_f_and_val_pow4 m] at b ⊢
    refine valuation_binomial_inequality _ (k.trans_lt (b.elim (fun c => c.trans_eq ((C.S x).base_valuation.map_eq_of_sub_lt (valuation_binomial_inequality _ ?_)).symm) id))
    exact ((congrArg (C.S x).base_valuation (by ring)).trans_le k).trans_lt c
  · exact (Classical.em _).imp_right fun n0 => (valuation_bound_on_product c h.ne).2 n0
      (log_zero_implies_valuation_one c.pl (a e m b).1 ((c.tm _ (h.membership_in_edge_valuation_dichotomy e m (by simp [candidate_list]))).1.symm.trans (a e m b).2))
end extended_structure_prop_valuation_geometric_conditions

end bounded_height_framework.valuation_geometric_conditions
