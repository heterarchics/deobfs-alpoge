import Proofs.unit_norm_subgroup_bounds

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace almost_complex_lattice_automorphic.valuation_integrality_spectral.with_gamma_bound
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.E.p_adic_complete_regular Finset
open frobenius_lift_framework (map_int_to_rat is_clearable_by_scaling OpSubgroupStructure)
open E (theta_linear_map)
open lie_adjugation_intertwining (abs_val_le_pow unitary_condition option_elim_nat closure_transfer_across_spans)
open weight_decomposition_proximity (e7_structure algebraic_group_decomposition degree_bound_transfer shifted_finsupp_construction parameterized_level_map)
open weight_decomposition_proximity.Ab (group_action_analytic_chart_data)
open A (ball_norm_equivalence contraction_matrix_vector_bound norm_add_le_of_norm_le norm_sub_le_max ramsey_countable_set_all unit_iff_two_sided_inverse_norm_one)
open form_preservation_diophantine (integer_matrix_norm_bound norm_le_pow_of_pow_dvd integral_element_norm_le_one_form_preservation_diophantine scaled_sequence_is_cauchy)

theorem jet_universe_contains_special_set (ta : bounded_growth_subalgebra) (diagonal_torus_element_root_group_frobenius : global_element_property) (galois_span : conjugation_separation) (span_of_algebra_map_image : existence_of_l_adic_element) (combined_gauge_map : adjoin_closure_property) (st : refinement_existence) (S : zeta_measure_structure) : hypothesis_implies_d S := fun property_B_monotone_in_R ty D => by
  classical
  obtain ⟨c₁, ta⟩ := form_preservation_diophantine.tor ta D
  obtain ⟨c₂, diagonal_torus_element_root_group_frobenius⟩ := diagonal_torus_element_root_group_frobenius D
  obtain ⟨c₀, hc⟩ : ∃ c₀, c₀ = (2 * D.n + 3).factorial * (transpose_relation D.L ℤ).det.natAbs := ⟨_, rfl⟩
  refine ⟨c₁ + (c₁ + 2) * c₂ + 1 + c₀ + 2 * D.n, fun k y R U t B _ G p v σ E x w 𝔱 δ₀ eval_theta h => ?_⟩
  obtain ⟨-, N₀, z, f, d₁, n0, ta⟩ := ta h
  have nm := (form_preservation_diophantine.commutativity_and_module_closure st G h).2 _ ((ta.ker _).1.2 (ad_self_zero _))
  obtain ⟨two_pow_le_ack_three, r₀, γ, c, e', δ, mk, is_upper_bound, trace_zero_sl2_subalgebra⟩ := h
  rw [eval_theta] at mk
  obtain ⟨d₂, d2, d3, diagonal_torus_element_root_group_frobenius⟩ := diagonal_torus_element_root_group_frobenius 𝔱 x _ z f d₁ is_upper_bound.tor.1 ta
  obtain ⟨N₁, n1, bounded_of_succ⟩ := G.energy_minus_max_def.2
  obtain ⟨tg, ce, -⟩ := st D U y G.energy_minus_max_def.1.1
  have default_weight_vector : ∀ M, OpSubgroupStructure p M → parameterized_level_map (w M) ∈ group_action_analytic_chart_data D := fun M q => ((field_property_instance D 3).2 _ (((field_property_instance D 3).1 _).1 (is_upper_bound.galois_equivariant_pair_implies_approx_sequence M q).1).1).2.2
  have h1 : ∀ M, OpSubgroupStructure p M → ∀ a ∈ closure_transfer_across_spans D U, map_int_to_rat (w M).1 *ᵥ a ∈ closure_transfer_across_spans D U := fun M q => by
    rw [← ((combined_gauge_map D).choose_spec y U t B G (ty D U y G.energy_minus_max_def.1).1).2.2.1]
    refine (Submodule.span_le (p := (D.shift_deriv _).comap (map_int_to_rat (w M).1).mulVecLin)).2 ?_
    rintro _ ⟨a, i, b, j, rfl⟩
    exact Submodule.subset_span ⟨_, (trace_zero_sl2_subalgebra.2.2.1 M q).2 a i, _, (trace_zero_sl2_subalgebra.2.2.1 M q).2 b j, parabolic_automorphism_structure.commutator_x (default_weight_vector M q).1 a b⟩
  obtain ⟨𝒢, hG⟩ : ∃ 𝒢 : Submonoid (algebraic_group_decomposition D.n), ∀ g, g ∈ 𝒢 ↔ g ∈ group_action_analytic_chart_data D ∧ g.1 *ᵥ cast_vec_int_to_rat t = cast_vec_int_to_rat t :=
    ⟨⟨⟨{g | g ∈ group_action_analytic_chart_data D ∧ g.1 *ᵥ cast_vec_int_to_rat t = cast_vec_int_to_rat t}, fun a b => ⟨mul_mem a.1 b.1, by rw [Units.val_mul, ← mulVec_mulVec, b.2, a.2]⟩⟩,
      one_mem _, one_mulVec _⟩, fun _ => Iff.rfl⟩
  obtain ⟨𝔅, hB⟩ : ∃ 𝔅 : Set e7_structure, ∀ l, l ∈ 𝔅 ↔ ¬ l.1 ∣ d₁ * d₂ * N₁ * c₀ * p ∧ ∃ W, contraction_like_map p w W ∧
    ¬ respects_quadratic_scaling (2 * D.n) (global_lift_condition l (closure_transfer_across_spans D U)) ((global_lift_condition l 𝔱).map W.mulVecLin) (R.ϱ l σ) := ⟨_, fun _ => Iff.rfl⟩
  have tower_one_lower_bound : ∀ l ∈ 𝔅, 2 * D.n + 3 < l.1 ∧ l.1 ≠ p := fun l m => ⟨not_le.1 fun a => ((hB l).1 m).1
    (((hc ▸ (l.2.dvd_factorial.2 a).mul_right _ : l.1 ∣ c₀).mul_left _).mul_right _), fun a => ((hB l).1 m).1 (a ▸ dvd_mul_left _ _)⟩
  have key : ∀ l ∈ 𝔅, ∀ M : ℕ, 0 < M → M.Coprime l → ∃ u : degree_bound_transfer D.n l, (bounded_unit u ∧ ∀ M : ℕ, 0 < M → M.Coprime l → ∃ α ∈ 𝒢, u⁻¹ * shifted_finsupp_construction l α ∈ units_subgroup D.n l ∧
        ∀ l' : e7_structure, l' ≠ l → shifted_finsupp_construction l' α ∈ units_subgroup D.n l' ∧ ‖(shifted_finsupp_construction l' α).1 - 1‖ ≤ ‖(M : ℚ_[l'])‖) ∧
      (∃ s ∈ group_action_analytic_chart_data D, ∃ (q : ℕ) (A : _), (∀ b ∈ 𝔱, s.1 *ᵥ b = b) ∧ q.Coprime (l * M) ∧ is_clearable_by_scaling q s.1 ∧ (q : ℚ) • (s.1 - 1) = (M : ℚ) • map_int_to_rat A ∧
        ¬ ‖(u⁻¹ * shifted_finsupp_construction l s * u).1‖ ≤ 1) ∧ ∀ N, OpSubgroupStructure p N → l.1 ^ (2 * D.n) ∣ N →
      ‖u⁻¹.1 * ((shifted_finsupp_construction l (parameterized_level_map (w N)))⁻¹.1 * theta_linear_map (map_int_to_rat (γ N)) * (shifted_finsupp_construction l (parameterized_level_map (w N))).1) * u.1‖ ≤ 1 := fun l m M M0 countable_mv_polynomial => by
    obtain ⟨nd, W, w_of_EE_identity, nat_literal_bound⟩ := (hB l).1 m
    obtain ⟨W', h_col0_eq_one, w_of_WEx_identity, -, -, W_cubed_zero⟩ := span_of_algebra_map_image D _ _ y R σ p v r₀ γ c E e' x w 𝔱 δ₀ δ two_pow_le_ack_three mk is_upper_bound l (tower_one_lower_bound l m).2
    obtain rfl := uniqueness_of_w w_of_EE_identity h_col0_eq_one v.hp.1 two_pow_le_ack_three (tower_one_lower_bound l m).2
    have W_Ex_zero_if_EE_eigen := form_preservation_diophantine.induction_into_subalgebra w_of_EE_identity v.hp.1 two_pow_le_ack_three (tower_one_lower_bound l m).2 _ fun M q => form_preservation_diophantine.invariant_matrix_preserves_rational_form (h1 M q)
    simp only [hc, l.2.dvd_mul, not_or] at nd
    obtain ⟨s, q, A, s1, s2, cancellation_mod_three, existence_bound_nat_param, iterated_ack_right_bound, e6_weight_finset⟩ := diagonal_torus_element_root_group_frobenius l M nd.1.1.1.2 M0 countable_mv_polynomial
    obtain ⟨s, rfl⟩ := (isUnit_iff_isUnit_det s).2 existence_bound_nat_param.2.1.isUnit
    have e7_weight_finset := ceil_t_pow.1 (integral_element_membership_unit_norm_integrality existence_bound_nat_param (l.2.coprime_iff_not_dvd.1 (cancellation_mod_three.of_dvd_right (dvd_mul_right _ _)).symm))
    obtain ⟨π, pj⟩ := form_preservation_diophantine.linear_map_lift (l := l) tg.1.2.1 bounded_of_succ nd.1.1.2
    obtain ⟨r1, r2⟩ := R.lim σ γ mk l
    obtain ⟨Z, integer_matrix_one, total_scale, power_p_minus_one_in_closure⟩ := galois_span _ D.L l ⟨_, D.mem⟩ (by have := (tower_one_lower_bound l m).1; omega) (by
        rw [← ring_hom_map_identity_matrix (Int.castRingHom ℚ_[l]), ← RingHom.map_det, eq_intCast]
        exact (Padic.norm_int_le_one _).antisymm (not_lt.1 fun a => nd.1.2.2 (Int.natCast_dvd.1 (Padic.norm_intCast_lt_one_iff.1 a))))
      _ π _ (W⁻¹ * R.ϱ l σ * W) (shifted_finsupp_construction l s).1 (form_preservation_diophantine.unit_l_adic_element ta nd.1.1.1.1) pj (form_preservation_diophantine.stable_element_in_module nm) (form_preservation_diophantine.modular_set_mul_closed (form_preservation_diophantine.modular_set_mul_closed (form_preservation_diophantine.inverse_in_level_set w_of_WEx_identity) r1) w_of_WEx_identity)
      (unit_iff_two_sided_inverse_norm_one.2 ⟨matrix_set_preserved_under_ring_hom (Rat.castHom ℚ_[l]) s1.1, e7_weight_finset.1, _, (shifted_finsupp_construction l s).mul_inv, e7_weight_finset.2⟩)
      (form_preservation_diophantine.eval_eq_identity_under_condition (l := l) ta ▸ form_preservation_diophantine.rational_form_leq (S := LinearMap.eqLocus (mulVecLin _) .id ⊓ LinearMap.eqLocus (mulVecLin _) .id) fun b a =>
        ⟨show (W⁻¹ * R.ϱ l σ * W) *ᵥ option_elim_nat b = option_elim_nat b by rw [← mulVec_mulVec, ← mulVec_mulVec, W_cubed_zero b a, mulVec_mulVec, (scaled_sequence_is_cauchy w_of_WEx_identity.1.1).2, one_mulVec],
          (form_preservation_diophantine.matrix_mult_commutes_with_embedding _ b).trans (congrArg option_elim_nat (s2 b a))⟩) (form_preservation_diophantine.eval_eq_identity_under_condition (l := l) ta ▸ e6_weight_finset) fun a => nat_literal_bound fun b q => by
        obtain ⟨⟨b, q'⟩, e⟩ := LinearMap.injective_iff_surjective.1 (show Function.Injective (W.mulVecLin.restrict W_Ex_zero_if_EE_eigen) from fun _ _ e =>
          Subtype.ext (mulVec_injective_iff_isUnit.2 w_of_WEx_identity.1.1 (congrArg Subtype.val e))) ⟨b, q⟩
        obtain rfl : W *ᵥ b = _ := congrArg Subtype.val e
        obtain ⟨b₀, bound_iterated, k_leq_R_bound⟩ := a b q'
        refine ⟨W *ᵥ b₀, ⟨W_Ex_zero_if_EE_eigen _ bound_iterated.1, _, form_preservation_diophantine.eval_eq_identity_under_condition (l := l) ta ▸ bound_iterated.2, rfl⟩, ?_⟩
        rw [← mulVec_sub]
        refine (contraction_matrix_vector_bound (integral_element_norm_le_one_form_preservation_diophantine w_of_WEx_identity).1 _).trans (k_leq_R_bound.trans (mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) (contraction_matrix_vector_bound (integral_element_norm_le_one_form_preservation_diophantine w_of_WEx_identity).2 _)) (by positivity)))
        rw [mulVec_sub, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, (scaled_sequence_is_cauchy w_of_WEx_identity.1.1).2, one_mulVec]
    obtain ⟨u, hu⟩ := total_scale.isUnit_exp
    simp only [← hu, ← coe_units_inv, ball_norm_equivalence zero_le_one, ball_norm_equivalence (pow_nonneg l.1.cast_nonneg D.n)] at power_p_minus_one_in_closure
    refine ⟨u, ⟨⟨power_p_minus_one_in_closure.1, power_p_minus_one_in_closure.2.1⟩, fun M M0 countable_mv_polynomial => ?_⟩, ⟨s, s1, q, A, s2, cancellation_mod_three, existence_bound_nat_param, iterated_ack_right_bound, power_p_minus_one_in_closure.2.2.2⟩, fun N lv dvd_map => ?_⟩
    · have p_adic_prime_nonzero : (0 : ℝ) < l.1 ^ D.n := pow_pos (Nat.cast_pos.2 l.2.pos) _
      obtain ⟨α, ⟨a1, ⟨j, a2⟩, i, A', a3⟩, a_le_t_minus_invR_times_J_with_Q, -, ackermann_bound_by_A⟩ := property_B_monotone_in_R D _ y l M Z tg M0 countable_mv_polynomial integer_matrix_one total_scale _ (inv_pos.2 p_adic_prime_nonzero)
      obtain ⟨α, rfl⟩ := (isUnit_iff_isUnit_det α).2 a2.2.1.isUnit
      have nd : ∀ l' : e7_structure, l' ≠ l → ∀ j, ¬ l'.1 ∣ l.1 ^ j := fun l' a j b =>
        a (Subtype.ext ((Nat.prime_dvd_prime_iff_eq l'.2 l.2).1 (l'.2.dvd_of_dvd_pow b)))
      refine ⟨α, (hG α).2 ⟨a1, a_le_t_minus_invR_times_J_with_Q _ (ce ▸ G.linear_form_in_ideal.1.1)⟩, Z_satisfies_relation ?_, fun l' a => ⟨integral_element_membership_unit_norm_integrality a2 (nd l' a j), evaluation_norm_bound (by rwa [Nat.cast_pow]) (nd l' a i)⟩⟩
      rw [Units.val_mul, ← u.inv_mul, ← mul_sub, hu]
      exact (norm_mul_le_of_le power_p_minus_one_in_closure.2.1 le_rfl).trans_lt ((lt_inv_mul_iff₀ p_adic_prime_nonzero).1 (by rw [mul_one]; exact (matrix_norm_lt_iff_entries_lt (inv_pos.2 p_adic_prime_nonzero)).2 ackermann_bound_by_A))
    · obtain ⟨ω, o⟩ : ∃ ω, ω = shifted_finsupp_construction l (parameterized_level_map (w N)) := ⟨_, rfl⟩
      have one_le_I_one : ‖ω.1‖ ≤ 1 ∧ ‖ω⁻¹.1‖ ≤ 1 ∧ ‖W - ω.1‖ ≤ ‖(N : ℚ_[l])‖ := o ▸ ⟨integer_matrix_norm_bound _, integer_matrix_norm_bound _, (ball_norm_equivalence (norm_nonneg _)).1 (w_of_EE_identity N lv)⟩
      rw [← o, show ω⁻¹.1 * theta_linear_map (map_int_to_rat (γ N)) * ω.1 = W⁻¹ * R.ϱ l σ * W + ω⁻¹.1 * ((W - ω.1) * W⁻¹ * R.ϱ l σ * W - (R.ϱ l σ * (W - ω.1) +
        (R.ϱ l σ - theta_linear_map (map_int_to_rat (γ N))) * ω.1)) by
          simp only [sub_mul, mul_sub, mul_add, (scaled_sequence_is_cauchy w_of_WEx_identity.1.1).1, ← mul_assoc, Units.inv_mul, one_mul]; abel, mul_add, add_mul]
      exact norm_add_le_of_norm_le power_p_minus_one_in_closure.2.2.1 (conjugation_norm_bound_unit_norm_integrality ⟨power_p_minus_one_in_closure.1, power_p_minus_one_in_closure.2.1⟩ (((coordinate_cell one_le_I_one.2.1 _).trans (norm_sub_le_max ((fiber_norm_scaling (integral_element_norm_le_one_form_preservation_diophantine w_of_WEx_identity).1 _).trans ((fiber_norm_scaling (integral_element_norm_le_one_form_preservation_diophantine r1).1 _).trans
        ((fiber_norm_scaling (integral_element_norm_le_one_form_preservation_diophantine w_of_WEx_identity).2 _).trans one_le_I_one.2.2))) (norm_add_le_of_norm_le ((coordinate_cell (integral_element_norm_le_one_form_preservation_diophantine r1).1 _).trans one_le_I_one.2.2) ((fiber_norm_scaling one_le_I_one.1 _).trans
          ((ball_norm_equivalence (norm_nonneg _)).1 (r2 N lv.1)))))).trans ((norm_le_pow_of_pow_dvd dvd_map).trans_eq (mul_one _).symm)))
  have finsupp_of_tuple : ∀ T : Finset e7_structure, ↑T ⊆ 𝔅 → 2 ^ T.card ≤ E := fun T hT => by
    choose! u u1 double_submodule_via_product triple_product_of_t_minus_one_is_zero using fun l (m : l ∈ T) => key l (hT m) (3 * ∏ a ∈ T.erase l, a.1 ^ (2 * D.n + 1))
      (Nat.mul_pos three_pos (prod_pos fun a _ => pow_pos a.2.pos _)) (((Nat.coprime_primes Nat.prime_three l.2).2 (by
        have := (tower_one_lower_bound l (hT m)).1; omega)).mul_left (distance_bound_for_approximants_probabilistic_independence_bounds (notMem_erase l T) _))
    clear key
    obtain ⟨N, hN⟩ : ∃ N, N = 3 * ∏ a ∈ T, a.1 ^ D.n := ⟨_, rfl⟩
    have lv : OpSubgroupStructure p N := hN ▸ form_preservation_diophantine.compatible_structure_from_base v.hp.1 two_pow_le_ack_three (v.hp.1.coprime_iff_not_dvd.1 (distance_bound_for_approximants_probabilistic_independence_bounds (l := ⟨p, v.hp.1⟩) (fun a => (tower_one_lower_bound _ (hT a)).2 rfl) _).symm)
    have inf_step_bound_mid : OpSubgroupStructure p (N ^ 2) := ⟨pow_pos lv.1 _, lv.2.1.pow two_ne_zero, lv.2.2.pow_left _⟩
    have diagonal_twist : ∀ l ∈ T, l.1 ^ D.n ∣ N := fun l m => hN ▸ (dvd_prod_of_mem (fun a : e7_structure => a.1 ^ D.n) m).mul_left _
    obtain ⟨g, g1, g2⟩ := lift_concat 𝒢 u T u1
    obtain ⟨𝒮, hS⟩ : ∃ 𝒮 : Submonoid (algebraic_group_decomposition D.n), ∀ s, s ∈ 𝒮 ↔ s ∈ group_action_analytic_chart_data D ∧ (∀ b ∈ 𝔱, s.1 *ᵥ b = b) ∧ ∃ d : ℕ, d.Coprime N ∧ is_clearable_by_scaling d s.1 :=
      ⟨⟨⟨{s | s ∈ group_action_analytic_chart_data D ∧ (∀ b ∈ 𝔱, s.1 *ᵥ b = b) ∧ ∃ d : ℕ, d.Coprime N ∧ is_clearable_by_scaling d s.1}, fun ⟨a, b, _, c, d⟩ ⟨a', b', _, c', d'⟩ =>
        ⟨mul_mem a a', fun x m => by rw [Units.val_mul, ← mulVec_mulVec, b' x m, b x m], _, c.mul_left c', norm_mul_product d d'⟩⟩,
        one_mem _, fun _ _ => one_mulVec _, 1, N.coprime_one_left, one_pos, by simp, 1, 1, by simp [map_int_to_rat], by simp [map_int_to_rat]⟩, fun _ => Iff.rfl⟩
    have basis_product := cone_module_from_family 𝒮 u T fun l m => by
      obtain ⟨s, s1, q, A, s2, cancellation_mod_three, existence_bound_nat_param, iterated_ack_right_bound, e6_weight_finset⟩ := double_submodule_via_product l m
      have dvd_map : ∀ a ∈ T, a ≠ l → a.1 ^ (2 * D.n + 1) ∣ _ := fun a b c =>
        (dvd_prod_of_mem (fun a : e7_structure => a.1 ^ (2 * D.n + 1)) (mem_erase.2 ⟨c, b⟩)).mul_left 3
      have int_to_rat_coe : ∀ a ∈ T, q.Coprime a := fun a b => cancellation_mod_three.of_dvd_right ((eq_or_ne a l).elim (fun e => e ▸ dvd_mul_right _ _) fun c =>
        ((dvd_pow_self _ (by omega)).trans (dvd_map a b c)).mul_left _)
      exact ⟨s, (hS s).2 ⟨s1, s2, q, hN ▸ (cancellation_mod_three.of_dvd_right ((dvd_mul_right _ _).mul_left _)).mul_right
        (Nat.Coprime.prod_right fun a b => (int_to_rat_coe a b).pow_right _), existence_bound_nat_param⟩, e6_weight_finset, fun a b c =>
          conjugation_preserves_units (u1 a b).1 (dvd_map a b c) (evaluation_norm_bound iterated_ack_right_bound (a.2.coprime_iff_not_dvd.1 (int_to_rat_coe a b).symm))⟩
    clear double_submodule_via_product hB span_of_algebra_map_image diagonal_torus_element_root_group_frobenius ta combined_gauge_map st galois_span
    obtain ⟨ω, o⟩ : ∃ ω, ω = parameterized_level_map (w (N ^ 2)) := ⟨_, rfl⟩
    have one_le_I_one : ∀ l : e7_structure, shifted_finsupp_construction l ω ∈ units_subgroup D.n l := fun l => o ▸ ceil_t_pow.2 ⟨integer_matrix_norm_bound _, integer_matrix_norm_bound _⟩
    have eta2_over_eta3_cubed := (hG _).1 (mul_mem ((hG ω).2 (o ▸ ⟨default_weight_vector _ inf_step_bound_mid, (funext fun i => ((Int.castRingHom ℚ).map_mulVec _ t i).symm).trans
      (congrArg cast_vec_int_to_rat (trace_zero_sl2_subalgebra.2.2.1 _ inf_step_bound_mid).1)⟩)) g1)
    have analytic_zeta_polynomial_dependence_result : ∀ l : e7_structure, ‖(N : ℚ_[l])‖ * ‖(shifted_finsupp_construction l (ω * g)).1‖ ≤ 1 ∧ ‖(N : ℚ_[l])‖ * ‖(shifted_finsupp_construction l (ω * g))⁻¹.1‖ ≤ 1 := fun l => by
      rw [map_mul]
      by_cases m : l ∈ T
      · have k : ∀ r : ℝ, 0 ≤ r → r ≤ l.1 ^ D.n → ‖(N : ℚ_[l])‖ * r ≤ 1 := fun r a b => (mul_le_mul (norm_le_pow_of_pow_dvd (diagonal_twist l m)) b a (by positivity)).trans_eq (by
          rw [Padic.norm_p, ← mul_pow, inv_mul_cancel₀ (Nat.cast_ne_zero.2 l.2.ne_zero), one_pow])
        exact ⟨k _ (norm_nonneg _) (span_eps_image (inv_mem (one_le_I_one l)) (norm_le_of_product_norm_le (inv_mem ((g2 l).1 m)) (by simpa using (u1 l m).1.1))),
          k _ (norm_nonneg _) (norm_le_of_product_norm_le (one_le_I_one l) (span_eps_image ((g2 l).1 m) (by simpa only [_root_.mul_inv_rev, inv_mul_cancel_right, mul_inv_cancel_right] using (u1 l m).1.2)))⟩
      · exact (ceil_t_pow.1 (mul_mem (one_le_I_one l) ((g2 l).2 m))).imp (mul_le_one₀ (weight_decomposition_proximity.padic_centralizer_bound.bounded_by_G_intro N) (norm_nonneg _)) (mul_le_one₀ (weight_decomposition_proximity.padic_centralizer_bound.bounded_by_G_intro N) (norm_nonneg _))
    obtain ⟨A₁, e1⟩ := bounded_norm_implies_integral fun l => (norm_smul_eq_mul_norm N (ω * g).1).trans_le (analytic_zeta_polynomial_dependence_result l).1
    obtain ⟨A₂, e2⟩ := bounded_norm_implies_integral fun l => (norm_smul_eq_mul_norm N (ω * g)⁻¹.1).trans_le (analytic_zeta_polynomial_dependence_result l).2
    obtain ⟨A₃, g_inverse_lipschitz⟩ := bounded_norm_implies_integral (X := (ω * g)⁻¹.1 * map_int_to_rat (γ (N ^ 2)) * (ω * g).1) fun l => by
      rw [map_conjugation_equivariance, map_mul]
      by_cases m : l ∈ T
      · have := (fiber_norm_scaling (ceil_t_pow.1 ((g2 l).1 m)).1 _).trans ((coordinate_cell (ceil_t_pow.1 ((g2 l).1 m)).2 _).trans (triple_product_of_t_minus_one_is_zero l m _ inf_step_bound_mid (pow_mul' l.1 _ _ ▸ pow_dvd_pow_of_dvd (diagonal_twist l m) 2)))
        simpa only [← o, _root_.mul_inv_rev, inv_inv, Units.val_mul, mul_assoc, Units.mul_inv_cancel_left] using this
      · have := ceil_t_pow.1 (mul_mem (one_le_I_one l) ((g2 l).2 m))
        exact (fiber_norm_scaling this.1 _).trans ((coordinate_cell this.2 _).trans (integer_matrix_norm_bound _))
    have := trace_zero_sl2_subalgebra.2.2.2 N _ lv eta2_over_eta3_cubed.1 eta2_over_eta3_cubed.2 ⟨lv.1, (ω * g).det_ne_zero, A₁, A₂, e1, coe_units_inv (ω * g) ▸ e2⟩
      ⟨A₃, by rw [g_inverse_lipschitz, ← mul_assoc, Units.mul_inv_cancel_left]⟩
    rw [← card_powerset, ← Nat.cast_le (α := ℕ∞), ← Set.encard_coe_eq_coe_finsetCard]
    refine le_trans (Set.encard_le_encard fun J m => ?_) ((Set.encard_image_le
      (fun Λ : Set (sq_matrix D.n ℚ) => T.filter fun l => ¬ ∀ B ∈ Λ, ‖(u l)⁻¹.1 * theta_linear_map B‖ ≤ 1) _).trans this)
    obtain ⟨s, s1, s2⟩ := basis_product J (mem_powerset.1 m)
    obtain ⟨cancellation_mod_three, existence_bound_nat_param, d, iterated_ack_right_bound, e6_weight_finset⟩ := (hS s).1 s1
    have eventually_property_c_at_top : s.1 * map_int_to_rat (w (N ^ 2))⁻¹.1 * (ω * g).1 = (s * g).1 := congrArg Units.val (show s * (parameterized_level_map (w (N ^ 2)))⁻¹ * (ω * g) = s * g by
      rw [← o, mul_assoc, inv_mul_cancel_left])
    have bounded_height_and_index_main_implication : ∀ l, (u l)⁻¹.1 * theta_linear_map (s * g).1 = ((u l)⁻¹ * shifted_finsupp_construction l s * u l * ((u l)⁻¹ * shifted_finsupp_construction l g)).1 := fun l =>
      congrArg Units.val (show (u l)⁻¹ * shifted_finsupp_construction l (s * g) = _ by simp [mul_assoc])
    refine ⟨_, ⟨s.1, d, cancellation_mod_three, existence_bound_nat_param, iterated_ack_right_bound, e6_weight_finset, rfl⟩, Finset.ext fun l => mem_filter.trans ⟨fun a => by_contra fun b => a.2 ?_, fun a =>
      ⟨mem_powerset.1 m a, fun b => (s2 l (mem_powerset.1 m a)).2 a (norm_le_of_product_norm_le ((g2 l).1 (mem_powerset.1 m a)) (bounded_height_and_index_main_implication l ▸ b _
        ⟨1, 1, N.coprime_one_left, by rw [eventually_property_c_at_top]; simp [map_int_to_rat]⟩))⟩⟩⟩
    rintro X ⟨d', A, c, e⟩
    obtain n0 | n0 := D.n.eq_zero_or_pos
    · exact (nat_le_pow_T zero_le_one).2 fun i => (n0 ▸ i).elim0
    have := (fiber_norm_scaling (integer_matrix_norm_bound A) _).trans (ceil_t_pow.1 (mul_mem ((s2 l a.1).1 b) ((g2 l).1 a.1))).1
    rwa [← bounded_height_and_index_main_implication, mul_assoc, show theta_linear_map _ * theta_linear_map _ = _ from (map_mul (le_pow_base_bound ℚ_[l]) _ _).symm, ← eventually_property_c_at_top, ← e, Nat.cast_smul_eq_nsmul, map_nsmul, mul_smul_comm,
      ← Nat.cast_smul_eq_nsmul ℚ_[l], norm_smul, form_preservation_diophantine.p_adic_norm_of_coprime_nat (l.2.coprime_iff_not_dvd.1
        (c.of_dvd_right ((dvd_pow_self _ n0.ne').trans (diagonal_twist l a.1))).symm), one_mul] at this
  have fin : 𝔅.Finite := by_contra fun i => let ⟨T, a, b⟩ := Set.Infinite.exists_subset_card_eq i E
    (finsupp_of_tuple T a).not_gt (b ▸ Nat.lt_two_pow_self)
  obtain ⟨Y, hY⟩ : ∃ Y, Y = B + E + 2 := ⟨_, rfl⟩
  have one_le_y_x : N₀ ≤ Y ^ c₁ := n0.trans (Nat.pow_le_pow_left (by omega) _)
  have y2 : N₀ + 2 ≤ Y ^ (c₁ + 2) := by
    have := Nat.mul_le_mul_left (Y ^ c₁) (Nat.pow_le_pow_left (show 2 ≤ Y by omega) 2)
    have := Nat.pow_pos (n := c₁) (show 0 < Y by omega)
    rw [pow_add]; omega
  refine ⟨d₁ * d₂ * N₁ * c₀, fin.toFinset.image (·.1), Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ta.gcd_in_span_bound.1 d2) bounded_of_succ.1) (hc ▸ Nat.mul_pos
    (Nat.factorial_pos _) (Int.natAbs_pos.2 fun z => M_nonsingular (R := ℚ) D.mem ((Int.cast_det (transpose_relation D.L ℤ)).symm.trans (by rw [z, Int.cast_zero])))), ?_,
    (Nat.pow_le_pow_right two_pos card_image_le).trans (finsupp_of_tuple _ fin.coe_toFinset.le), fun l _ W a b c x m => ?_⟩
  · rw [← hY, pow_add, pow_add, pow_add, pow_add, pow_mul, pow_one]
    exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (ta.gcd_in_span_bound.2.1.trans one_le_y_x) (d3.trans (Nat.pow_le_pow_left y2 _))) (by omega))
      (Nat.lt_pow_self (by omega)).le).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))
  · obtain ⟨x₀, p, q⟩ := not_not.1 (fun k => b (mem_image.2 ⟨⟨l, Fact.out⟩, fin.mem_toFinset.2 ((hB _).2 ⟨a, W, c, k⟩), rfl⟩)) x m
    exact ⟨x₀, p, q.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (Nat.one_le_cast.2 (Fact.out : l.Prime).pos) (by omega)) (norm_nonneg _))⟩
end almost_complex_lattice_automorphic.valuation_integrality_spectral.with_gamma_bound
