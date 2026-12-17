import Proofs.asymptotic_coefficient_limit
import Proofs.weight_coprime_divisibility
set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.height_bounds_and_theta_series_approximation.form_preservation_diophantine
open Matrix Complex matrix_quadratic_form_bounds Filter Topology Metric
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (upper_triangle_function sym full_point approximation_structure_probabilistic_independence_bounds good_set_conditions bounded_coefficient_condition_bounded_growth_radical fiber_action_on_point extend_action)
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds (over_element_in_subring integral_closure_with_rationals kernel_sub val eval_ring_hom_transcendence_valuation_bounds_3 presentation_data_descent_data_frobenius_lifting good_element_structure_valuation_integral_closure_convergence truncation_cone_approximation lattice_reindexing_linear_maps integer_matrix_properties)
open matrix_quadratic_form_bounds.number_theoretic_transfer (lie_algebra_basis_structure closure_transfer_across_spans complex_exponential_at_rational covering_set_property p_adic_valuation_bound_spectral_decomposition_core shift_le_out size_bound_class int_to_complex_polynomial rename_polynomial_with_factor matrix_to_complex finite_covering_number analytic_section_into_set zero_t fraction_ring_embedding lift_zmod_equidistribution_approximation analytic_function_algebraic_dependence exponential_growth_rate integrated fin_succ_equiv_apply mem_of_int_mul)
variable {g r M m n : ℕ}
open matrix_quadratic_form_bounds.number_theoretic_transfer.R (iff_analytic_integral pred_congr_gauss_sum_identities mul_analytic_combinatorics pred_sub_gauss_sum_identities pred_pow_gauss_sum_identities pred_const_gauss_sum_identities laurent_exponent_ordering valuation_strict_bound_gauss_sum_identities is_unit_mod_p_adic exp_power_identity)

theorem ring_homomorphism_multiplicativity {a b : matrix_over (g + r) ℤ} (ha : ∀ j, a *ᵥ low ℤ g j = low ℤ g j)
    (hb : ∀ j, b (.inr (Fin.natAdd g j)) = Pi.single (.inr (Fin.natAdd g j)) 1) : submatrix_top_left_sum_type (a * b) = submatrix_top_left_sum_type a * submatrix_top_left_sum_type b := by
  have cn : ∀ (i : Fin g) (k : Fin r), Fin.castAdd r i ≠ Fin.natAdd g k := fun i k e => by
    have := congrArg Fin.val e
    simp only [Fin.val_castAdd, Fin.val_natAdd] at this
    omega
  ext i j
  have h1 : ∀ k, a (Sum.map (Fin.castAdd r) (Fin.castAdd r) i) (.inl (Fin.natAdd g k)) = 0 := fun k => by
    have := congrFun (ha k) (Sum.map (Fin.castAdd r) (Fin.castAdd r) i)
    rw [low, mulVec_single_one, Pi.single_eq_of_ne (by rcases i with i | i <;> simp [cn])] at this
    exact this
  have h2 : ∀ k, b (.inr (Fin.natAdd g k)) (Sum.map (Fin.castAdd r) (Fin.castAdd r) j) = 0 := fun k => by
    rw [hb, Pi.single_eq_of_ne (by rcases j with j | j <;> simp [cn])]
  simp only [submatrix_top_left_sum_type, submatrix_apply, mul_apply, Fintype.sum_sum_type, Fin.sum_univ_add, h1, h2, zero_mul, mul_zero,
    Finset.sum_const_zero, add_zero, Sum.map_inl, Sum.map_inr]
theorem coefficient_growth_bound_valuation_equivalence_asymptotics (hA : special_element_action_statement) (lw : Lw g M) {γ : multiplicative_submultiplicative (g + r)} (h : good_tuple_structure_polynomial_representation_and_determinant_solvers M γ) (L : ℕ) : matrix_mv_polynomial_entries L γ.1 :=
  (hA g r M lw (fun _ => ⟨0, lw_implies_positive_valuation_height_approximation lw⟩) γ h.1 fun a b => dvd_trans (by norm_num) (h.2 a b)).2.1 L
theorem module_closed_under_multiplication (l : symplectic_orbit_axioms_bundle) (hA : special_element_action_statement) (lw : Lw g M) {γ δ : multiplicative_submultiplicative (g + r)} (h : good_tuple_structure_polynomial_representation_and_determinant_solvers M γ) (h' : good_tuple_structure_polynomial_representation_and_determinant_solvers M δ) : good_tuple_structure_polynomial_representation_and_determinant_solvers M (γ * δ) :=
  ⟨mul_mem h.1 h'.1, torus_fourier_theta_series.zmod_matrix_equiv_iff.2 (by
    rw [Submonoid.coe_mul, ring_homomorphism_multiplicativity (bounded_element_satisfies_condition l h.1) fun j => ((coefficient_growth_bound_valuation_equivalence_asymptotics hA lw h' 1).2.2 j).1, map_mul, torus_fourier_theta_series.zmod_matrix_equiv_iff.1 h.2,
      torus_fourier_theta_series.zmod_matrix_equiv_iff.1 h'.2, ← map_mul, mul_one])⟩
theorem coefficient_relation_via_power (hA : special_element_action_statement) (lw : Lw g M) (c₀ : separating_model_data g M) {γ : multiplicative_submultiplicative (g + r)} (h : good_tuple_structure_polynomial_representation_and_determinant_solvers M γ) {L : ℕ} (hL : 0 < L) : ∃ k : ℕ,
    ∀ T ∈ extended_siegel_domain g r, theta_series_lie_algebra.co M T (none, c₀) ≠ 0 → ∀ a, units_map_matrix L c₀ T a = height_bounds_and_theta_series_approximation.epsilon_M M ^ k * units_map_matrix L c₀ (multiplicative_action_instance γ.1 T) (γ.1 *ᵥ a) :=
  let ⟨_, _, k, hk⟩ := hA g r M lw c₀ γ h.1 fun a b => dvd_trans (by norm_num) (h.2 a b)
  ⟨k, fun T h1 h2 => (hk T h1 h2 L hL).1⟩
theorem asymptotic_coefficient_convergence (bound_iterated : germ_valuation_axioms) {β : ℂ → triplet_structure (g + r)} {b : triplet_structure (g + r)} (h : has_limit_in_set β b) {c₀ : separating_model_data g M}
    (h0 : theta_series_lie_algebra.co M b (none, c₀) ≠ 0) (L : ℕ) (a : lie_algebra_basis_structure (g + r)) :
    Tendsto (fun t : ℝ => units_map_matrix L c₀ (β (t * I)) a) atTop (𝓝 (units_map_matrix L c₀ b a)) :=
  (tendsto_evaluation_functional bound_iterated h _).div (tendsto_evaluation_functional bound_iterated h _) h0

set_option maxHeartbeats 600000 in
theorem valuation_equivalence_under_group_action_valuation_equivalence_asymptotics (group_action_cocycle : good_uniformization_hypotheses.group_action_analytic_cocycle) (l : symplectic_orbit_axioms_bundle) (bound_iterated : germ_valuation_axioms) (hM : measurable_bounded_measurable_bounded_integrability) (analytic_growth_rate_exists : matrix_quadratic_form_bounds.number_theoretic_transfer.analytic_growth_rate_existence) (hA : special_element_action_statement) (H : theta_function_existence_statement) (fderiv_re_eq_mul_re : main_approximation_statement_height_bounds_and_theta_series_approximation)
    (hi : exists_uniform_exponent_bound_height_bounds_and_theta_series_approximation) : valuation_equivalence_under_group_action_height_bounds_and_theta_series_approximation := by
  intro g r M m n lw 𝕃 _ _ _ I c₀ C' t S X Z T ξ ev N c Y is_isomorphism_data 𝒮 Γ ρ s y k β affine_transform R i γ κ u₀ O p n₀ 𝓗 D C P o indicator_index commutator_x lp is_linear_in_slot
    coprime_witness q
  have weight_div_mul_left := l.pair_product_compat
  have M0 := lw_implies_positive_valuation_height_approximation lw
  have h_le_of_dvd := Nat.le_of_dvd M0 lw.1
  have covering_condition_weight_decomposition_proximity : Odd (p ^ n₀) := (lp.odd_of_ne_two (by omega)).pow
  have distance_bound_for_approximants_probabilistic_independence_bounds : ∀ x : ℤ, 0 < x → x < p → IsCoprime x (p ^ n₀ : ℕ) := fun x h1 h2 => by
    rw [Nat.cast_pow]
    exact ((Nat.prime_iff_prime_int.1 lp).coprime_iff_not_dvd.2 fun d => absurd (Int.le_of_dvd h1 d)
      (not_le.2 h2)).symm.pow_right
  generalize p ^ n₀ = L at *
  have h_zero_smul := covering_condition_weight_decomposition_proximity.pos
  have B := P.commutator_x i
  have B' : analytic_section_into_set 𝒮 s y fun u => fiber_action_on_point γ.1 (β i u) := ⟨fun u hu => (AnalyticAt.comp (g := extend_action γ.1)
      (f := fun u => (β i u).1) ((group_action_cocycle _ _).2 _ ((C.matrix_map_subtype.block_to_move_alt.mem _ (B.2 u hu)).2 _ γ.2)).1
      (analyticAt_fst.comp (B.1 u hu))).prod (analyticAt_snd.comp (B.1 u hu)),
    fun u hu => C.matrix_map_subtype.block_to_move_alt.u_range_countable _ γ.2 _ (B.2 u hu)⟩
  obtain ⟨e₀, he₀⟩ := existence_of_exponent_bound_valuation_equivalence_asymptotics hi lw D C
  have downward_map : Differentiable ℂ fun u => (s : ℂ) * ex u := by unfold ex; fun_prop
  have h_tower_solution_bound : ∀ {β : ℂ → approximation_structure_probabilistic_independence_bounds (exists_renaming_subgroup g r) (Fin m)}, analytic_section_into_set 𝒮 s y β → ∀ j a E, bounded_strip_region L a → (t.isLeft ∨ e₀ r ≤ E) →
      analytic_function_algebraic_dependence s y fun u => (s * ex u) ^ E * units_map_matrix L c₀ (coordinate_growth_bound j (β u).1) a := fun {β} B j a E h1 h2 =>
    iff_analytic_integral.2 ⟨fun u hu => ((downward_map.analyticAt u).pow E).mul (AnalyticAt.comp (g := fun v => units_map_matrix L c₀ (coordinate_growth_bound j v) a)
      (f := fun u => (β u).1) (analytic_at_coefficient_function bound_iterated j (membership_and_nonvanishing_from_structure C j (B.2 u hu)).1 (membership_and_nonvanishing_from_structure C j (B.2 u hu)).2.1 L a)
      (analyticAt_fst.comp (B.1 u hu))), fun u hu => he₀ _ (B.2 u hu) j L r E a h_zero_smul (sum_of_right_block_entries_bounded h1) h2⟩
  have hq : (zero_t s y u₀, q) ∈ 𝒮 := B'.2 _ o.1
  have h₀ := B.2 _ o.1
  obtain ⟨ty, -, dvd_map⟩ := ideal_membership_and_aeval D C hq
  have le : ∀ i, O.valuation (q.2 i) ≤ 1 := fun i => by have := laurent_exponent_ordering analytic_growth_rate_exists o (componentwise_property D C B' i); exact this
  obtain ⟨t1, t2, sum_bounded_by_next_growth⟩ := membership_and_nonvanishing_from_structure C true hq
  rcases t with ⟨U, c₁⟩ | ⟨Z₀, w, c₁⟩
  · obtain ⟨h_kappa_witness, b, l1, choice_q_H_pi_bound⟩ := commutator_x
    obtain ⟨c', 𝒯, h_mu_property, -⟩ := lw.2.1 g (.inl rfl)
    obtain ⟨_, -, lc⟩ := componentwise_limit_and_coefficient_structure bound_iterated analytic_growth_rate_exists (hM g r M c' 𝒯 h_mu_property) D C B
    have derivative_bound : q.2 I.ζ = height_bounds_and_theta_series_approximation.epsilon_M M := (C.special_mu_set _ hq).1.2.2.2.2.1
    have h_root_valuation : O.valuation (height_bounds_and_theta_series_approximation.epsilon_M M) = 1 := matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.valuation_of_root_of_unity _ (by positivity) (exp_power_identity M0)
    have log_deriv_fn : ∀ k : ℕ, analytic_function_algebraic_dependence s y fun _ => height_bounds_and_theta_series_approximation.epsilon_M M ^ k := fun k =>
      pred_pow_gauss_sum_identities (pred_congr_gauss_sum_identities (componentwise_property D C B I.ζ) fun u hu => (C.special_mu_set _ (B.2 u hu)).1.2.2.2.2.1) k
    have mem_A_zero_iff : ∀ j a, bounded_strip_region L a → analytic_function_algebraic_dependence s y fun u => units_map_matrix L c₀ (coordinate_growth_bound j (β i u).1) a := fun j a h =>
      pred_congr_gauss_sum_identities (h_tower_solution_bound B j a 0 h (.inl rfl)) fun u _ => by rw [pow_zero, one_mul]
    have s_iota_equals_s_e_iota : good_tuple_structure_polynomial_representation_and_determinant_solvers M (ρ false γ)⁻¹ := map_inv (ρ false) γ ▸ C.st false γ⁻¹
    have property_B_monotone_in_R : good_tuple_structure_polynomial_representation_and_determinant_solvers M (ρ true γ * κ * (ρ false γ)⁻¹) := module_closed_under_multiplication l hA lw (module_closed_under_multiplication l hA lw (C.st _ _) h_kappa_witness) s_iota_equals_s_e_iota
    obtain ⟨k₁, delta_x_expansion_sum⟩ := coefficient_relation_via_power hA lw c₀ s_iota_equals_s_e_iota h_zero_smul
    obtain ⟨k₂, delta_eq_difference⟩ := coefficient_relation_via_power hA lw c₀ h_kappa_witness h_zero_smul
    obtain ⟨k₃, h_main_implication⟩ := coefficient_relation_via_power hA lw c₀ (C.st true γ) h_zero_smul
    have back : multiplicative_action_instance (ρ false γ)⁻¹.1 (coordinate_growth_bound false q.1) = coordinate_growth_bound false (β i u₀).1 := by
      have a1 := eval_index_commute group_action_cocycle weight_div_mul_left C γ⁻¹ hq false
      have a2 := transform_mul_action group_action_cocycle C γ⁻¹ γ h₀
      rw [inv_mul_cancel] at a2
      rw [← map_inv, ← a1]
      exact congrArg (coordinate_growth_bound false) ((congrArg Prod.fst a2).symm.trans (group_action_cocycle _ _).1)
    have rel : ∀ x, bounded_strip_region L x → O.valuation (units_map_matrix L c₀ (coordinate_growth_bound false q.1) x - height_bounds_and_theta_series_approximation.epsilon_M M ^ (k₁ + k₂ + k₃) *
        units_map_matrix L c₀ (coordinate_growth_bound true q.1) ((ρ true γ * κ * (ρ false γ)⁻¹).1 *ᵥ x)) < 1 := fun x hx => by
      rw [delta_x_expansion_sum _ (membership_and_nonvanishing_from_structure C false hq).1 (membership_and_nonvanishing_from_structure C false hq).2.1, back, Submonoid.coe_mul, Submonoid.coe_mul, ← mulVec_mulVec,
        ← mulVec_mulVec, pow_add, mul_assoc, show coordinate_growth_bound true q.1 = _ from eval_index_commute group_action_cocycle weight_div_mul_left C γ h₀ true,
        ← h_main_implication _ (membership_and_nonvanishing_from_structure C true h₀).1 (membership_and_nonvanishing_from_structure C true h₀).2.1, pow_add, mul_assoc, ← mul_sub, map_mul, map_pow, h_root_valuation, one_pow,
        one_mul]
      have ha := (scalar_mult_preserves_order hA lw s_iota_equals_s_e_iota).2 hx
      generalize ((ρ false γ)⁻¹).1 *ᵥ x = a at ha
      have t0 := (asymptotic_coefficient_convergence bound_iterated l1 (lc _ _ l1).1 L a).sub
        ((asymptotic_coefficient_convergence bound_iterated choice_q_H_pi_bound (lc _ _ choice_q_H_pi_bound).1 L (κ.1 *ᵥ a)).const_mul (height_bounds_and_theta_series_approximation.epsilon_M M ^ k₂))
      rw [← delta_eq_difference _ l1.1 (lc _ _ l1).1, sub_self] at t0
      have := valuation_strict_bound_gauss_sum_identities analytic_growth_rate_exists o (pred_sub_gauss_sum_identities (mem_A_zero_iff false a ha) (mul_analytic_combinatorics (log_deriv_fn k₂) (mem_A_zero_iff true _ ((scalar_mult_preserves_order hA lw h_kappa_witness).2 ha)))) t0
      exact this
    rw [derivative_bound]
    refine ⟨?_, fun h => ⟨_, property_B_monotone_in_R, ⟨_, rel⟩, h⟩⟩
    rintro ⟨γ', s', ⟨k', linearized_difference_wronskian_resultant_transcendence_invarian⟩, h⟩
    have h0 : height_bounds_and_theta_series_approximation.epsilon_M M ^ (k₁ + k₂ + k₃) ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
    have hML : (M * L : ℂ) ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.2 M0.ne') (Nat.cast_ne_zero.2 h_zero_smul.ne')
    refine coprime_witness _ _ ⟨1, isCoprime_one_left, fun _ => rfl, ?_⟩ h
    rw [one_smul]
    refine (fderiv_re_eq_mul_re g r M L c₀ lw.1 covering_condition_weight_decomposition_proximity _ t1 (height_bounds_and_theta_series_approximation.epsilon_M M ^ k' / height_bounds_and_theta_series_approximation.epsilon_M M ^ (k₁ + k₂ + k₃)) O _ _
      (is_unit_mod_p_adic (by have := laurent_exponent_ordering analytic_growth_rate_exists o (pred_const_gauss_sum_identities (M * L)); push_cast at this; exact this)
        (by have := laurent_exponent_ordering analytic_growth_rate_exists o (pred_const_gauss_sum_identities (M * L)⁻¹); push_cast at this; exact this) (mul_inv_cancel₀ hML))
      (by rw [map_div₀, map_pow, map_pow, h_root_valuation]; simp)
      ⟨fun c => sum_bounded_by_next_growth c ▸ (O.valuation_le_one_iff _).1 (le _), U, ty.1, fun c hc =>
        sum_bounded_by_next_growth c ▸ valuation_one_on_product_factors (le _) (fun _ => le _) ty.2.2.1 hc⟩ (coefficient_growth_bound_valuation_equivalence_asymptotics hA lw property_B_monotone_in_R L) (coefficient_growth_bound_valuation_equivalence_asymptotics hA lw s' L) fun x hx => ?_).1
    have := O.valuation.map_sub_lt (linearized_difference_wronskian_resultant_transcendence_invarian x hx) (rel x hx)
    rwa [sub_sub_sub_cancel_left, ← mul_div_cancel₀ (height_bounds_and_theta_series_approximation.epsilon_M M ^ k') h0, mul_assoc (height_bounds_and_theta_series_approximation.epsilon_M M ^ (k₁ + k₂ + k₃)), ← mul_sub,
      map_mul, map_pow, h_root_valuation,
      one_pow, one_mul] at this
  · obtain ⟨Q, -, hQ⟩ := D.div
    have embed_torsion : (s : ℂ) * ex u₀ = q.2 I.z * MvPolynomial.aeval q.2 Q := dvd_map Q hQ
    have w_is_grade_zero : (s : ℂ) * ex u₀ ≠ 0 := leading_coeff_nonzero_valuation_equivalence_asymptotics C hq
    have z0 : q.2 I.z ≠ 0 := left_ne_zero_of_mul (embed_torsion ▸ w_is_grade_zero)
    have alpha_mul_w_zero : analytic_function_algebraic_dependence s y fun u => (s : ℂ) * ex u := iff_analytic_integral.2 ⟨fun u _ => downward_map.analyticAt u, fun u _ => linear_recurrence_and_polynomial_bounds.mem_adjoin_of_mem_transcendence_valuation_bounds (zero_t s y u) none⟩
    have swap_flag : exponential_growth_rate (fun u => (s : ℂ) * ex u) 1 := ⟨s, ofReal_ne_zero.2 P.pos.ne', tendsto_const_nhds.congr fun u => by
      rw [Rat.cast_one, one_mul, mul_div_cancel_right₀ _ (symplectic_congruence_valuation.complex_exp_ne_zero_torus_fourier_theta_series u)]⟩
    have wz : O.valuation (s * ex u₀) ≤ O.valuation (q.2 I.z) := by
      rw [embed_torsion, map_mul]
      exact mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2
        (linear_recurrence_and_polynomial_bounds.aeval_in_subfield O (fun i => (O.valuation_le_one_iff _).1 (le i)) Q))
    have g_at_base : 0 < O.valuation (s * ex u₀) := zero_lt_iff.2 ((map_ne_zero _).2 w_is_grade_zero)
    have g1 : O.valuation (s * ex u₀) ≠ 1 := (lt_of_le_of_lt wz indicator_index).ne
    have az := componentwise_property D C B I.z
    obtain ⟨s₀, s0, sz⟩ := analytic_growth_rate_exists _ s y _ az ⟨u₀, o.1, z0⟩
    have growth_condition : is_power_ratio (O.valuation (s * ex u₀)) (O.valuation (q.2 I.z)) s₀ := valuation_power_ratio_from_growth o alpha_mul_w_zero swap_flag az s0 sz
    have s1 : s₀ ≤ 1 := (o.2.2 _ _ _ _ alpha_mul_w_zero az swap_flag sz).1 wz
    have s2 : 0 < s₀ := not_le.1 fun h => absurd indicator_index (not_lt.2 (by
      simpa using (o.2.2 _ _ _ _ (matrix_quadratic_form_bounds.number_theoretic_transfer.constant_function_satisfies_analytic_and_growth s y).1 az (matrix_quadratic_form_bounds.number_theoretic_transfer.constant_function_satisfies_analytic_and_growth s y).2 sz).2 h))
    obtain ⟨e0, e1, e2⟩ := P.affine_transform i
    obtain ⟨μ, hμ⟩ := symplectic_congruence_valuation.periodicity_implies_integer (w := 0) (T := affine_transform i) sz fun u a => by
      rw [e2 u a, ← Int.cast_zero, Rat.cast_intCast, symplectic_congruence_valuation.exp_int_one, one_mul]; rfl
    rw [add_zero] at hμ
    have teichmuller_lift_one_teichmuller_lift_aggregation : affine_transform i ≤ Y := by exact_mod_cast e1
    have mu_is_nonzero : 0 < μ := by
      have : (0 : ℚ) < μ := hμ ▸ mul_pos s2 (by exact_mod_cast e0)
      exact_mod_cast this
    have μ1 : μ ≤ affine_transform i := by
      have : (μ : ℚ) ≤ affine_transform i := hμ ▸ mul_le_of_le_one_left (by positivity) s1
      exact_mod_cast this
    have c2 := distance_bound_for_approximants_probabilistic_independence_bounds 2 two_pos (by omega)
    have h_homogeneous_dynamics : IsCoprime (-2 * μ) L := c2.neg_left.mul_left (distance_bound_for_approximants_probabilistic_independence_bounds μ mu_is_nonzero (by omega))
    have modular_e6 : ρ true (γ * R i * γ⁻¹) = ρ true γ * ρ true (R i) * (ρ true γ)⁻¹ := by rw [map_mul, map_mul, map_inv]
    obtain ⟨abs_le_one_cases, main_result_step_three⟩ := matrix_quadratic_form_bounds.number_theoretic_transfer.R.nilpotent_conjugation_invariant (ρ true γ) _ (P.teichm_ller_lift i true).1 (P.teichm_ller_lift i true).2
    rw [← modular_e6] at abs_le_one_cases main_result_step_three
    have ord : ∀ a η, structure_factorization_bound L a → units_map_matrix L c₀ (coordinate_growth_bound true q.1) ((4 : ℤ) • a + (2 * L : ℤ) • p_is_unit η) ≠ 0 → ∃ σ : ℚ, ∀ (D : ℕ) (k : ℤ),
        (O.valuation (units_map_matrix L c₀ (coordinate_growth_bound true q.1) ((4 : ℤ) • a + (2 * L : ℤ) • p_is_unit η)) ^ D = O.valuation (q.2 I.z) ^ k ↔
          D * σ = k * s₀) ∧ (D * σ = k * s₀ → Q_symmetric L ((ρ true (γ * R i * γ⁻¹)).1 - 1) (-2 * μ) a D k) := fun a η ha h0 => by
      have inverse_map_roundtrip := h_tower_solution_bound B' true _ _ (weighted_sum_preserves_property_valuation_equivalence_asymptotics ha (2 * L) η) (.inr le_rfl)
      obtain ⟨σ, h_prime_order, property_B_monotone_in_R⟩ := analytic_growth_rate_exists _ s y _ inverse_map_roundtrip ⟨u₀, o.1, mul_ne_zero (pow_ne_zero _ w_is_grade_zero) h0⟩
      have v : is_power_ratio (O.valuation (s * ex u₀)) (O.valuation (s * ex u₀) ^ e₀ r *
          O.valuation (units_map_matrix L c₀ (coordinate_growth_bound true q.1) ((4 : ℤ) • a + (2 * L : ℤ) • p_is_unit η))) σ := by
        rw [← map_pow, ← map_mul]; exact valuation_power_ratio_from_growth o alpha_mul_w_zero swap_flag inverse_map_roundtrip h_prime_order property_B_monotone_in_R
      refine ⟨_, fun D k => ⟨power_ratio_iff_exponent_eq g_at_base g1 (power_ratio_mul_shift g_at_base v) growth_condition D k, main_congruence_result_valuation_equivalence_asymptotics hA H lw (e := affine_transform i)
        (τ := fun u => coordinate_growth_bound true (fiber_action_on_point γ.1 (β i u)).1) (C.st true _) abs_le_one_cases h_zero_smul (c2.mul_left (distance_bound_for_approximants_probabilistic_independence_bounds M (by omega) (by omega)))
        (fun u hu => ⟨(membership_and_nonvanishing_from_structure C true (B'.2 u hu)).1, (membership_and_nonvanishing_from_structure C true (B'.2 u hu)).2.1, ?_⟩) hμ (valuation_mul_shift P.pos property_B_monotone_in_R)⟩⟩
      have a1 := transform_mul_action group_action_cocycle C γ (R i) (B.2 u hu)
      have a2 := transform_mul_action group_action_cocycle C (γ * R i * γ⁻¹) γ (B.2 u hu)
      rw [inv_mul_cancel_right, a1] at a2
      refine Eq.trans ?_ (eval_index_commute group_action_cocycle weight_div_mul_left C (γ * R i * γ⁻¹) (B'.2 u hu) true)
      rw [e2 u hu]
      exact congrArg (fun x : approximation_structure_probabilistic_independence_bounds (exists_renaming_subgroup g r) (Fin m) => coordinate_growth_bound true x.1) a2
    constructor
    · rintro ⟨N', s', h1, h2, h3, h4⟩
      have dvd_map := coprime_divisibility_implies_l_divides_A (A := s' • ((ρ true (γ * R i * γ⁻¹)).1 - 1) - (-2 * μ) • N') h_zero_smul c2 (fun a b => by
        generalize (ρ true (γ * R i * γ⁻¹)).1 - 1 = ν at main_result_step_three
        rw [show (s' • ν - (-2 * μ) • N')ᵀ * J (Fin (g + r)) ℤ + J (Fin (g + r)) ℤ * (s' • ν - (-2 * μ) • N') =
          s' • (νᵀ * J (Fin (g + r)) ℤ + J (Fin (g + r)) ℤ * ν) +
            (2 * μ) • (N'ᵀ * J (Fin (g + r)) ℤ + J (Fin (g + r)) ℤ * N') by
            simp only [transpose_sub, transpose_smul, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm]; module,
          show νᵀ * J (Fin (g + r)) ℤ + J (Fin (g + r)) ℤ * ν = 0 from main_result_step_three, smul_zero, zero_add]
        exact (h2.1 a b).mul_left _) fun a ha => by
        obtain ⟨η, D', k', ⟨d0, d1⟩, d2⟩ := h4 a ha
        obtain ⟨σ, hσ⟩ := ord a η ha fun e => by
          rw [e, map_zero, zero_pow d0.ne'] at d1
          exact zpow_ne_zero k' ((map_ne_zero _).2 z0) d1.symm
        exact divisibility_of_cross_product d0 ((hσ D' k').2 ((hσ D' k').1.1 d1)) d2
      exact coprime_witness ((ρ true (γ * R i * γ⁻¹)).1 - 1) _ (equiv_mod_trans (y := s' • ((ρ true (γ * R i * γ⁻¹)).1 - 1))
        (equiv_mod_symm ⟨s', h1, by simp, torus_fourier_theta_series.zmod_matrix_equiv_iff.2 rfl⟩) ⟨_, h_homogeneous_dynamics, by simp, dvd_map⟩) h3
    · refine fun h => ⟨(ρ true (γ * R i * γ⁻¹)).1 - 1, _, h_homogeneous_dynamics, ⟨fun a b => ?_, fun j a => ?_⟩, h, fun a ha => ?_⟩
      · exact Dvd.intro 0 ((mul_zero _).trans (congrFun (congrFun main_result_step_three a) b).symm)
      · rw [sub_mulVec, one_mulVec, (C.matrix_map_subtype.grp _).2.2 true j, sub_self]; exact dvd_zero _
      · obtain ⟨η, hη⟩ := (theta_series_lie_algebra.valuation_gauss_sum_transcendence.co_nonvanishing_power H h_zero_smul.ne' t1 t2).2 ((4 : ℤ) • a)
        obtain ⟨σ, hσ⟩ := ord a η ha hη
        have e : ((σ / s₀).den : ℚ) * σ = (σ / s₀).num * s₀ := by
          rw [← Rat.den_mul_eq_num, mul_assoc, div_mul_cancel₀ _ s2.ne']
        exact ⟨η, _, _, ⟨(σ / s₀).pos, (hσ _ _).1.2 e⟩, (hσ _ _).2 e⟩
end theta_series_lie_algebra.height_bounds_and_theta_series_approximation.form_preservation_diophantine
