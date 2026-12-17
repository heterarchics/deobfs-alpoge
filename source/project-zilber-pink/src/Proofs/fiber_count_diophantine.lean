import Proofs.diophantine_approx_bounds
import Proofs.diophantine_good_parameters

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space katet_metric_space
open bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.lattice_weighted_bounds NumberField height_bound_monomial_system
open bounded_height_framework.E (integer_valued_function realizes_L bounded_prime_predicate transformed_process good_polynomial_condition_approximation_framework)
open bounded_height_framework.E.sieve_parameter_context (primrec_fst_of_tuple good_element_structure_valuation_integral_closure_convergence)

namespace shift_by_integer_preserves_lift
theorem fiber_count_bound_by_sum {σ B : Type} [Fintype σ] [Fintype B] {top : B → σ} (inj : Function.Injective top) (o : σ → ℕ) :
    nonzero_order_count top o ≤ ∑ α, o α := by
  classical
  rw [nonzero_order_count, Finset.card_filter]
  refine (Finset.sum_le_sum (g := fun β => o (top β)) fun β _ => by split_ifs <;> omega).trans ?_
  rw [← Finset.sum_image (s := Finset.univ) (g := top) (f := o) fun _ _ _ _ h => inj h]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

theorem diophantine_approximation_main_diophantine_approximation_parameters_2 (density_zero_filter : is_sieve) (house : height_log_max_one_inequalities) {A : masking_structure} {n : ℕ} {L : auxiliary_structure_sieve_bilinear_intersection_axioms A n} (hN : L.lifting_hypotheses) {K k : ℕ}
    (un : good_parameters_structure_diophantine_approximation_parameters L K k) {N : Fin (K + 2) → ℤ} {u : Fin (K + 2) → A.M.F} (C : A.step_function_structure_matrix_step_filtration_foundations (K + 2) L.ρ (K + 2) N u) {s : A.main_hypotheses_bundle_automorphic_transfer_framework_2}
    {q m : ℕ} (hq : 0 < q) (q_pair : Real.log q ≤ L.x) (hu : ∑ v, A.D (u v) ≤ k * L.top) (hs : log_house s ≤ 2 * L.J)
    (ne : ∀ v, s ≠ N v * (q ^ m : ℕ)) (le : ∀ v, |((N v * (q ^ m : ℕ) : ℤ) : ℝ)| ≤ Real.exp (2 * L.J)) :
    L.S.weight_exception_sum_bound L.μ₁ fun P => ∃ t : witt_vector_over_Zp P.1, IsUnit ((q ^ m : ℕ) : witt_vector_over_Zp P.1) ∧ (q ^ m : ℕ) * t = P.2 s ∧
      (∀ v, IsUnit (t - (N v : witt_vector_over_Zp P.1))) ∧ dist (A.field_map P (of_mem_x C s (q ^ m)))
        (mackey_prime_characteristic P.1 (fun v => embed_zmod_to_algebraic_closure (N v : ZMod P.1)) (fun v => A.field_map P (u v)) (constant_term_to_one_point t)) ≤ 1 := by
  have M := density_zero_filter L.S
  have galois_sum_bound := un.range.2.2.2.1.trans un.range.2.2.2.2
  obtain ⟨f, g, below, sum, red⟩ := hN.submodule_map_sum_elim_zero.1.red C
  have int := (house (0 : A.main_hypotheses_bundle_automorphic_transfer_framework_2) 0).2.2.2.2.2.2.1
  have units := M.all Finset.univ _ (fun (v : Fin (K + 2)) P => IsUnit (P.2 (s - N v * (q ^ m : ℕ)))) fun v _ =>
    M.unit _ (5 * L.J) (sub_ne_zero.2 (ne v)) ((house _ 0).2.1.trans (by
      have a := (house s (-((N v : A.main_hypotheses_bundle_automorphic_transfer_framework_2) * (q ^ m : ℕ)))).2.2.2.1
      have b := int _ _ (by linarith) (le v)
      rw [Int.cast_mul, Int.cast_natCast] at b
      rw [(house _ 0).2.2.2.2.1, ← sub_eq_add_neg] at a
      linarith))
  have prime := M.unit (q : A.main_hypotheses_bundle_automorphic_transfer_framework_2) L.J (by exact_mod_cast hq.ne') ((house _ 0).2.1.trans (by
    have := int q L.J (by linarith) (by
      simpa using (Real.log_le_iff_le_exp (by exact_mod_cast hq)).1 (q_pair.trans un.range.2.2.2.2))
    rwa [Int.cast_natCast] at this))
  refine M.mono (M.and (M.ae_bound below ⟨sum.1, fun 𝒮 => (sum.2 𝒮).trans (mul_le_mul_of_nonneg_left
    ((add_le_add hu le_rfl).trans un.height.2.2.2.2.2.1) (by positivity))⟩ L.S.h_eta_pos_3) (M.and units prime))
    (by rw [Finset.card_fin]; exact un.sieve_constant.1) fun P hP ⟨small, nodes, hq'⟩ => ?_
  rw [map_natCast] at hq'
  have unit : IsUnit ((q ^ m : ℕ) : witt_vector_over_Zp P.1) := by rw [Nat.cast_pow]; exact hq'.pow m
  obtain ⟨t, ht⟩ := unit.dvd (a := P.2 s)
  have off : ∀ v, IsUnit (t - (N v : witt_vector_over_Zp P.1)) := fun v => by
    have := nodes v (Finset.mem_univ v)
    rw [map_sub, map_mul, map_intCast, map_natCast, ht, mul_comm (N v : witt_vector_over_Zp P.1), ← mul_sub] at this
    exact isUnit_of_mul_isUnit_right this
  refine ⟨t, unit, ht.symm, off, (pow_le_one_iff_of_nonneg dist_nonneg two_ne_zero).1 ((red P s _ t ?_ unit ht.symm off).trans
    ((mul_le_mul_of_nonneg_left small (by positivity)).trans un.valuation_subring_triple_property.2.1))⟩
  exact ((Nat.mul_le_mul_left 2 un.weight.2.2.1).trans_lt hN.low.2.2.2).trans_le (L.S.hP P hP).1
end shift_by_integer_preserves_lift
open shift_by_integer_preserves_lift

set_option maxHeartbeats 600000 in
theorem shift_by_integer_preserves_lift_result : hypothesis_chain_very_long := by
  intro density_zero_filter house point move box_construction_main metric gram unit_factor_two finish order lift_additivity_formula full aux hypothesis_single_2_2 A n L hN 𝒜 σ _ _ _ _ B _ z w o top
    bot s Y D c jacobian_u_bound_exp uniform_height_bound_for_genus_at_least_two sieve_swap_invariance hs hY off lift Z indexed_family_indep
  obtain ⟨y, ⟨fin, scaled_ker_projection, hD⟩, rep⟩ := lift Z indexed_family_indep
  obtain ⟨K, k, un⟩ : ∃ K k, good_parameters_structure_diophantine_approximation_parameters L K k := ⟨_, _, lattice_bounds_conjunction hN⟩
  have M := density_zero_filter L.S
  obtain ⟨sq, weights, levels, -⟩ := order L.S o jacobian_u_bound_exp.order
  obtain ⟨h0, un_height_component, hT, below, errs, -, data_structure_height_bounds_and_theta_series_approximation, diophantine_approximation_and_covering⟩ := un.height
  obtain ⟨-, h_lattice_bound_2, h_sieve_constant_2, space⟩ := un.sieve_constant
  obtain ⟨t_is_divisible_by_p, ae_exists_of_option, ae_exists_of_split_prod, x1, h_mem_24⟩ := un.range
  have sep : good_element_structure_valuation_integral_closure_convergence top bot := ⟨fun β β' h => Sum.inl_injective (uniform_height_bound_for_genus_at_least_two.1 (a₁ := .inl β) (a₂ := .inl β') h),
    fun β β' h => Sum.inl_ne_inr (uniform_height_bound_for_genus_at_least_two.1 (a₁ := .inl β) (a₂ := .inr β') h)⟩
  have param_bound : (c : ℝ) + 10 ≤ L.U := by exact_mod_cast jacobian_u_bound_exp.finsupp_of_tuple
  have C_r2_times_combined_plus_T_pow : ∑ α, o α ≤ L.U := le_of_add_le_left jacobian_u_bound_exp.sum
  have card : Fintype.card 𝒜 ≤ L.N := le_of_add_le_left jacobian_u_bound_exp.card
  have pi_ne_zero_3 := hN.normalized_squared_norm.1
  have h_radius_3 := un.valuation_subring_triple_property.1
  have mu_is_nonzero : 0 ≤ L.μ₁ := by linarith
  have h_mul_le_17 : c * L.ε + 10 * L.ε ≤ L.U * L.ε := (add_mul _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right param_bound (by linarith))
  have h_homogeneous_dynamics : c * L.μ₁ + 10 * L.μ₁ ≤ L.U * L.μ₁ := (add_mul _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right param_bound mu_is_nonzero)
  have height_bind_le : ∀ p, L.π ≤ p → L.S.compatible_family_truncated_gauge_approximation Z p := fun p hp P hP => ((box_construction_main Z _ L.x indexed_family_indep).1 L.S jacobian_u_bound_exp.tower_one_lower_bound P hP).imp fun E h =>
    ⟨h.1, h.2.trans (((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.2 card) zero_le_two)
      (Real.exp_pos _).le).trans un.normalized_squared_norm).trans hp)⟩
  have frames : ∀ P ∈ L.S.W, cone_relation P w → ∀ t, cone_relation P (modified_weights top bot (fun _ => t) w) := fun P hP f t =>
    let ⟨E, hE⟩ := height_bind_le _ le_rfl P hP
    ((point L.S P w E hP f hE.1).apply_equiv_x top bot _ sep).1
  rcases Nat.eq_zero_or_pos (∑ α, o α) with zero | pos
  · have none : ∀ α, o α = 0 := fun α => Finset.sum_eq_zero_iff.1 zero α (Finset.mem_univ α)
    refine ⟨y, ⟨fin, scaled_ker_projection, hD.trans (by push_cast; linarith)⟩, M.mono rep (by push_cast; linarith) fun P hP h =>
      ⟨frames P hP h.1 s, fun E hE => ?_⟩⟩
    rw [((point L.S P w E hP h.1 hE.1).apply_equiv_x top bot _ sep).2 _ fun β => .inr fun l => by rw [levels, levels, none, none]]
    exact (h.2 E hE).trans (by push_cast; linarith)
  have kappa_injective := L.S.kappa_nonneg
  have h_sum_le_lu : ((∑ α, o α : ℕ) : ℝ) ≤ L.U := Nat.cast_le.2 C_r2_times_combined_plus_T_pow
  have order_count_bound : nonzero_order_count top o * L.S.κ ≤ h_mu_property L.S (index_indicator o) 0 ^ 2 :=
    sq ▸ mul_le_mul_of_nonneg_right (Nat.cast_le.2 (fiber_count_bound_by_sum sep.1 o)) kappa_injective
  have projective_bounded_module : h_mu_property L.S (index_indicator o) 0 ^ 2 ≤ L.U * L.S.κ := sq ▸ mul_le_mul_of_nonneg_right h_sum_le_lu kappa_injective
  obtain ⟨small, h_small_bound, error_bound_expression_approximation_error_bounds_3_3, holds_scheme_height_bounds⟩ := un.norm (h_mu_property L.S (index_indicator o) 0) (Real.sqrt_nonneg _)
    (sq ▸ le_mul_of_one_le_left kappa_injective (by exact_mod_cast pos)) projective_bounded_module
  have e0 : 0 ≤ c * L.ε := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have height_zero_real : 0 < h_mu_property L.S (index_indicator o) 0 := by linarith
  have K0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have eval_poly_mv_at := un.weight.1
  have vertex_budget_sum : ∑ v : Fin (K + 2), weight_nnratio v = (k : ℝ≥0) := NNReal.eq (by rw [NNReal.coe_sum, weight_nnratio_sum, NNReal.coe_natCast, eval_poly_mv_at])
  have obj : A.equivariant_module L.ρ L.top y := ⟨fin, scaled_ker_projection, hD.trans (below D c jacobian_u_bound_exp.ht (by linarith))⟩
  have spec_condition_a := h0.trans hT
  have khatri_rao_transpose : (L.U : ℝ) ^ 32 * L.top ≤ k * ((L.U : ℝ) ^ 32 * L.top) := le_mul_of_one_le_left (by linarith) (by linarith)
  have low : ∀ {R : ℕ} {X : ℝ} {x : A.M.F}, A.equivariant_module (R * L.ρ) X x → R ≤ K + 2 → X ≤ k * ((L.U : ℝ) ^ 32 * L.top) → L.S.main_arithmetic_geometry_results x :=
    fun h hR hX => ⟨h.1, h.2.1.mono ((Nat.mul_le_mul_right _ hR).trans t_is_divisible_by_p), h.2.2.trans (hX.trans data_structure_height_bounds_and_theta_series_approximation)⟩
  have joint_condition_transfer : bounded_prime_predicate (transformed_process 1 (primrec_fst_of_tuple id Z)) Z L.π :=
    le_trans (show probability_x (fun ω => ∃ α, Z α ω ≠ Z α ω) ≤ 0 by simp [probabilistic_independence_bounds.probability_x]) pi_ne_zero_3.le
  have shift_matrix_factorization : compatible_weight_transfer id (modified_weights top bot (fun _ => s) w) (modified_weights top bot (fun _ => s) w) :=
    ⟨⟨fun _ _ => rfl, Function.surjective_id⟩, fun _ _ => rfl⟩
  obtain ⟨g, distance_pair_transfer⟩ := sieve_swap_invariance Z indexed_family_indep
  have label : ∀ P ∈ L.S.W, L.S.ratfunc_eval_and_deriv_pair P Z w (index_indicator o) y (c * L.ε) (100 * L.π) → ∀ N : ℤ, |(N : ℝ)| ≤ Real.exp Y →
      L.S.ratfunc_eval_and_deriv_pair P Z (modified_weights top bot (fun _ => N) w) (index_indicator o) (g N • y) (c * L.ε) (95 * L.π) := fun P hP h N hN' => by
    obtain ⟨φ, o₁, o₂⟩ := distance_pair_transfer N hN'
    have := (move L.S P Z _ _ y _ _ hP h).carry Z _ _ (g N) _ indexed_family_indep.1 o₁ o₂
    exact ⟨this.1, fun E hE => this.2 E ⟨hE.1, hE.2.trans (by linarith)⟩⟩
  have s0 : 0 ≤ log_house s := (house s 0).1.trans (house s 0).2.1
  have node : ∀ {v j : ℕ}, v < j → |((-((v : ℤ) + 1) : ℤ) : ℝ)| ≤ j := fun {v j} h => by
    rw [← Int.cast_abs, abs_neg, abs_of_nonneg (by omega)]
    exact_mod_cast h
  have height_bound_10 : ((L.U ^ 13 : ℕ) : ℝ) ≤ Real.exp L.x := by exact_mod_cast ae_exists_of_split_prod
  obtain ⟨C₀, hC₀⟩ := full L hN Z w o top bot y (fun v => g (-((v : ℕ) + 1))) c _ jacobian_u_bound_exp.order C_r2_times_combined_plus_T_pow uniform_height_bound_for_genus_at_least_two obj
    (M.mono rep le_rfl fun P hP h => ⟨h.1, fun v => label P hP h _
      ((node v.2).trans (height_bound_10.trans (Real.exp_le_exp.2 (by linarith))))⟩)
  obtain ⟨boolean_component_pair, lie_algebra_data_2⟩ := hC₀ s (by linarith) fun v boolean_component_weight => off _ (by exact_mod_cast node boolean_component_weight)
  obtain ⟨y', obj', aeval_support_subset_expansion⟩ := finish L hN Z Z id _ _ (index_indicator o) (C₀.box_sum_over_finite_set s) 1 ((L.U ^ 13 : ℕ) : ℝ≥0) ((L.U : ℝ) ^ 32 * L.top)
    (c * L.ε + L.ε / 2) _ (Nat.cast_pos.2 (lt_of_lt_of_le (by omega) un.weight.2.2.1)) boolean_component_pair.1
    (boolean_component_pair.2.2.trans_eq (by push_cast; ring)) (M.mono lie_algebra_data_2 le_rfl fun P hP h =>
      ⟨h.1, fun E hE => (h.2 E ⟨hE.1, hE.2.trans (by linarith)⟩).trans_eq (by push_cast; ring)⟩) (height_bind_le _ le_rfl) indexed_family_indep.1 joint_condition_transfer
    shift_matrix_factorization card (weights.trans h_sum_le_lu)
  have h_sup_le : L.S.main_arithmetic_geometry_results y := low (R := 1) (by rwa [one_mul]) (by omega) (by linarith)
  have h_right_2 : L.S.main_arithmetic_geometry_results y' := low (R := 1) (by rwa [one_mul]) (by omega) khatri_rao_transpose
  have ny := abs_le.1 (metric L.S Z _ _ _ y y _ _ _ _ _ (height_bind_le _ (by linarith)) h_sup_le h_sup_le rep rep (by linarith)).2.2.1
  have abs_le_metric := abs_le.1 (metric L.S Z _ _ _ y' y' _ _ _ _ _ (height_bind_le _ (by linarith)) h_right_2 h_right_2 aeval_support_subset_expansion aeval_support_subset_expansion (by linarith)).2.2.1
  have sne : s ≠ 0 := by simpa using off 0 (by positivity)
  obtain ⟨q, q_property, qx, distance_bound_for_approximants_probabilistic_independence_bounds, twist⟩ := aux L hN Z z w o top bot y y' g (fun v : Fin (K + 2) => -((v : ℕ) + 1)) s Y c indexed_family_indep
    ⟨jacobian_u_bound_exp.card, jacobian_u_bound_exp.tower_one_lower_bound, jacobian_u_bound_exp.order, jacobian_u_bound_exp.sum, le_trans (by simp) jacobian_u_bound_exp.ht, le_of_add_le_right jacobian_u_bound_exp.finsupp_of_tuple⟩
    (le_of_add_le_left jacobian_u_bound_exp.finsupp_of_tuple) uniform_height_bound_for_genus_at_least_two obj rep distance_pair_transfer hY (by simpa using un.weight.2.2.1) (fun v =>
      ⟨neg_dvd.2 (by exact_mod_cast Nat.dvd_factorial (Nat.succ_pos v) (le_trans v.2 un.weight.2.2.1)), by
        refine (mul_le_mul ((node (v.2.trans_le un.weight.2.2.1)).trans height_bound_10) ae_exists_of_split_prod (by positivity) (Real.exp_pos _).le).trans ?_
        rw [← Real.exp_add, Real.exp_le_exp]
        linarith⟩) obj' (by linarith [abs_le_metric.2]) sne (by linarith)
  have q_bracket_bound : (1 : ℝ) < (q : ℕ) := by exact_mod_cast q.2.one_lt
  obtain ⟨m, m0, lo, hi⟩ := exists_power_in_interval (a := NumberField.house (s : A.F)) q_bracket_bound ((le_max_right 1 _).trans_eq
    (Real.exp_log (one_pos.trans_le (le_max_left _ _))).symm) (Real.one_le_exp s0)
  have field_holds_lipschitz_homomorphism_fiber_function : ((K + 2 : ℕ) : ℝ) * ((q : ℕ) : ℝ) ^ m ≤ Real.exp Y := by
    have a := mul_le_mul ae_exists_of_option (mul_le_mul_of_nonneg_right ((Real.log_le_iff_le_exp (by linarith)).1 qx)
      (Real.exp_pos (log_house s)).le) (by positivity) (Real.exp_pos _).le
    rw [← Real.exp_add, ← Real.exp_add] at a
    refine le_trans ((mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg _)).trans_eq ?_) (a.trans (Real.exp_le_exp.2 (by linarith)))
    exact (mul_assoc _ _ _).symm.trans (congrArg (· * _) (mul_comm _ _))
  have nilpotent_vector_in_span : ∀ v : Fin (K + 2), |((-(((v : ℕ) : ℤ) + 1) : ℤ) : ℝ)| * ((q : ℕ) : ℝ) ^ m ≤ Real.exp Y := fun v =>
    (mul_le_mul_of_nonneg_right (node v.2) (by positivity)).trans field_holds_lipschitz_homomorphism_fiber_function
  have map_int_poly_to_rat : m * Real.log (q : ℕ) ≤ 2 * L.J := by
    rw [← Real.log_pow, Real.log_le_iff_le_exp (by positivity)]
    exact ((le_mul_of_one_le_left (by positivity) (by push_cast; linarith)).trans field_holds_lipschitz_homomorphism_fiber_function).trans (Real.exp_le_exp.2 hY)
  have h_log_nonneg_9 : 0 ≤ m * Real.log (q : ℕ) := mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
  obtain ⟨valuation_bound_10, Z_satisfies_relation⟩ := twist m m0
  obtain ⟨N, norm_times_unit⟩ : ∃ N : Fin (K + 2) → ℤ, N = fun v : Fin (K + 2) => -(((v : ℕ) : ℤ) + 1) := ⟨_, rfl⟩
  have triangular_action_conditions : ∀ v, N v ≠ 0 := fun v => by rw [norm_times_unit]; simp only; omega
  have valuation_integrality_criterion : ∀ v, |((N v * ((q : ℕ) ^ m : ℕ) : ℤ) : ℝ)| ≤ Real.exp Y := fun v => by
    rw [Int.cast_mul, abs_mul, Int.cast_natCast, Nat.abs_cast, Nat.cast_pow, norm_times_unit]
    exact nilpotent_vector_in_span v
  choose p span_power close using exists_scaled_approximation fin scaled_ker_projection un.weight.2.2.2 (K := K)
  obtain ⟨G, hG⟩ : ∃ G : Fin (K + 2) → exists_renaming_subgroup, G = fun v => g (N v * ((q : ℕ) ^ m : ℕ)) := ⟨_, rfl⟩
  obtain ⟨C⟩ := L.S.f_prime_additive.base_structure_exists.sieve_bilinear_field (K + 2) L.ρ (K + 2) N (fun v => G v • p v)
    (fun v v' h => Fin.ext (by rw [norm_times_unit] at h; simp only at h; omega)) (fun v => by rw [norm_times_unit]; exact_mod_cast node v.2) (by omega)
    fun v => ⟨(span_power v).1.map_submodule_by_linear _, asymptotic_bounds_and_scaling.group_action_preserves_bounded (span_power v).2.1 _⟩
  have h_sum_d_bound : ∑ v, A.D (G v • p v) ≤ k * A.D y := by
    refine (Finset.sum_le_sum fun v _ => (A.degree_invariant_under_torsor (G v) (span_power v).1).trans_le (span_power v).2.2).trans_eq ?_
    rw [← Finset.sum_mul, weight_nnratio_sum, eval_poly_mv_at]
  have ne : ∀ v, s ≠ N v * ((q : ℕ) ^ m : ℕ) := fun v => not_integer_multiple (pow_pos q.2.pos m) (triangular_action_conditions v) (by exact_mod_cast lo)
  have bound_scaled_by_degree := mul_le_mul_of_nonneg_left obj.2.2 (Nat.cast_nonneg (α := ℝ) k)
  have good := M.and rep (diophantine_approximation_main_diophantine_approximation_parameters_2 density_zero_filter house hN un C q.2.pos qx (h_sum_d_bound.trans bound_scaled_by_degree) (by linarith) ne fun v =>
    (valuation_integrality_criterion v).trans (Real.exp_le_exp.2 hY))
  obtain ⟨h_elimination_result, elimination_result⟩ := hN.submodule_map_sum_elim_zero.1.fin C s _ ne (pow_pos q.2.pos m)
  have close' : ∀ v, dist (G v • p v) (weight_nnratio v • G v • y) ≤ 2 := fun v => by
    rw [show (weight_nnratio v • G v • y : A.M.F) = G v • weight_nnratio v • y from (A.toadmissible_structure_entropy_decomposition_determinant.action_commutes_with_smul _ _ _).symm, _root_.dist_smul]
    exact close v
  have select_by_onepoint : ∀ P ∈ L.S.W, L.S.ratfunc_eval_and_deriv_pair P Z w (index_indicator o) y (c * L.ε) (100 * L.π) → ∀ E, good_polynomial_condition_approximation_framework ((P.1 : ℕ) ^ n) Z E (90 * L.π) →
      (Function.Injective fun v => (N v : ZMod P.1)) ∧ (∀ v, dist (A.field_map P (G v • y))
        (L.S.scaled_y0 (modified_weights top bot (fun _ => (N v : A.main_hypotheses_bundle_automorphic_transfer_framework_2) * ((q : ℕ) ^ m : ℕ)) w) (index_indicator o) P E) ≤ c * L.ε) ∧
      ∀ v, dist (A.field_map P (G v • p v)) (weight_nnratio v • A.field_map P (G v • y)) ≤ 2 := fun P hP h E hE => by
    refine ⟨norm_times_unit ▸ function_injective ?_, fun v => ?_, fun v => ?_⟩
    · have := hN.low.2.2.2.trans_le (L.S.hP P hP).1
      have := un.weight.2.2.1
      omega
    · have := (label P hP h _ (valuation_integrality_criterion v)).2 E ⟨hE.1, hE.2.trans (by linarith)⟩
      rw [Int.cast_mul, Int.cast_natCast] at this
      rw [hG]
      exact this
    · rw [← masking_structure.proj_smul_x]
      exact ((masking_structure.map_is_lipschitz_one_lattice_configuration_box_element P).dist_le_mul _ _).trans (by rw [NNReal.coe_one, one_mul]; exact close' v)
  have h_hom_structure : L.S.multiplicative_homomorphism_structure Z (modified_weights top bot (fun _ => s) w) ((k : ℝ≥0) • index_indicator o) (of_mem_x C s ((q : ℕ) ^ m))
      ((k : ℝ≥0) * (c * L.ε + L.ε / 2)) (90 * L.π) (c * L.μ₁ + L.μ₁) :=
    M.mono good le_rfl fun P hP ⟨h, t, unit, ht, nodes, hx⟩ => ⟨frames P hP h.1 s, fun E hE => by
      obtain ⟨inj, l₁, l₂⟩ := select_by_onepoint P hP h E hE
      have := dist_bound_via_approximation_diophantine_approximation_parameters l₁ l₂ hx inj (((lift_additivity_formula L.S P w E top bot o hP h.1 hE.1 uniform_height_bound_for_genus_at_least_two jacobian_u_bound_exp.order).fibre K _ N weight_nnratio s t
        unit ht inj nodes (if_pos (by simp)) (if_pos (by simp)) fun v => by unfold weight_nnratio; split_ifs <;> norm_num).trans
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (order_count_bound.trans projective_bounded_module) zero_le_two)))
      rw [vertex_budget_sum, ← eval_poly_mv_at] at this
      rw [algebraic_cocycle_data.scaled_y0, (L.S.cont P hP).derivation_orbit_set.smul E _ k _ hE.1 (frames P hP h.1 s), NNReal.coe_natCast]
      exact this.trans (by linarith [un.valuation_subring_triple_property.2.2])⟩
  obtain ⟨P, hP, ⟨⟨h, t, unit, ht, nodes, hx⟩, h'⟩, us⟩ := M.sieve_bilinear_field (M.and (M.and good aeval_support_subset_expansion)
    (M.unit s (2 * L.J) sne ((house s 0).2.1.trans (by linarith)))) (by linarith)
  obtain ⟨E, hE⟩ := height_bind_le (90 * L.π) (by linarith) P hP
  have h_k_exists_3 : good_polynomial_condition_approximation_framework ((P.1 : ℕ) ^ n) Z E (100 * L.π) := ⟨hE.1, hE.2.trans (by linarith)⟩
  obtain ⟨inj, l₁, l₂⟩ := select_by_onepoint P hP h E hE
  have f_prime_additive := lift_additivity_formula L.S P w E top bot o hP h.1 hE.1 uniform_height_bound_for_genus_at_least_two jacobian_u_bound_exp.order
  have hr := fun t => ((point L.S P _ E hP (frames P hP h.1 t) hE.1).metric (index_indicator o) (index_indicator o)).2
  have hm : entropy_decomposition_determinant.lift_sum_formula (A.M.Sub Unit) = 1 := A.lift_sum_formula
  have exists_structure_with_range_property : ∀ (a : exists_renaming_subgroup) (x : A.M.F), p_adic_norm_formula (a • x) = p_adic_norm_formula x := fun a x =>
    (pow_left_inj₀ (norm_nonneg_normed_cone_structure_3 _) (norm_nonneg_normed_cone_structure_3 _) two_ne_zero).1 (by rw [← norm_sq_eq_sq_norm, ← norm_sq_eq_sq_norm]; exact A.toadmissible_structure_entropy_decomposition_determinant.invariant_under_group_action_admissible_group_action_3 a x x)
  have lower := norm_inequality_with_mean_zero (fun v => (l₁ v).trans (show _ ≤ L.U * L.ε by linarith)) l₂ hx unit_factor_two height_zero_real small
    (fun v => (masking_structure.map_preserves_lattice_configuration_box_element_4 P _).trans (exists_structure_with_range_property _ y)) (fun v => (hr _).1) (hr s).1 (hr s).2.1
    (f_prime_additive.base_structure_exists _ _ N _ s t unit ht inj nodes)
  rw [← lift_proj_commutes, masking_structure.map_preserves_lattice_configuration_box_element_4] at lower
  have upper : p_adic_norm_formula (of_mem_x C s ((q : ℕ) ^ m)).is_rat_of ≤ k * (h_mu_property L.S (index_indicator o) 0 + L.U * L.ε) := by
    have d := dist_bound_via_approximation_diophantine_approximation_parameters l₁ l₂ hx inj ((f_prime_additive.fibre K _ N weight_nnratio s t unit ht inj nodes (if_pos (by simp))
      (if_pos (by simp)) fun v => by unfold weight_nnratio; split_ifs <;> norm_num).trans
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (order_count_bound.trans projective_bounded_module) zero_le_two)))
    have three_way_shifted_sum : p_adic_norm_formula (A.field_map P (of_mem_x C s ((q : ℕ) ^ m))) ≤ _ + normed_smul_metric_space.p_adic_norm_formula ((∑ v : Fin (K + 2), weight_nnratio v) •
      L.S.scaled_y0 (modified_weights top bot (fun _ => s) w) (index_indicator o) P E) := dist_triangle _ _ 0
    rw [masking_structure.map_preserves_lattice_configuration_box_element_4, norm_smul_nnreal, (hr s).1] at three_way_shifted_sum
    rw [vertex_budget_sum, ← eval_poly_mv_at] at d
    rw [vertex_budget_sum, NNReal.coe_natCast] at three_way_shifted_sum
    linarith [step_function_structure_entropy_decomposition_determinant.le_R hm (of_mem_x C s ((q : ℕ) ^ m)), un.valuation_subring_triple_property.2.2,
      mul_le_mul_of_nonneg_left (show c * L.ε + L.ε / 2 ≤ L.U * L.ε by linarith) (Nat.cast_nonneg (α := ℝ) k)]
  have polynomial_norm_bound_matrix_norm_nilpotence_and_rational_coefficients : ∑ v, p_adic_norm_formula (G v • p v).is_rat_of ≤ (2 + K / 2) * p_adic_norm_formula y + 2 * (K + 2) := by
    refine (Finset.sum_le_sum (g := fun v : Fin (K + 2) => (weight_nnratio v : ℝ) * p_adic_norm_formula y + 2) fun v _ => ?_).trans_eq ?_
    · have three_way_shifted_sum : p_adic_norm_formula (p v) ≤ _ + normed_smul_metric_space.p_adic_norm_formula (weight_nnratio v • y) := dist_triangle (p v) (weight_nnratio v • y) 0
      rw [norm_smul_nnreal] at three_way_shifted_sum
      linarith [step_function_structure_entropy_decomposition_determinant.le_R hm (G v • p v), exists_structure_with_range_property (G v) (p v), close v]
    · rw [Finset.sum_add_distrib, ← Finset.sum_mul, weight_nnratio_sum]
      simp
      ring
  have prod := inner_product_distance_bound P (e := L.U * L.ε) ((h.2 E h_k_exists_3).trans (by linarith)) ((h'.2 E h_k_exists_3).trans (by linarith))
    ((point L.S P _ E hP h.1 hE.1).metric (index_indicator o) (index_indicator o)).2.2.1
  have gram_result := f_prime_additive.gram s us
  simp only [show modified_weights top bot (fun _ => (0 : A.main_hypotheses_bundle_automorphic_transfer_framework_2)) w = w by funext α l; simp [modified_weights]] at gram_result
  rw [gram_result, (hr s).1] at prod
  obtain ⟨h_small_2, h_small⟩ := un.small
  have μ₀ : 0 ≤ nonzero_order_count top o * L.S.κ := mul_nonneg (Nat.cast_nonneg _) kappa_injective
  generalize nonzero_order_count top o * L.S.κ = μ at *
  generalize h_mu_property L.S (index_indicator o) 0 = r at order_count_bound small h_small_bound error_bound_expression_approximation_error_bounds_3_3 holds_scheme_height_bounds height_zero_real ny lower upper prod
  have e1 : 0 ≤ L.U * L.ε := by linarith
  have re := mul_le_mul_of_nonneg_right (show r ≤ L.U * L.S.lam by linarith) e1
  have h_norm_bound_39 := mul_le_mul_of_nonneg_right (show p_adic_norm_formula y.is_rat_of ≤ L.U * L.S.lam by linarith [ny.2]) e1
  have p₁ : 0 ≤ (L.S.lam : ℝ) ^ 2 / (L.U : ℝ) ^ 3 := by positivity
  have p₂ : 0 ≤ K * (L.U * L.ε) ^ 2 := by positivity
  have p₃ := mul_nonneg height_zero_real.le e1
  have power_param := product_bound_via_chain (S := ∑ v, p_adic_norm_formula (G v • p v).is_rat_of) (G := μ + K * (L.U * L.ε) ^ 2 + r * (5 * (L.U * L.ε)))
    (lam := 2 * r) (κ₁ := μ + (L.S.lam : ℝ) ^ 2 / L.U / 10) (norm_nonneg_normed_cone_structure_3 _) (Nat.cast_nonneg k) e1 (by linarith) (by linarith)
    upper (by linarith [mul_le_mul_of_nonneg_right polynomial_norm_bound_matrix_norm_nilpotence_and_rational_coefficients height_zero_real.le, mul_le_mul_of_nonneg_left h_small height_zero_real.le]) (by linarith)
    (by linarith) (by linarith)
  have law := fun (x : A.M.F) R f l => (hN.submodule_map_sum_elim_zero.1.power_param C q m R s x f l (by have := un.weight.2.2.1; omega) triangular_action_conditions
    distance_bound_for_approximants_probabilistic_independence_bounds.pow_right lo).trans (show _ ≤ _ + (m * Real.log (q : ℕ) * (k * (μ + (L.S.lam : ℝ) ^ 2 / L.U / 10)) + L.h) by
      rw [add_assoc, add_assoc]
      exact add_le_add le_rfl (add_le_add (mul_le_mul_of_nonneg_left power_param h_log_nonneg_9) errs))
  have matrix_right_inverse : (1 : ℝ) ≤ k := by linarith
  have uniform_zero_bound_2 := mul_le_mul_of_nonneg_right matrix_right_inverse h0
  have main_arith_result_3 : L.S.main_arithmetic_geometry_results (of_mem_x C s ((q : ℕ) ^ m)) := by
    have flat := law (((0 : ℕ) : ℝ≥0) • y) _ (fin.smul _) (scaled_ker_projection.smul 0)
    simp only [masking_structure.dual_weighted_def, Nat.cast_zero, normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3, theory_with_continuous_lub.norm_zero_eq_zero_integer_to_real_norm_bounds, theory_with_continuous_lub.b_at_origin_is_zero, mul_zero, sub_zero] at flat
    refine low ⟨h_elimination_result, elimination_result, flat⟩ le_rfl ?_
    have a := mul_le_mul_of_nonneg_left ((mul_le_mul map_int_poly_to_rat (show μ + (L.S.lam : ℝ) ^ 2 / L.U / 10 ≤ 2 * r ^ 2 by linarith)
      (by linarith) (by linarith)).trans holds_scheme_height_bounds) (Nat.cast_nonneg (α := ℝ) k)
    linarith [mul_le_mul_of_nonneg_left diophantine_approximation_and_covering (Nat.cast_nonneg (α := ℝ) k),
      mul_le_mul_of_nonneg_left hT (Nat.cast_nonneg (α := ℝ) k)]
  have h_main_result_17 : L.S.main_arithmetic_geometry_results ((k : ℝ≥0) • y') := low ⟨obj'.1.smul _, obj'.2.1.smul k, le_rfl⟩ un.weight.2.1 (by
    rw [← A.d_invariant_under _ 0, A.D_smul_eq, NNReal.coe_natCast]
    exact mul_le_mul_of_nonneg_left obj'.2.2 (Nat.cast_nonneg _))
  have reduced_matrix_construction := (abs_le.1 (metric L.S Z _ _ _ _ _ _ _ _ _ _ (height_bind_le _ (by linarith)) main_arith_result_3 h_main_result_17 h_hom_structure (M.mono aeval_support_subset_expansion le_rfl
    fun P hP h => (move L.S P Z _ _ y' _ _ hP ⟨h.1, fun E hE => h.2 E ⟨hE.1, hE.2.trans (by linarith)⟩⟩).smul k)
    (by linarith)).1).2
  rw [(gram L.S _ 0).2.2, sub_zero, NNReal.coe_natCast] at reduced_matrix_construction
  have total := hypothesis_single_2_2 q y y' _ _ G weight_nnratio m _ _ (5 * (L.U * L.ε)) 2 _ (law ((m : ℝ≥0) • y) _ (fin.smul _) (scaled_ker_projection.smul m)) rfl
    close' (fun v => by rw [hG, norm_times_unit, Nat.cast_pow]; exact Z_satisfies_relation v (nilpotent_vector_in_span v)) (by
      rw [vertex_budget_sum, NNReal.coe_natCast]
      have a := mul_le_mul_of_nonneg_left (show c * L.ε + L.ε / 2 + (c * L.ε + L.ε / 2 + L.ε / 2) + 1 ≤ 5 * (L.U * L.ε) by
        linarith) (Nat.cast_nonneg (α := ℝ) k)
      linarith [hN.low.2.2.1]) valuation_bound_10
  rw [vertex_budget_sum, NNReal.coe_natCast, Fintype.card_fin] at total
  have bracket : k * (fin_sum_inclusion y.is_rat_of y'.is_rat_of + (L.S.lam : ℝ) ^ 2 / (L.U : ℝ) ^ 3 - p_adic_norm_formula y.is_rat_of ^ 2 + 2 * (5 * (L.U * L.ε)) * p_adic_norm_formula y.is_rat_of) +
      (K + 2 : ℕ) * 2 * p_adic_norm_formula y.is_rat_of ≤ k * (-μ + (L.S.lam : ℝ) ^ 2 / L.U / 10) := by
    have sq' := pow_le_pow_left₀ (show 0 ≤ r - L.U * L.ε by linarith) (show _ ≤ p_adic_norm_formula y.is_rat_of by linarith [ny.1]) 2
    have a : ((K + 2 : ℕ) : ℝ) * 2 * p_adic_norm_formula y.is_rat_of ≤ k * (p_adic_norm_formula y.is_rat_of * (L.U * L.ε)) := by
      refine (mul_le_mul_of_nonneg_right (show _ ≤ L.U * L.ε by push_cast; linarith) (norm_nonneg_normed_cone_structure_3 _)).trans ?_
      exact (mul_comm _ _).trans_le (le_mul_of_one_le_left (mul_nonneg (norm_nonneg_normed_cone_structure_3 _) e1) matrix_right_inverse)
    refine (add_le_add le_rfl a).trans ((mul_add _ _ _).symm.trans_le (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)))
    linarith [sq_nonneg (L.U * L.ε)]
  have height : A.D (of_mem_x C s ((q : ℕ) ^ m)) ≤ (k : ℝ≥0) * (L.S.κ * D + (c + 1 : ℕ) * L.lift_scale_factor + (c + 1 : ℕ) * L.h) := by
    have a := mul_le_mul_of_nonneg_left bracket h_log_nonneg_9
    have b := mul_le_mul_of_nonneg_right map_int_poly_to_rat (show 0 ≤ k * ((L.S.lam : ℝ) ^ 2 / L.U) by positivity)
    have e : k * L.lift_scale_factor = L.J * (k * ((L.S.lam : ℝ) ^ 2 / L.U)) := by rw [auxiliary_structure_sieve_bilinear_intersection_axioms.lift_scale_factor]; ring
    push_cast
    linarith [mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg (α := ℝ) k), mul_nonneg (Nat.cast_nonneg (α := ℝ) k) un_height_component]
  obtain ⟨x, x_exists, h_result_11⟩ := finish L hN Z Z id _ _ (index_indicator o) _ 1 k _ _ _ (by exact_mod_cast one_pos.trans_le matrix_right_inverse) h_elimination_result height
    h_hom_structure (height_bind_le _ le_rfl) indexed_family_indep.1 joint_condition_transfer shift_matrix_factorization card (weights.trans h_sum_le_lu)
  refine ⟨x, x_exists, ?_⟩
  rwa [show c * L.ε + L.ε / 2 + L.ε / 2 = ((c + 1 : ℕ) : ℝ) * L.ε by push_cast; ring,
    show c * L.μ₁ + L.μ₁ = ((c + 1 : ℕ) : ℝ) * L.μ₁ by push_cast; ring] at h_result_11

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
