module

public import Proofs.weighted_triple_shift_equivariance

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.weighted_triple_approximation
open normed_smul_metric_space sieve_projection_bounds

structure approximation_condition_weighted_triple_approximation (s : Sc) (m q q' : ℕ) [NeZero m] [NeZero q] [NeZero q'] : Prop where
  two : 2 ≤ q
  exists_equiv_pair_condition : 2 ≤ q'
  implies_sieve_eventually : ∀ X : product_finite_type → ZMod q, uniform_random_variable X → ∃ E : product_finite_type → ZMod m, uniform_random_variable E ∧ probability_x (fun ω => E ω ≠ int_to_zmod_reduction m (zmod_to_int_lift X) ω) ≤ 2 * s.J⁻¹ ^ 5
  invariant_submodule_complement : ∀ Y : product_finite_type → ZMod q', uniform_random_variable Y → ∃ E : product_finite_type → ZMod m, uniform_random_variable E ∧ probability_x (fun ω => E ω ≠ int_to_zmod_reduction m (zmod_to_int_lift Y) ω) ≤ 2 * s.J⁻¹ ^ 5
  wrap : (6 * q' : ℝ) / q ≤ s.J⁻¹ ^ 5
  share : 8 * s.J⁻¹ ^ 5 ≤ s.J⁻¹ ^ 4

theorem lift_preserves_property_weighted_triple_approximation {q : ℕ} (X : product_finite_type → ZMod q) : measurable_wrt (zmod_to_int_lift X) X := by main_implication_chain_3_holds_equivalence_block_matrix_properti

section Box
variable {s : Sc} {m q q' : ℕ} [NeZero m] [NeZero q] [NeZero q'] (B : Box q q')
abbrev linear_combination_def_weighted_triple_approximation (v : ℕ) : product_finite_type → ZMod q := loc_rename (B.g v) B.X
omit [NeZero q] [NeZero q'] in
theorem linear_comb_preserves_property {Δ : Type} {Z : product_finite_type → Δ} (hX : measurable_wrt B.X Z) (hY : measurable_wrt B.Y Z) (v : ℕ) : measurable_wrt (linear_combination_def_weighted_triple_approximation B v) Z :=
  fun ω ω' e => by simp only [linear_combination_def_weighted_triple_approximation, B.variable_inl, shift_label, zmod_to_int_lift, hX ω ω' e, hY ω ω' e]
omit [NeZero q] [NeZero q'] in
theorem commutator_property (v : ℕ) : measurable_wrt (prod_mk_2 B.X B.Y) (prod_mk_2 B.Y (linear_combination_def_weighted_triple_approximation B v)) := fun ω ω' e => by
  obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
  simp only [linear_combination_def_weighted_triple_approximation, B.variable_inl, shift_label, zmod_to_int_lift, e₁, add_left_inj] at e₂
  exact Prod.ext e₂ e₁
omit [NeZero q] [NeZero q'] in
theorem action_preserves_fixed_point {X : Type} [MulAction equiv_relabeling_as_monodromy_matrix X] {z : X} (hz : stabilizer_of_fixed_point (prod_mk_2 B.X B.Y) z) (v : ℕ) :
    stabilizer_of_fixed_point (prod_mk_2 B.X B.Y) (B.g v • z) := (hz.smul (B.g v)).mono
  (indep_pair_projection (linear_comb_preserves_property B (relation_left_projection _ _) (relation_right_projection _ _) v) 
    (measurable_wrt_trans (fun ω ω' e => (congrFun (B.variable_inl_shifted v) ω).trans (e.trans (congrFun (B.variable_inl_shifted v) ω').symm)) (relation_right_projection _ _)))
omit [NeZero q] [NeZero q'] in
theorem group_action_additive_shift {g : equiv_relabeling_as_monodromy_matrix} {X₀ : product_finite_type → ZMod q} (hX : loc_rename g B.X = fun ω => B.X ω + X₀ ω) (hY : loc_rename g B.Y = B.Y)
    (v : ℕ) : loc_rename g (linear_combination_def_weighted_triple_approximation B v) = fun ω => linear_combination_def_weighted_triple_approximation B v ω + X₀ ω := funext fun ω => by
  have e₁ : B.X (g.1.symm ω) = B.X ω + X₀ ω := congrFun hX ω
  have e₂ : B.Y (g.1.symm ω) = B.Y ω := congrFun hY ω
  rw [linear_combination_def_weighted_triple_approximation, B.variable_inl]
  simp only [loc_rename, Function.comp_apply, shift_label, zmod_to_int_lift, e₁, e₂]
  ring

variable (h : approximation_condition_weighted_triple_approximation s m q q')
include h
theorem approximation_condition_weighted_triple_approximation.commutator_satisfies (v : ℕ) : uniform_random_variable (prod_mk_2 (linear_combination_def_weighted_triple_approximation B v) B.Y) := by
  have := (B.pair_AD_satisfies h.two h.exists_equiv_pair_condition).loc_rename (B.g v)
  rwa [show loc_rename (B.g v) (prod_mk_2 B.X B.Y) = prod_mk_2 (linear_combination_def_weighted_triple_approximation B v) (loc_rename (B.g v) B.Y) from rfl, B.variable_inl_shifted] at this
theorem approximation_condition_weighted_triple_approximation.inverse_power_nonneg : 0 ≤ s.J⁻¹ ^ 5 := le_trans (by positivity) h.wrap
theorem approximation_condition_weighted_triple_approximation.small_v_discrepancy_bound {v : ℕ} (frame_derivative_formula : v ≤ 6) :
    probability_x (fun ω => zmod_to_int_lift (linear_combination_def_weighted_triple_approximation B v) ω ≠ zmod_to_int_lift B.X ω + v * zmod_to_int_lift B.Y ω) ≤ s.J⁻¹ ^ 5 := by
  obtain ⟨prob_indep_bound, -, i⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 (B.pair_AD_satisfies h.two h.exists_equiv_pair_condition)
  rw [linear_combination_def_weighted_triple_approximation, B.variable_inl]
  refine (entropy_decomposition_determinant.probabilistic_independence_bounds.small_v_discrepancy_bound prob_indep_bound (indep_trans_right i (by main_implication_chain_3_holds_equivalence_block_matrix_properti)) (m := 6 * q') fun ω => ?_).trans h.wrap
  rw [Int.cast_mul, abs_mul, Int.cast_natCast, Nat.abs_cast]
  exact mul_le_mul (by exact_mod_cast frame_derivative_formula) (int_lift_abs_le_q _ ω) (abs_nonneg _) (by norm_num)
theorem approximation_condition_weighted_triple_approximation.combined_approximation_bound_weighted_triple_approximation {E₁ E₂ : product_finite_type → ZMod m} {a b : ℝ} (h₁ : probability_x (fun ω => E₁ ω ≠ int_to_zmod_reduction m (zmod_to_int_lift B.X) ω) ≤ a)
    (h₂ : probability_x (fun ω => E₂ ω ≠ int_to_zmod_reduction m (zmod_to_int_lift B.Y) ω) ≤ b) {v : ℕ} (frame_derivative_formula : v ≤ 6) :
    probability_x (fun ω => span_scaled_element E₁ E₂ v ω ≠ int_to_zmod_reduction m (zmod_to_int_lift (linear_combination_def_weighted_triple_approximation B v)) ω) ≤ a + b + s.J⁻¹ ^ 5 :=
  prob_union_bound_modular_update_probability_2 (outer_measure_union_bound_sieve_projection_bounds_2 h₁ h₂) (h.small_v_discrepancy_bound B frame_derivative_formula) fun ω e e' => by
    simp only [not_or, not_not, int_to_zmod_reduction] at e e' ⊢
    simp [span_scaled_element, e.1, e.2, e']
theorem approximation_condition_weighted_triple_approximation.mismatch_bound_for_composed_eval {E E₂ : product_finite_type → ZMod m} {a b : ℝ} (h₁ : probability_x (fun ω => E ω ≠ int_to_zmod_reduction m (zmod_to_int_lift (linear_combination_def_weighted_triple_approximation B 6)) ω) ≤ a)
    (h₂ : probability_x (fun ω => E₂ ω ≠ int_to_zmod_reduction m (zmod_to_int_lift B.Y) ω) ≤ b) :
    probability_x (fun ω => span_scaled_element E E₂ (-6) ω ≠ int_to_zmod_reduction m (zmod_to_int_lift B.X) ω) ≤ a + b + s.J⁻¹ ^ 5 :=
  prob_union_bound_modular_update_probability_2 (outer_measure_union_bound_sieve_projection_bounds_2 h₁ h₂) (h.small_v_discrepancy_bound B le_rfl) fun ω e e' => by
    simp only [not_or, not_not, int_to_zmod_reduction] at e e' ⊢
    simp [span_scaled_element, e.1, e.2, e']
theorem approximation_condition_weighted_triple_approximation.group_action_preserves_good_at_point {E : product_finite_type → ZMod m} {v : ℕ} (hE : zmod_equidistribution_main s E (zmod_to_int_lift (linear_combination_def_weighted_triple_approximation B v))) : zmod_equidistribution_main s (loc_rename (B.g v)⁻¹ E) (zmod_to_int_lift B.X) := by
  have := hE.loc_rename ((indep_pair_iff_probabilistic_independence_bounds_2.1 (h.commutator_satisfies B v)).1.1.pair_is_dependent (lift_preserves_property_weighted_triple_approximation _)) (B.g v)⁻¹
  rwa [show loc_rename (B.g v)⁻¹ (zmod_to_int_lift (linear_combination_def_weighted_triple_approximation B v)) = zmod_to_int_lift (loc_rename (B.g v)⁻¹ (linear_combination_def_weighted_triple_approximation B v)) from rfl, group_action_inverse_compose] at this
theorem approximation_condition_weighted_triple_approximation.bY_is_local : Loc (zmod_to_int_lift B.Y) := (B.pair_AD_satisfies h.two h.exists_equiv_pair_condition).1.pair_is_dependent (by main_implication_chain_3_holds_equivalence_block_matrix_properti)
theorem approximation_condition_weighted_triple_approximation.group_action_preserves_good_at_bY {E : product_finite_type → ZMod m} (hE : zmod_equidistribution_main s E (zmod_to_int_lift B.Y)) (v : ℕ) : zmod_equidistribution_main s (loc_rename (B.g v)⁻¹ E) (zmod_to_int_lift B.Y) := by
  have := hE.loc_rename (h.bY_is_local B) (B.g v)⁻¹
  rwa [show loc_rename (B.g v)⁻¹ (zmod_to_int_lift B.Y) = zmod_to_int_lift (loc_rename (B.g v)⁻¹ B.Y) from rfl,
    show loc_rename (B.g v)⁻¹ B.Y = B.Y from (congrArg _ (B.variable_inl_shifted v).symm).trans (group_action_inverse_compose _ _)] at this
end Box

theorem index_v_le_six (v : Fin 3) : degree_triple v ≤ 6 := by revert v; decide
theorem good_functions_agree_mostly {s : Sc} {m : ℕ} [NeZero m] {E E' : product_finite_type → ZMod m} {V : product_finite_type → ℤ} (h : zmod_equidistribution_main s E V) (h' : zmod_equidistribution_main s E' V) :
    probability_x (fun ω => E ω ≠ E' ω) ≤ 2 * s.J⁻¹ ^ 4 :=
  two_mul (s.J⁻¹ ^ 4) ▸ prob_union_bound_modular_update_probability_2 h.2 h'.2 fun _ e e' => not_not.2 ((not_not.1 e).trans (not_not.1 e').symm)
theorem group_action_preserves_good_under_local {s : Sc} {m : ℕ} [NeZero m] {E : product_finite_type → ZMod m} {V : product_finite_type → ℤ} (h : zmod_equidistribution_main s E V) {Δ : Type}
    {Z : product_finite_type → Δ} (morphism_evaluation_at_points : Loc Z) (hV : measurable_wrt V Z) {g : equiv_relabeling_as_monodromy_matrix} (hg : loc_rename g Z = Z) : zmod_equidistribution_main s (loc_rename g E) V :=
  stabilizer_preserves_dependent hg hV ▸ h.loc_rename (morphism_evaluation_at_points.pair_is_dependent hV) g

theorem prime_components_large_eventually {C₀ : ℕ} (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in good_filter, ∀ p : divisibility_constraints_full C₀ s.J, 7 ≤ (p.1 : ℕ) := by
  filter_upwards [eventually_c_le_J 7] with s left_kernel_of_one_minus_eps p
  exact_mod_cast (left_kernel_of_one_minus_eps.trans (le_self_pow₀ (by linarith) (by omega))).trans p.2.1
theorem eventually_power_satisfaction (n C₀ : ℕ) : ∀ᶠ s : Sc in good_filter, ∀ p : divisibility_constraints_full C₀ s.J,
    valid_encoding_structure_conditional_midpoint_protocol ((p.1 : ℕ) ^ n) s.lam s.inv_sq (2 * s.J⁻¹ ^ 4) (20 * s.lam)⁻¹ s.t := by
  filter_upwards [eventually_t_le_lam_le_J, eventually_entropy_bound 1, eventually_c_le_t (n * (C₀ + 1)), lam_dominates_poly_in_t 1 2, eventually_c_le_lam 80, eventually_c_le_J 2] with
    s ⟨ht, main_result_with_hypotheses_padic_matrix_lie_algebra, h_compat_2⟩ entropy_bound_expression hn hl h80 left_kernel_of_one_minus_eps p
  have j_squared_eq_neg_one : 0 < s.J := by linarith
  have h_last_bound : 0 < s.lam := by linarith
  have hp0 : (0 : ℝ) < (p.1 : ℕ) := by exact_mod_cast p.1.2.pos
  have loc_membership : Real.log (p.1 : ℕ) ≤ (C₀ + 1) * s.t :=
    calc Real.log (p.1 : ℕ) ≤ Real.log (s.J ^ (C₀ + 1)) :=
          Real.log_le_log hp0 (p.2.2.trans (by rw [pow_succ']; gcongr))
      _ = (C₀ + 1) * s.t := by rw [Real.log_pow, Sc.t]; push_cast; ring
  have transition_coefficient_transition_coefficients : Real.log (Fintype.card (ZMod ((p.1 : ℕ) ^ n))) ≤ s.t ^ 2 := by
    rw [ZMod.card, Nat.cast_pow, Real.log_pow]
    calc n * Real.log (p.1 : ℕ) ≤ n * ((C₀ + 1) * s.t) := by gcongr
      _ ≤ s.t ^ 2 := by nlinarith
  have inv : s.J⁻¹ ≤ 1 / 2 := by rw [one_div]; gcongr
  have share : 2 * s.J⁻¹ ^ 4 ≤ s.J⁻¹ ^ 3 := by
    rw [pow_succ, mul_left_comm]
    exact mul_le_of_le_one_right (by positivity) (by linarith)
  refine ⟨h_last_bound.le, by unfold Sc.inv_sq; positivity, ?_, ⟨?_, ?_⟩, Real.sqrt_le_iff.2 ⟨by linarith, transition_coefficient_transition_coefficients⟩⟩
  · exact pow_le_one₀ (inv_nonneg.2 (by linarith [show Real.log s.J = s.t from rfl]))
      (inv_le_one_of_one_le₀ (by linarith [show Real.log s.J = s.t from rfl]))
  · exact share.trans ((pow_le_of_le_one (by positivity) (by linarith) (by norm_num)).trans inv)
  · have := entropy_bound_expression _ _ (by positivity) share (transition_coefficient_transition_coefficients.trans (by linarith))
    rw [Sc.sc_inv_lam_pow_c, pow_one, pow_one, ← le_div_iff₀' h_last_bound] at this
    calc _ ≤ 4 * (s.lam⁻¹ / s.lam) := by gcongr
      _ ≤ (20 * s.lam)⁻¹ := by field_simp; linarith
theorem sc_eventual_bounds (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in good_filter, ∀ (p : divisibility_constraints_full C₀ s.J) (k k' : ℕ), 1 ≤ k → k < k' →
    approximation_condition_weighted_triple_approximation s ((p.1 : ℕ) ^ n) (s.weight_function_sieve_bilinear_intersection_axioms n C₀ k') (s.weight_function_sieve_bilinear_intersection_axioms n C₀ k) := by
  filter_upwards [eventually_X_satisfies_property n (C₀ := C₀) (by omega), triple_bound_on_w_and_v n (C₀ := C₀) (by omega), eventually_c_le_J 18] with
    s implies_sieve_eventually ⟨_, _, base⟩ left_kernel_of_one_minus_eps p k k' hk hk'
  have hJ1 : 1 ≤ s.J := by linarith
  have low : 18 * s.J ^ 5 ≤ s.lift_to_extended_index n C₀ :=
    calc 18 * s.J ^ 5 ≤ s.J * s.J ^ 5 := by gcongr
      _ = 1 * s.J ^ 6 := by ring
      _ ≤ (2 * s.J ^ C₀) ^ (n + 3) * s.J ^ 20 := by
          gcongr
          exacts [one_le_pow₀ (by linarith [one_le_pow₀ hJ1 (n := C₀)]), by norm_num]
      _ ≤ _ := base
  have one : (1 : ℝ) ≤ s.lift_to_extended_index n C₀ := le_trans (by linarith [one_le_pow₀ hJ1 (n := 5)]) low
  have z_pow_le_gamma_bound : ∀ i, 1 ≤ i → s.lift_to_extended_index n C₀ ≤ s.weight_function_sieve_bilinear_intersection_axioms n C₀ i := fun i hi =>
    (Nat.le_self_pow (by omega) _).trans (Nat.le_add_right _ _)
  refine ⟨s.sc_lower_bound_sc_parameter_definitions _ _ _, s.sc_lower_bound_sc_parameter_definitions _ _ _, fun X hX => (implies_sieve_eventually _ X (z_pow_le_gamma_bound k' (by omega)) hX).2 p,
    fun Y hY => (implies_sieve_eventually _ Y (z_pow_le_gamma_bound k hk) hY).2 p, ?_, ?_⟩
  · have pos : (0 : ℝ) < s.weight_function_sieve_bilinear_intersection_axioms n C₀ k' := by exact_mod_cast NeZero.pos _
    rw [inv_pow, div_le_iff₀ pos, ← div_eq_inv_mul, le_div_iff₀ (by positivity), Sc.weight_function_sieve_bilinear_intersection_axioms, Sc.weight_function_sieve_bilinear_intersection_axioms]
    push_cast
    have pow : (1 : ℝ) ≤ s.lift_to_extended_index n C₀ ^ k := one_le_pow₀ one
    calc _ ≤ 6 * (3 * (s.lift_to_extended_index n C₀ : ℝ) ^ k)   * s.J ^ 5 := by gcongr; linarith
      _ = (s.lift_to_extended_index n C₀ : ℝ) ^ k * (18 * s.J ^  5) := by ring
      _ ≤ (s.lift_to_extended_index n C₀ : ℝ) ^ k * s.lift_to_extended_index n C₀ := by gcongr
      _ ≤ (s.lift_to_extended_index n C₀ : ℝ) ^ k' := by rw [←   pow_succ]; exact pow_le_pow_right₀ one hk'
      _ ≤ _ := by linarith
  · rw [pow_succ, mul_left_comm]
    exact mul_le_of_le_one_right (by positivity) (by rw [← div_eq_mul_inv, div_le_one (by linarith)]; linarith)

end entropy_decomposition_determinant.probabilistic_independence_bounds.weighted_triple_approximation
