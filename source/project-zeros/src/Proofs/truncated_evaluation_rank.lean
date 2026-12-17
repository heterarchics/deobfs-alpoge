module

public import Proofs.index_restriction_decomposition
public import Proofs.diophantine_approximation_stability
public import Proofs.galois_field_decomposition
public import Proofs.closeness_bound_constructions
public import Proofs.reduction_map_error_bounds
public import Proofs.pairwise_height_lower_bound
public import Proofs.bilinear_distance_bounds
public import Proofs.reduction_map_monotonicity
public import Proofs.reduction_map_commutes
public import Proofs.normed_cone_structure
public import Proofs.step_function_operations
public import Proofs.independent_family_props
public import Proofs.coordinate_dependence_reindex

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.approximation_existence_and_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem truncated_sum_le_full_value (E : main_structure_spectral_character_approximation L) (f : quotient_valid_sections L) (A : Finset ((L ≃ₐ[ℚ] L) × ℕ)) (τ : L ≃ₐ[ℚ] L) (j : ℕ) :
    restrict_to_finset_approximation_existence_and_bounds E f A τ j ≤ f τ j := by
  unfold restrict_to_finset_approximation_existence_and_bounds
  split_ifs <;> omega

theorem subadditivity_of_truncated_evaluations (E : main_structure_spectral_character_approximation L) (f : quotient_valid_sections L) {A : Finset ((L ≃ₐ[ℚ] L) × ℕ)}
    {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∉ A) :
    E.total_index_sum (restrict_to_finset_approximation_existence_and_bounds E f A) + E.total_index_sum (single_index_restrict E f V) ≤ E.total_index_sum f := by
  unfold main_structure_spectral_character_approximation.total_index_sum single_index_restrict restrict_to_finset_approximation_existence_and_bounds
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun τ _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  split_ifs with h1 h2 h2
  · rw [Finset.mem_singleton] at h2
    exact absurd (h2.2 ▸ h1.2) hV
  all_goals omega

theorem rank_condition_monotone_decreasing (E : main_structure_spectral_character_approximation L) {m r r' q : ℕ} (hr : r' ≤ r) (h : E.good_norm_condition m r q) : E.good_norm_condition m r' q :=
  ⟨h.1, le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right E.p.1.P.prop.pos hr)) h.2.1, h.2.2⟩

theorem singleton_index_construction (E : main_structure_spectral_character_approximation L) {q : ℕ} [NeZero q] {X : product_finite_type → vec_mod_q E.w.D q} (hX : uniform_random_variable X) :
    E.family_independence (q := fun _ : Option Empty => q) (fun _ => X) := by
  let e : vec_mod_q E.w.D q ≃ (Option Empty → vec_mod_q E.w.D q) :=
    { toFun := fun x _ => x
      invFun := fun g => g none
      left_inv := fun _ => rfl
      right_inv := fun g => funext fun i => by
        cases i with
        | none => rfl
        | some x => exact x.elim }
  exact independent_family_measure.indep_equiv_map hX e

theorem fin_univ_option_empty_eq_singleton : (Finset.univ : Finset (Option Empty)) = {none} := by
  ext i
  cases i with
  | none => exact iff_of_true (Finset.mem_univ _) (Finset.mem_singleton_self _)
  | some x => exact x.elim

theorem constant_index_eval_equals_single_eval (E : main_structure_spectral_character_approximation L) (a : bounded_measurable_function L) (q : ℕ) [NeZero q] (X : product_finite_type → vec_mod_q E.w.D q) :
    E.product_construction_diophantine_approximation_main_10 (fun _ : Option Empty => a) (fun _ => q) (fun _ => X) = E.ℛ.sieve_map_definition a q X := by
  unfold main_structure_spectral_character_approximation.product_construction_diophantine_approximation_main_10 span_of_finset_pairwise
  rw [fin_univ_option_empty_eq_singleton, Finset.toList_singleton]
  simp [normed_smul_metric_space.op_zero_right]

theorem eval_vanishes_under_conditions (E : main_structure_spectral_character_approximation L) {m q : ℕ} [NeZero q] {a : bounded_measurable_function L} {X : product_finite_type → vec_mod_q E.w.D q} (h1 : 1 ≤ m)
    (hn : m ≤ E.sc.n) (ha : bounded_measurable_function.is_pull_family E.g m a) (hq : is_admissible_packing E.w E.sc m q) (hX : uniform_random_variable X) :
    (E.ℛ.sieve_map_definition a q X).step_mean = 0 :=
  (E.indep.size _ _ ⟨m, q, inferInstance, a, a, X, h1, hn, ha, ha, hq, hX, rfl⟩).1.1

theorem zero_component_implies_identity_approximation_existence_and_bounds (E : main_structure_spectral_character_approximation L) {y : E.w.W.M.F} (h : y.step_mean = 0) : y.is_rat_of = y := by
  unfold step_function_structure_entropy_decomposition_determinant.is_rat_of
  rw [h, neg_zero]
  exact step_function_structure_entropy_decomposition_determinant.step_zero_eq_self y

open Classical in
theorem approximation_by_averaged_evaluations (hH : field_galois_approximation.uniform_nonempty_property L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ (m q : ℕ) [NeZero q] (v : weight_function_type L) (f : quotient_valid_sections L) (X : product_finite_type → vec_mod_q E.w.D q), 1 ≤ m → (m : ℝ) ≤ E.Z →
      m ≤ E.sc.n → (∀ τ j, f τ j ≤ m) → bounded_measurable_function.is_pull_family E.g m (E.weighted_step_function v) →
      (∀ τ j μ, E.weighted_step_function v τ j μ ≤ E.mk_word f τ j μ) → is_admissible_packing E.w E.sc m q → E.good_norm_condition m (E.total_index_sum f) q → uniform_random_variable X →
      dist (E.eval_S (E.weighted_step_function v) q X) (span_of_finset_pairwise E.product_of_G fun V => E.eval_S (E.weighted_step_function (E.fiber_restriction v V)) q X) ≤
        (E.Z ^ k)⁻¹ := by
  intro k
  obtain ⟨c₁, hc₁⟩ := spectral_character_approximation.main_structure_spectral_character_approximation.closeness_bound_with_matrix hH 0 (2 * k + 6)
  refine ⟨max c₁ (2 * k + 8), ?_⟩
  intro E hE m q _ v f X h_witness_27 witt_map_eq hmn hf hon hle hadm depth_bound_hypothesis hX
  have h_approx_condition : E.valid_encoding_structure_conditional_midpoint_protocol c₁ := main_structure_spectral_character_approximation.valid_encoding_structure_conditional_midpoint_protocol.mono (le_max_left _ _) hE
  have hcR : 2 * k + 8 ≤ E.nat_matrix_to_real := le_trans (le_max_right _ _) hE.1
  have hc1 : 1 ≤ E.nat_matrix_to_real := by omega
  have jac_det_field : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.lower_bound_z
  have h_z_nonneg : (0 : ℝ) < E.Z := by linarith
  have analytic_approx : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.sc_T_lower_bound
  have valuation_subring_integral : (0 : ℝ) < E.sc.T := by linarith
  have hZT : E.Z ≤ E.sc.T :=
    le_trans (le_self_pow₀ jac_det_field (by omega : 2 * k + 8 ≠ 0))
      (le_trans (pow_le_pow_right₀ jac_det_field (le_max_right c₁ (2 * k + 8))) hE.2.1)
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (E.Z ^ (k + 3))⁻¹ := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  have hx1 : x ≤ 1 := by rw [hx]; exact inv_le_one_of_one_le₀ (one_le_pow₀ jac_det_field)
  have hx2 : x ^ 2 = (E.Z ^ (2 * k + 6))⁻¹ := by
    rw [hx, inv_pow, ← pow_mul]
    ring_nf
  have h_ramification_tower : E.sc.e * E.sc.T ^ 2 ≤ x ^ 2 := by
    rw [hx2]
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ E.nat_matrix_to_real)⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right E.beta_T_bounds.1.1.1 (by positivity)
      _ ≤ (E.sc.T ^ (2 * k + 6 + 2))⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) (pow_le_pow_right₀ analytic_approx (by omega)))
            (by positivity)
      _ = (E.sc.T ^ (2 * k + 6))⁻¹ := by
          rw [pow_add, mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
      _ ≤ (E.Z ^ (2 * k + 6))⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ h_z_nonneg.le hZT _)
  have h_main_2 : ∀ a : bounded_measurable_function L, bounded_measurable_function.is_pull_family E.g m a → chain_and_tails_property E.w E.sc E.nat_matrix_to_real E.B m a :=
    fun a ha => ⟨h_witness_27, hmn, E.g, E.beta_T_bounds, E.beta_times_t_le_b_2, ha⟩
  have h_is_pull_family_4 : ∀ s, bounded_measurable_function.is_pull_family E.g m (E.weighted_step_function (restrict_triple_to_finset E v s)) := fun s => smoothness_preserved_under_restriction E hon s
  have h_is_pull_family_5 : ∀ V, bounded_measurable_function.is_pull_family E.g m (E.weighted_step_function (E.fiber_restriction v V)) := by
    intro V
    rw [← single_restrict_eq_component]
    exact smoothness_preserved_under_restriction E hon {V}
  have step : ∀ (s : Finset ((L ≃ₐ[ℚ] L) × ℕ)) (V : (L ≃ₐ[ℚ] L) × ℕ), V ∉ s → ∀ Y : E.S.R.F,
      dist (E.eval_S (E.weighted_step_function (restrict_triple_to_finset E v (insert V s))) q X) (E.eval_S (E.weighted_step_function (E.fiber_restriction v V)) q X ⊞₂ Y) ≤
        3 * x + dist (E.eval_S (E.weighted_step_function (restrict_triple_to_finset E v s)) q X) Y := by
    intro s V hV Y
    have hab : bounded_measurable_function.is_pull_family E.g m (E.weighted_step_function (restrict_triple_to_finset E v s) + E.weighted_step_function (E.fiber_restriction v V)) := by
      rw [← sum_additivity_on_insert E v hV]
      exact h_is_pull_family_4 _
    rw [sum_additivity_on_insert E v hV]
    set a := E.weighted_step_function (restrict_triple_to_finset E v s) with a_norm_sq
    set b := E.weighted_step_function (E.fiber_restriction v V) with b_def_2
    have hA : bounded_measurable_function.is_pull_family E.g m a := h_is_pull_family_4 s
    have hB : bounded_measurable_function.is_pull_family E.g m b := h_is_pull_family_5 V
    set def_delta_applied_term := E.ℛ.sieve_map_definition a q X with hya
    set yb := E.ℛ.sieve_map_definition b q X with hyb
    have h1 : dist (E.S.residual_map (E.ℛ.sieve_map_definition (a + b) q X)) (E.S.residual_map (def_delta_applied_term ⊞₂ yb)) ≤ x := by
      refine le_trans (E.S.res.dist_nonexpanding_under _ _) ?_
      refine le_trans (sieve_data_structure_spectral_character_approximation.reduction_map_error_bounds.dist_additivity_bound E.ℛ hc1 (h_main_2 a hA) (h_main_2 b hB) (h_main_2 _ hab) hadm hX) ?_
      nlinarith
    have hca : def_delta_applied_term.is_rat_of = def_delta_applied_term := zero_component_implies_identity_approximation_existence_and_bounds E (eval_vanishes_under_conditions E h_witness_27 hmn hA hadm hX)
    have hcb : yb.is_rat_of = yb := zero_component_implies_identity_approximation_existence_and_bounds E (eval_vanishes_under_conditions E h_witness_27 hmn hB hadm hX)
    have shift_by_neg_mean_eq : (E.S.res.field_map def_delta_applied_term).is_rat_of = E.S.res.field_map def_delta_applied_term := by rw [← E.S.res.lift_proj_commutes, hca]
    have shift_invariance_2 : (E.S.res.field_map yb).is_rat_of = E.S.res.field_map yb := by rw [← E.S.res.lift_proj_commutes, hcb]
    have height_product_bound_height_invariance_and_dependence : dist (E.S.residual_map (def_delta_applied_term ⊞₂ yb)) (E.S.residual_map def_delta_applied_term ⊞₂ E.S.residual_map yb) ^ 2 ≤
        2 * (inner_product_form (E.S.residual_map def_delta_applied_term) (E.S.residual_map yb) - inner_product_form def_delta_applied_term yb) := by
      have h := spectral_character_approximation.dense_embedding_data.map_addition_error_bound E.S.res def_delta_applied_term yb
      rw [shift_by_neg_mean_eq, shift_invariance_2, hca, hcb] at h
      exact h
    have hneg : -(E.sc.e * E.sc.T ^ 2) ≤ inner_product_form def_delta_applied_term yb :=
      sieve_data_structure_spectral_character_approximation.height_and_inner_product_lower_bounds.pairwise_height_lower_bound E.ℛ hc1 (h_main_2 a hA) (h_main_2 b hB) hadm hadm hX hX
    have h_sum_bound_15 := subadditivity_of_truncated_evaluations E f hV
    have h_last_result : ((E.total_index_sum (restrict_to_finset_approximation_existence_and_bounds E f s) + E.total_index_sum (single_index_restrict E f V) : ℕ) : ℝ) ≤ E.Z ^ 3 := by
      have h3 := aggregate_bound_cubic E witt_map_eq hf
      have h4 : ((E.total_index_sum (restrict_to_finset_approximation_existence_and_bounds E f s) + E.total_index_sum (single_index_restrict E f V) : ℕ) : ℝ) ≤ (E.total_index_sum f : ℝ) := by
        exact_mod_cast h_sum_bound_15
      have h5 : (0 : ℝ) ≤ E.Z ^ 3 := by positivity
      linarith
    have theorem_aux : E.good_norm_condition m (E.total_index_sum (restrict_to_finset_approximation_existence_and_bounds E f s) + E.total_index_sum (single_index_restrict E f V)) q := rank_condition_monotone_decreasing E h_sum_bound_15 depth_bound_hypothesis
    have left_kernel_of_one_minus_eps := singleton_index_construction E hX
    have hpr : ∀ i : Option Empty,
        probability_x (fun ω => E.lift_to_power (E.total_index_sum (restrict_to_finset_approximation_existence_and_bounds E f s) + E.total_index_sum (single_index_restrict E f V)) ((fun _ => X) i) ω ≠
          E.matrix_transformed_family 1 (E.total_index_sum (restrict_to_finset_approximation_existence_and_bounds E f s) + E.total_index_sum (single_index_restrict E f V)) (q := fun _ => q) (fun _ => X) i ω) ≤
          E.sc.τ / 16 := by
      intro i
      rw [independent_family_measure.probability_of_false_event]
      · have := E.sc.tau_positive_2
        positivity
      · intro ω h
        apply h
        cases i with
        | none =>
          simp only [main_structure_spectral_character_approximation.matrix_transformed_family, fin_univ_option_empty_eq_singleton, Finset.sum_singleton, Matrix.one_apply_eq, one_smul]
        | some x => exact x.elim
    have h_second : ∀ (i : Option Empty) τ j μ', (fun _ : Option Empty => b) i τ j μ' ≤ E.mk_word (single_index_restrict E f V) τ j μ' := by
      intro _ τ j μ'
      simp only [b_def_2]
      rw [← single_restrict_eq_component]
      exact bound_preserved_under_restriction E hle {V} τ j μ'
    have ho := hc₁ E h_approx_condition (μ := Empty) m (restrict_to_finset_approximation_existence_and_bounds E f s) (single_index_restrict E f V) (fun _ => a) (fun _ => b) 1
      (fun _ => q) (fun _ => q) (fun _ => X) (fun _ => X) (Or.inl rfl) (by simp) h_witness_27 witt_map_eq hmn
      (fun τ j => (truncated_sum_le_full_value E f s τ j).trans (hf τ j)) (fun τ j => (truncated_sum_le_full_value E f {V} τ j).trans (hf τ j))
      (disjoint_support_product E f f hV) h_last_result (fun _ => ⟨h_witness_27, hmn, witt_map_eq, hA, hadm⟩) (fun _ => ⟨h_witness_27, hmn, witt_map_eq, hB, hadm⟩)
      (fun _ => bound_preserved_under_restriction E hle s) h_second (fun _ => theorem_aux) (fun _ => theorem_aux) left_kernel_of_one_minus_eps left_kernel_of_one_minus_eps hpr
    rw [constant_index_eval_equals_single_eval, constant_index_eval_equals_single_eval, ← hx2] at ho
    have h2 : dist (E.S.residual_map (def_delta_applied_term ⊞₂ yb)) (E.S.residual_map def_delta_applied_term ⊞₂ E.S.residual_map yb) ≤ 2 * x := by
      have hd := dist_nonneg (x := E.S.residual_map (def_delta_applied_term ⊞₂ yb)) (y := E.S.residual_map def_delta_applied_term ⊞₂ E.S.residual_map yb)
      nlinarith
    have h3 : dist (E.S.residual_map def_delta_applied_term ⊞₂ E.S.residual_map yb) (E.S.residual_map yb ⊞₂ Y) ≤ dist (E.S.residual_map def_delta_applied_term) Y := by
      rw [normed_smul_metric_space.op_commutativity (E.S.residual_map yb) Y]
      have h := normed_smul_metric_space.op_lipschitz (E.S.residual_map def_delta_applied_term) (E.S.residual_map yb) Y (E.S.residual_map yb)
      rw [dist_self, add_zero] at h
      exact h
    have h4 := dist_triangle4 (E.S.residual_map (E.ℛ.sieve_map_definition (a + b) q X)) (E.S.residual_map (def_delta_applied_term ⊞₂ yb))
      (E.S.residual_map def_delta_applied_term ⊞₂ E.S.residual_map yb) (E.S.residual_map yb ⊞₂ Y)
    show dist (E.S.residual_map (E.ℛ.sieve_map_definition (a + b) q X)) (E.S.residual_map yb ⊞₂ Y) ≤ 3 * x + dist (E.S.residual_map def_delta_applied_term) Y
    linarith
  have key : ∀ l : List ((L ≃ₐ[ℚ] L) × ℕ), l.Nodup →
      dist (E.eval_S (E.weighted_step_function (restrict_triple_to_finset E v l.toFinset)) q X)
          ((l.map fun V => E.eval_S (E.weighted_step_function (E.fiber_restriction v V)) q X).foldr (· ⊞₂ ·) 0) ≤
        l.length * (3 * x) := by
    intro l
    induction l with
    | nil =>
      intro _
      have h0 : E.weighted_step_function (restrict_triple_to_finset E v (([] : List ((L ≃ₐ[ℚ] L) × ℕ)).toFinset)) = 0 := by
        funext τ j μ
        simp [main_structure_spectral_character_approximation.weighted_step_function, restrict_triple_to_finset]
      rw [h0]
      show dist (E.S.res.field_map (E.ℛ.sieve_map_definition 0 q X)) 0 ≤ _
      rw [E.ℛ.zero q X]
      have h := (E.S.res.restriction_preserves_invariants 0).2
      unfold normed_smul_metric_space.norm_from_origin at h
      rw [h]
      simp
    | cons V t ih =>
      intro hl
      rw [List.nodup_cons] at hl
      have hV : V ∉ t.toFinset := by simpa using hl.1
      have hs := step t.toFinset V hV ((t.map fun V => E.eval_S (E.weighted_step_function (E.fiber_restriction v V)) q X).foldr (· ⊞₂ ·) 0)
      have hi := ih hl.2
      simp only [List.toFinset_cons, List.map_cons, List.foldr_cons, List.length_cons]
      push_cast
      linarith
  have hfin := key E.product_of_G.toList E.product_of_G.nodup_toList
  rw [Finset.toList_toFinset, sum_preserved_under_full_restrict, Finset.length_toList] at hfin
  have hcard := card_bound_by_z_squared E
  have h_frobenius : dist (E.eval_S (E.weighted_step_function v) q X) (span_of_finset_pairwise E.product_of_G fun V => E.eval_S (E.weighted_step_function (E.fiber_restriction v V)) q X) ≤
      E.Z ^ 2 * (3 * x) :=
    le_trans hfin (mul_le_mul_of_nonneg_right hcard (by positivity))
  refine le_trans h_frobenius ?_
  have h_set_eq_2 : 0 < E.Z ^ k := by positivity
  have heq : E.Z ^ 2 * (3 * x) = 3 / E.Z * (E.Z ^ k)⁻¹ := by
    rw [hx, pow_add]
    field_simp
  rw [heq]
  have h_ratio_le_one_2 : 3 / E.Z ≤ 1 := by
    rw [div_le_one h_z_nonneg]
    linarith [E.lower_bound_z]
  calc 3 / E.Z * (E.Z ^ k)⁻¹ ≤ 1 * (E.Z ^ k)⁻¹ := mul_le_mul_of_nonneg_right h_ratio_le_one_2 (by positivity)
    _ = (E.Z ^ k)⁻¹ := one_mul _

end spectral_character_approximation.main_structure_spectral_character_approximation.approximation_existence_and_bounds

end

