module

public import Proofs.diophantine_approximation_stability
public import Proofs.empty_module_18
public import Proofs.galois_field_decomposition
public import Proofs.depth_evaluation_swap
public import Proofs.approximation_error_bound_3
public import Proofs.fiber_cardinality_bounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field
open additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.swap_decomposition_construction additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.swap_decomposition_construction.pair_extension_independence spectral_character_approximation.structured_embedding_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

abbrev subtype_ne_two_elements_diophantine_approximation_main_10 {ι : Type} (x y : ι) : Type := {z : ι // z ≠ x ∧ z ≠ y}

def sum_elim_weighted_index {ι : Type} (q : ι → ℕ) (x y : ι) : subtype_ne_two_elements_diophantine_approximation_main_10 x y ⊕ Unit → ℕ := Sum.elim (fun z => q z.1) (fun _ => q y)

instance sum_elim_weighted_nezero {ι : Type} (q : ι → ℕ) [∀ z, NeZero (q z)] (x y : ι) (γ : subtype_ne_two_elements_diophantine_approximation_main_10 x y ⊕ Unit) :
    NeZero (sum_elim_weighted_index q x y γ) := by
  cases γ <;> simp only [sum_elim_weighted_index, Sum.elim_inl, Sum.elim_inr] <;> infer_instance

def swap_two_indices {ι : Type} [DecidableEq ι] (a : ι → bounded_measurable_function L) (x y : ι) : ι → bounded_measurable_function L :=
  fun z => if z = x then a y else if z = y then a x else a z

open Classical in
theorem main_existence_of_diophantine_data (hH : field_galois_approximation.uniform_nonempty_property L) : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m i₀ : ℕ) (F : ℕ → quotient_valid_sections L) (a : ι → bounded_measurable_function L) (x y : ι)
      (Q : ℕ) (q : ι → ℕ) [∀ z, NeZero (q z)] (X : ∀ z, product_finite_type → vec_mod_q E.w.D (q z)) (τ : L ≃ₐ[ℚ] L) (j₁ : ℕ)
      (C : Type) [Fintype C] [DecidableEq C] (c₀ : C) (ul : C → 𝓞 L) (Fs : Finset (𝓞 L)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → x ≠ y → j₁ < E.alg_closure_zmod_p_unitary_approximation_setup →
      F (i₀ + 1) = Function.update (F i₀) τ (Function.update (F i₀ τ) j₁ (F i₀ τ j₁ + 1)) →
      (∀ τ' j, F (i₀ + 1) τ' j ≤ m) → a x = E.mk_word (F (i₀ + 1)) → a y = E.mk_word (F i₀) →
      (∃ e, Q = E.P ^ e) → q x = Q * E.Υ ^ 2 → (∀ z, z ≠ x → q z = Q) → E.good_norm_condition m 0 Q →
      (∀ z, E.parameter_size_constraints_complexity_degree_bounds m (a z) (q z)) → E.parameter_size_constraints_complexity_degree_bounds m (a y) (q x) → E.parameter_size_constraints_complexity_degree_bounds m (a x) (q y) → E.family_independence X →
      Fs.card ≤ 2 → ul c₀ = 0 → Nat.card (𝓞 L ⧸ RingHom.ker E.p.1.ι) = Fintype.card C →
      (Fintype.card C : ℝ) ≤ E.sc.T → Function.Injective (fun v => E.p.1.ι (τ • ul v)) →
      (∀ v (n : ℤ), n < 0 → τ • ul v ≠ (n : 𝓞 L)) → (∀ v, NumberField.house (ul v : L) ≤ E.sc.T ^ 62) →
      ∃ D : lattice_approximation_and_height_bounds.lattice_search_data E.w (sieve_parameter_context.depth E.sc m) E.g E.nat_matrix_to_real (subtype_ne_two_elements_diophantine_approximation_main_10 x y) (∀ z : subtype_ne_two_elements_diophantine_approximation_main_10 x y, vec_mod_q E.w.D (q z.1))
          (vec_mod_q E.w.D (q y)) (q x) (sum_elim_weighted_index q x y) C E.S,
        D.theta_automorphic_forms.X = X x ∧ D.Y = X y ∧ D.theta_automorphic_forms.T₀ = (fun o (z : subtype_ne_two_elements_diophantine_approximation_main_10 x y) => X z.1 o) ∧ D.theta_automorphic_forms.T₁ = X y ∧
        D.theta_automorphic_forms.scaled_power_matrix = E.g.β ∧ D.theta_automorphic_forms.τ = τ ∧ D.lo = E.exponential_threshold_diophantine_approximation_main_10 j₁ ∧ D.hi = E.exponential_threshold_diophantine_approximation_main_10 j₁ * Real.exp E.eta_times_n1_minus_one ∧
        D.c₀ = c₀ ∧ D.ul = ul ∧ D.F = Fs ∧ D.base_sum_none = automorphism_family_weight m (E.mk_word (F (i₀ + 1))) ∧
        D.def_height_bounds_and_constructions_5 = automorphism_family_weight m (E.mk_word (F i₀)) ∧
        D.extended_sum_with_sigma = automorphism_family_weight m (a x) + ∑ z : subtype_ne_two_elements_diophantine_approximation_main_10 x y, automorphism_family_weight m (a z.1) ∧
        (∀ u : 𝓞 L, NumberField.house (u : L) ≤ E.sc.T ^ 62 →
          D.corner_distance_structure u (E.product_construction_diophantine_approximation_main_10 a q (Function.update X x (E.w.elementary_row_map 1 (X x) fun o => u * E.w.twisted_module_map 1 (X y) o)))) ∧
        D.swapped_covering_condition (E.product_construction_diophantine_approximation_main_10 (swap_two_indices a x y) q X) := by
  intro κ
  obtain ⟨c₂, hc₂, h_morphism⟩ := spectral_character_approximation.lattice_approximation_and_height_bounds.main_existence_theorem_lattice_approximation_and_height_bounds hH
  refine ⟨c₂ + κ + 8, ?_⟩
  intro E intro_hypothesis ι _ _ m i₀ F a x y Q q _ X τ j₁ C _ _ c₀ ul Fs hι hm1 witt_map_eq hmn hxy hj hF h_measurable_5 hax hay q_rpow_pos q_pair
    hqz depth_bound_hypothesis h_good_regime h_exact_goal hfxy left_kernel_of_one_minus_eps hFs unit_in_jacobson_radical_criterion card_eq_n twisted_period_cond hinj hneg h_coeff_bound_2
  obtain ⟨hcR, hZc, -⟩ := intro_hypothesis
  have one_point_weighted_sum_probabilistic_independence_bounds : (100 : ℝ) ≤ E.Z := E.lower_bound_z
  have jac_det_field : (1 : ℝ) ≤ E.Z := by linarith
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.sc_T_lower_bound
  have analytic_approx : (1 : ℝ) ≤ E.sc.T := by linarith
  have pow_le_pow_bound : ∀ k, k ≤ c₂ + κ + 8 → E.Z ^ k ≤ E.sc.T := fun k hk =>
    (pow_le_pow_right₀ jac_det_field hk).trans hZc
  have hZT : E.Z ≤ E.sc.T := by simpa using pow_le_pow_bound 1 (by omega)
  have hd : (Fintype.card E.w.D : ℝ) ≤ E.sc.T := (card_le_Z E).trans hZT
  have card_bound_8 : (Fintype.card ι : ℝ) ≤ E.sc.T := hι.trans (pow_le_pow_bound κ (by omega))
  have hcard : (Fintype.card E.w.D : ℝ) * Fintype.card ι ≤ E.sc.T := by
    calc (Fintype.card E.w.D : ℝ) * Fintype.card ι ≤ E.Z * E.Z ^ κ :=
          mul_le_mul (card_le_Z E) hι (Nat.cast_nonneg _) (by positivity)
      _ = E.Z ^ (κ + 1) := by ring
      _ ≤ E.sc.T := pow_le_pow_bound _ (by omega)
  have hn' : (sieve_parameter_context.depth E.sc m).n = m := sieve_parameter_context.depth_n_equals_m hm1 hmn
  have mono_estimates : E.w.full_approximation_property_field_sieve_construction E.nat_matrix_to_real (sieve_parameter_context.depth E.sc m) E.g := E.beta_T_bounds
  have house_degree_ge_two : 2 ≤ E.nat_matrix_to_real := by omega
  have h_c2_le_e : c₂ ≤ E.nat_matrix_to_real := by omega
  have one_le_exp_beta : 1 ≤ E.g.β := (one_le_pow₀ analytic_approx).trans E.beta_T_bounds.1.2.2.2.1
  have beta_ne_zero : 0 < E.g.β := by linarith
  have h_product_ge_one : 1 ≤ E.g.β * E.sc.T := by nlinarith
  have term_rcuemq : (E.g.β * E.sc.T) ^ E.nat_matrix_to_real ≤ E.sc.lo := E.beta_T_bounds.1.2.2.2.2.1
  have h_lo_le_one : 1 ≤ E.sc.lo := (one_le_pow₀ h_product_ge_one).trans term_rcuemq
  have lo_sq_bound : E.sc.lo ≤ (E.Υ : ℝ) := by
    have h := E.sc_lo_sq_bound
    have hc : (E.Υ : ℝ) = ((E.p.1.P : ℕ) : ℝ) ^ E.υ := by
      unfold main_structure_spectral_character_approximation.Υ main_structure_spectral_character_approximation.P; push_cast; rfl
    rw [hc]
    nlinarith
  have one_le_upsilon_2 : (1 : ℝ) ≤ E.Υ := h_lo_le_one.trans lo_sq_bound
  have upsilon_sq_pos : (E.g.β * E.sc.T) ^ E.nat_matrix_to_real ≤ (E.Υ : ℝ) ^ 2 := term_rcuemq.trans (lo_sq_bound.trans (by nlinarith))
  have log_height_nonneg := sc_Y_component_nonneg E
  have ym_lo_le_q : E.sc.Y ^ m * (E.g.β * E.sc.T) ^ E.nat_matrix_to_real ≤ Q :=
    (mul_le_mul_of_nonneg_left upsilon_sq_pos (pow_nonneg log_height_nonneg _)).trans depth_bound_hypothesis.1
  have h_mem_3 : ∀ z, (Q : ℝ) ≤ q z := by
    intro z
    by_cases hz : z = x
    · rw [hz, q_pair]; push_cast
      exact le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ one_le_upsilon_2)
    · rw [hqz z hz]
  have log_height_upper_bound_height_bounds_and_monotonicity : ∀ z, (sieve_parameter_context.depth E.sc m).Y ^ (sieve_parameter_context.depth E.sc m).n * (E.g.β * (sieve_parameter_context.depth E.sc m).T) ^ E.nat_matrix_to_real ≤ q z ∧
      (Fintype.card E.w.D : ℝ) * Real.log (q z) ≤ (sieve_parameter_context.depth E.sc m).T := by
    intro z
    rw [hn']
    exact ⟨ym_lo_le_q.trans (h_mem_3 z), (h_good_regime z).2.2.2.2.2⟩
  have h_pow_bound_18 : E.sc.T ^ E.nat_matrix_to_real ≤ (E.Υ : ℝ) ^ 2 :=
    (pow_le_pow_left₀ (by linarith) (le_mul_of_one_le_left (by linarith) one_le_exp_beta) _).trans upsilon_sq_pos
  have hN : (q y : ℝ) * (sieve_parameter_context.depth E.sc m).T ^ E.nat_matrix_to_real ≤ q x := by
    rw [hqz y hxy.symm, q_pair]; push_cast
    exact mul_le_mul_of_nonneg_left h_pow_bound_18 (Nat.cast_nonneg _)
  have h_main_implication_2 : ∀ z, bounded_measurable_function.is_pull_family E.g (sieve_parameter_context.depth E.sc m).n (a z) := fun z => by
    rw [hn']; exact (h_good_regime z).2.2.2.1
  have h_beta_le_j : ∀ j : ℕ, E.g.β ≤ E.exponential_threshold_diophantine_approximation_main_10 j := beta_le_j E
  have hint : ∀ k μ, a y τ k μ ≤ a x τ k μ ∧ a x τ (k + 1) μ ≤ a y τ k μ := by
    intro k μ; rw [hax, hay]; exact update_function_inequality E hj hF k μ
  have sieve_nonzero_cond : ∀ k μ, (a x τ k μ : ℝ) - a y τ k μ ≠ 0 →
      E.g.β / (sieve_parameter_context.depth E.sc m).T ^ 2 ≤ E.g.β * ((a x τ k μ : ℝ) - a y τ k μ) ∧
        E.g.β * ((a x τ k μ : ℝ) - a y τ k μ) ≤ μ := by
    intro k μ h
    rw [hax, hay] at h ⊢
    obtain ⟨hμ, h1⟩ := update_difference_membership E hj hF h
    rw [h1, mul_one]
    exact ⟨div_le_self beta_ne_zero.le (one_le_pow₀ analytic_approx), (h_beta_le_j j₁).trans (mu_in_interval_bounds E hμ).1⟩
  have heq : ∀ τ', τ' ≠ τ → a x τ' = a y τ' := by
    intro τ' h; rw [hax, hay]; exact update_invariant_under_different_automorphism E hF h
  have h_card_bound_61 : (Fintype.card (dependent_type_on_complement E.w q x y) : ℝ) ≤ Real.exp (sieve_parameter_context.depth E.sc m).T :=
    card_fiber_le_exp_T E depth_bound_hypothesis hqz hι (pow_le_pow_bound _ (by omega))
  have h_destruct : (Fintype.card (vec_mod_q E.w.D (q y)) : ℝ) ≤ Real.exp (sieve_parameter_context.depth E.sc m).T :=
    card_bound_via_log (h_good_regime y).2.2.2.2.2
  let theta_automorphic_forms := construct_from_pair_data E.w (sieve_parameter_context.depth E.sc m) E.g E.nat_matrix_to_real q X x y hxy a τ E.g.β mono_estimates house_degree_ge_two hcard h_main_implication_2 le_rfl
    (le_mul_of_one_le_right beta_ne_zero.le (one_le_pow₀ analytic_approx)) hint sieve_nonzero_cond heq left_kernel_of_one_minus_eps h_card_bound_61 h_destruct log_height_upper_bound_height_bounds_and_monotonicity hN
  have h_lo_nonneg_2 : 0 < E.exponential_threshold_diophantine_approximation_main_10 j₁ := by linarith [h_beta_le_j j₁]
  have h_bound_70 : E.exponential_threshold_diophantine_approximation_main_10 j₁ ≤ E.exponential_threshold_diophantine_approximation_main_10 j₁ * Real.exp E.eta_times_n1_minus_one :=
    le_mul_of_one_le_right h_lo_nonneg_2.le (Real.one_le_exp (pos_and_le_one_fiftieth E).1.le)
  have hhi : E.exponential_threshold_diophantine_approximation_main_10 j₁ * Real.exp E.eta_times_n1_minus_one ≤ E.g.β * (sieve_parameter_context.depth E.sc m).T ^ 2 := times_exp_le_beta_T_sq E hj hZT
  have h_ball_bound_2 : theta_automorphic_forms.parameter_conditions (E.exponential_threshold_diophantine_approximation_main_10 j₁) (E.exponential_threshold_diophantine_approximation_main_10 j₁ * Real.exp E.eta_times_n1_minus_one) := by
    intro k μ h
    change (a x τ k μ : ℝ) - a y τ k μ ≠ 0 at h
    rw [hax, hay] at h
    exact mu_in_interval_bounds E (update_difference_membership E hj hF h).1
  have implication_chain : (2 : ℝ) ≤ Fintype.card C := by
    have spectrum_map_comp : 0 < Fintype.card C := Fintype.card_pos_iff.mpr ⟨c₀⟩
    have : Finite (𝓞 L ⧸ RingHom.ker E.p.1.ι) := Nat.finite_of_card_ne_zero (by omega)
    have : Nontrivial (𝓞 L ⧸ RingHom.ker E.p.1.ι) := Ideal.Quotient.nontrivial_iff.mpr (RingHom.ker_ne_top _)
    have h1 := Finite.one_lt_card (α := 𝓞 L ⧸ RingHom.ker E.p.1.ι)
    have h2 : 2 ≤ Fintype.card C := by omega
    exact_mod_cast h2
  have h_ratio_in_oval : E.exponential_threshold_diophantine_approximation_main_10 j₁ * Real.exp E.eta_times_n1_minus_one / E.exponential_threshold_diophantine_approximation_main_10 j₁ ≤
      Fintype.card C * (1 - 1 / (sieve_parameter_context.depth E.sc m).T) := by
    rw [mul_div_cancel_left₀ _ h_lo_nonneg_2.ne']
    exact exp_le_k_one_minus_inv_T E implication_chain
  have h_qy_times_bound : (q y : ℝ) * (8 * E.sc.T ^ 66 * E.g.β) ≤ q x := by
    have h_iterate_growth : 8 * E.sc.T ^ 66 * E.g.β ≤ (E.g.β * E.sc.T) ^ E.nat_matrix_to_real := by
      have h_pow_pos := pow_pos (by linarith : (0 : ℝ) < E.sc.T) 66
      have z_sub_x_ne_zero : 8 * E.sc.T ^ 66 ≤ E.sc.T ^ 67 := by rw [pow_succ]; nlinarith
      have hb : E.g.β ≤ E.g.β ^ 67 := le_self_pow₀ one_le_exp_beta (by norm_num)
      calc 8 * E.sc.T ^ 66 * E.g.β ≤ E.sc.T ^ 67 * E.g.β ^ 67 :=
            mul_le_mul z_sub_x_ne_zero hb beta_ne_zero.le (by positivity)
        _ = (E.g.β * E.sc.T) ^ 67 := by ring
        _ ≤ (E.g.β * E.sc.T) ^ E.nat_matrix_to_real := pow_le_pow_right₀ h_product_ge_one (by omega)
    rw [hqz y hxy.symm, q_pair]; push_cast
    exact mul_le_mul_of_nonneg_left (h_iterate_growth.trans upsilon_sq_pos) (Nat.cast_nonneg _)
  obtain ⟨D, h_composite_result, hDF, h_delta_bound_10, h_d_bound, divisibility_cond, obtain_last_component⟩ := h_morphism E.nat_matrix_to_real h_c2_le_e E.w (sieve_parameter_context.depth E.sc m) E.g mono_estimates
    (ne_pair_subtype x y) (dependent_type_on_complement E.w q x y) (vec_mod_q E.w.D (q y)) (q x) (lifted_weight_fn q x y) theta_automorphic_forms Fs hFs E.cp E.p E.S
    (E.exponential_threshold_diophantine_approximation_main_10 j₁) (E.exponential_threshold_diophantine_approximation_main_10 j₁ * Real.exp E.eta_times_n1_minus_one) (h_beta_le_j j₁) h_bound_70 hhi h_ball_bound_2 C h_ratio_in_oval c₀ ul unit_in_jacobson_radical_criterion card_eq_n twisted_period_cond hinj
    hneg h_coeff_bound_2
  refine ⟨D, ?_, ?_, ?_, ?_, ?_, ?_, h_delta_bound_10, h_d_bound, divisibility_cond, obtain_last_component, hDF, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h_composite_result]; rfl
  · show D.theta_automorphic_forms.U (.inr ()) = X y
    rw [h_composite_result]; rfl
  · rw [h_composite_result]; rfl
  · rw [h_composite_result]; rfl
  · rw [h_composite_result]; rfl
  · rw [h_composite_result]; rfl
  · unfold lattice_approximation_and_height_bounds.lattice_search_data.base_sum_none
    rw [h_composite_result, hn', ← hax]
    rfl
  · unfold lattice_approximation_and_height_bounds.lattice_search_data.def_height_bounds_and_constructions_5
    rw [h_composite_result, hn', ← hay]
    rfl
  · unfold lattice_approximation_and_height_bounds.lattice_search_data.extended_sum_with_sigma lattice_approximation_and_height_bounds.lattice_search_data.base_sum_none
    rw [h_composite_result, hn']
    rfl
  · intro u hu
    have hU := add_group_shift_preserves_property E left_kernel_of_one_minus_eps hxy u
    have hUx := hU x
    rw [Function.update_self] at hUx
    refine ⟨E.w.twisted_module_map 1 (E.w.elementary_row_map 1 (X x) fun o => u * E.w.twisted_module_map 1 (X y) o), hUx.1.comp (lift_vec_to_O (E.w.basis_poly_term 1)), ?_, ?_⟩
    · rw [h_composite_result]
      exact approximation_error_bound_structured_embedding_approximation E left_kernel_of_one_minus_eps hxy u hu hd h_qy_times_bound
    · have h1 := depth_evaluation_bound E a q _ card_bound_8 h_good_regime hU
      have h2 := swap_index_invariance E hm1 hmn hxy a (fun z => (h_good_regime z).2.2.2.1) h1
      have hV : (fun α : Option (ne_pair_subtype x y ⊕ Unit) =>
          α.elim (E.w.twisted_module_map 1 (E.w.elementary_row_map 1 (X x) fun o => u * E.w.twisted_module_map 1 (X y) o)) fun γ => E.w.twisted_module_map 1 (theta_automorphic_forms.U γ)) =
          fun β => E.w.twisted_module_map 1 (Function.update X x (E.w.elementary_row_map 1 (X x) fun o => u * E.w.twisted_module_map 1 (X y) o)
            (decode_node x y hxy β)) := by
        funext α
        rcases α with _ | (γ | u')
        · simp [decode_node]
        · simp [decode_node, theta_automorphic_forms, construct_from_pair_data, pair_extension_def, Function.update_of_ne γ.2.1]
        · cases u'; simp [decode_node, theta_automorphic_forms, construct_from_pair_data, pair_extension_def, Function.update_of_ne hxy.symm]
      rw [h_composite_result]
      convert h2 using 2
      all_goals first | rfl | exact congrFun hV _
  · unfold lattice_approximation_and_height_bounds.lattice_search_data.swapped_covering_condition
    rw [h_composite_result]
    have param_size_bound : ∀ z, E.parameter_size_constraints_complexity_degree_bounds m (swap_two_indices a x y z) (q z) := by
      intro z
      unfold swap_two_indices
      split_ifs with hzx hzy
      · rw [hzx]; exact h_exact_goal
      · rw [hzy]; exact hfxy
      · exact h_good_regime z
    have h_det_unit : ∀ z, uniform_random_variable (X z) := fun z => swap_structure.interpolation_group_action.value_independence E.w X left_kernel_of_one_minus_eps z
    have h1 := depth_evaluation_bound E (swap_two_indices a x y) q X card_bound_8 param_size_bound h_det_unit
    have h2 := swap_index_invariance E hm1 hmn hxy (swap_two_indices a x y) (fun z => (param_size_bound z).2.2.2.1) h1
    have ha : theta_automorphic_forms.a ∘ @Equiv.swap _ (Classical.decEq _) (none, theta_automorphic_forms.τ) (some (.inr ()), theta_automorphic_forms.τ) =
        fun i => swap_two_indices a x y (decode_node x y hxy i.1) i.2 := by
      funext p
      exact swap_equivariant_assignment a hxy τ heq p
    have hV : theta_automorphic_forms.V = fun β => E.w.twisted_module_map 1 (X (decode_node x y hxy β)) := by
      funext α
      rcases α with _ | (γ | u')
      · rfl
      · rfl
      · cases u'; rfl
    rw [ha]
    convert h2 using 2
    all_goals first | rfl | exact congrFun hV _

end spectral_character_approximation.main_structure_spectral_character_approximation

end
