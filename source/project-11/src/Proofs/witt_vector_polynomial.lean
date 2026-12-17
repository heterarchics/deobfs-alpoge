import Proofs.witt_vector_counting_bounds

noncomputable section
namespace multivariate_polynomial_homogeneous.polynomial_system_degree_bounds.witt_vector_filtration_2
open bounded_height_framework bounded_height_framework.diophantine_approximation_bounds_2 bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework filtration_product_bounds

private theorem witt_vector_matrix_bound (h_intro_17 : main_witt_vector_conjecture) {N q : ℕ} (d t : ℕ) (hN : 2 ≤ N) (p : ℕ)
    [Fact p.Prime] (K : Type) [Field K]
    [CharP K p] (galois_orbit_finiteness_2 : Fin q → Matrix (Fin N) (Fin N) (WittVector p K)) :
    ∃ (P₀ : computable_with_exp_bound K fun _ : Fin N => squared_base_times_linear_param N q t + 1) (γ : ℝ), P₀ ≠ 0 ∧ P₀ ∈ weight_eq_submodule p _ K 1 γ ∧ γ ≤
        triple_product_param N q d t ∧ ∀ f i,
      ev K _ (matrix_witt_vector_eval p K (squared_base_times_linear_param N q t) N (galois_orbit_finiteness_2 f)) P₀ ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p _ K (indicator_function_graded_ideal_witt_constructions {i})
          ((scaled_offset N q t + 1) * cubic_expansion_param N q d t) := by
  have valuation_subring_integral_2 : (0 : ℝ) ≤ cubic_expansion_param N q d t := Nat.cast_nonneg _
  have hm0 : (0 : ℝ) ≤ squared_base_times_linear_param N q t := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ linear_in_derived_param N q t := Nat.cast_nonneg _
  have cubic_expression_bound : (4 * squared_base_times_linear_param N q t + 4) * (squared_base_times_linear_param N q t + 1) * (linear_in_derived_param N q t + 1) ≤ cubic_expansion_param N q d t := by
    unfold cubic_expansion_param; omega
  have hTm : ((4 * squared_base_times_linear_param N q t + 4) * (squared_base_times_linear_param N q t + 1) * (linear_in_derived_param N q t + 1) : ℝ) ≤ cubic_expansion_param N q d t := by
    exact_mod_cast cubic_expression_bound
  have hb : 8 * (q + 1) * N ≤ 2 ^ log_bound_height_and_lattice_definitions N q := (Nat.lt_pow_succ_log_self (by norm_num) _).le
  have hX : 16 ≤ base_dim_64 N t := by unfold base_dim_64; nlinarith
  have hm : squared_base_times_linear_param N q t + 1 = base_dim_64 N t ^ 2 * (2 * log_bound_height_and_lattice_definitions N q) :=
    Nat.sub_add_cancel (Nat.mul_pos (pow_pos (by omega) 2) (by unfold log_bound_height_and_lattice_definitions; omega))
  have x_le_shift : (16 : ℝ) ≤ base_dim_64 N t := by exact_mod_cast hX
  have hx : (0 : ℝ) < 1 - 1 / base_dim_64 N t := sub_pos.2 ((div_lt_one (by linarith)).2 (by linarith))
  have h_last_bound : (0 : ℝ) ≤ scaled_offset N q t := Nat.cast_nonneg _
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, (squared_base_times_linear_param N q t + 1) * (1 - 1 / base_dim_64 N t) * θ =
      (scaled_offset N q t + 1) * cubic_expansion_param N q d t :=
    ⟨_, mul_div_cancel₀ _ (by positivity)⟩
  have h_8n_le_theta : 8 * (N : ℝ) ≤ θ := by
    have h₁ : (N : ℝ) * 2 ≤ linear_in_derived_param N q t := by
      have : 48 * N ≤ linear_in_derived_param N q t := (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans
          (Nat.le_mul_of_pos_right _ t.succ_pos)
      exact_mod_cast (by omega : N * 2 ≤ linear_in_derived_param N q t)
    refine le_of_mul_le_mul_left ?_ (show 0 <
        (squared_base_times_linear_param N q t + 1 : ℝ) * (1 - 1 / base_dim_64 N t) by positivity)
    calc _ ≤ (squared_base_times_linear_param N q t + 1 : ℝ) * 1 * ((4 * squared_base_times_linear_param N q t + 4) * (linear_in_derived_param N q t + 1)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity))
            (by nlinarith only [h₁, hm0, hr0]) (by positivity) (by positivity)
      _ ≤ _ := by rw [hθ]; linarith only [mul_nonneg h_last_bound valuation_subring_integral_2, hTm]
  obtain ⟨P₀, γ, h₀, h₁, h₂, h₃⟩ := h_intro_17 p K N q (log_bound_height_and_lattice_definitions N q) (base_dim_64 N t) (squared_base_times_linear_param N q t) θ galois_orbit_finiteness_2
      (by omega) hb hX hm h_8n_le_theta
  refine ⟨P₀, γ, h₀, h₁, h₂.trans (le_of_mul_le_mul_left ?_ hx), hθ ▸ h₃⟩
  have hs : 8 ≤ offset_bound_height_and_lattice_definitions N q := by unfold offset_bound_height_and_lattice_definitions linear_bound_height_and_lattice_definitions; omega
  have key : (scaled_offset N q t + 1) * (base_dim_64 N t + 2) + (scaled_offset N q t + offset_bound_height_and_lattice_definitions N q) ≤
      (scaled_offset N q t + offset_bound_height_and_lattice_definitions N q) * base_dim_64 N t := by
    have y2 : 2 ≤ N * (t + 1) := hN.trans (Nat.le_mul_of_pos_right _ t.succ_pos)
    rw [scaled_offset, base_dim_64, mul_assoc 64, mul_right_comm _ (offset_bound_height_and_lattice_definitions N q), mul_assoc 16]
    generalize N * (t + 1) = y at y2
    nlinarith only [Nat.mul_le_mul_left y hs, Nat.mul_le_mul_right (offset_bound_height_and_lattice_definitions N q) y2, hs]
  have F_a_relation : ((scaled_offset N q t : ℝ) + 1) * (1 + 2 / base_dim_64 N t) ≤
      (1 - 1 / base_dim_64 N t) * (scaled_offset N q t + offset_bound_height_and_lattice_definitions N q) := by
    have : ((scaled_offset N q t : ℝ) + 1) * (base_dim_64 N t + 2) + (scaled_offset N q t + offset_bound_height_and_lattice_definitions N q) ≤
        (scaled_offset N q t + offset_bound_height_and_lattice_definitions N q) * base_dim_64 N t := by
      exact_mod_cast key
    refine le_of_mul_le_mul_right ?_ (show (0 : ℝ) < base_dim_64 N t by linarith)
    field_simp
    linarith
  calc _ = N * (1 + 2 / base_dim_64 N t) * ((squared_base_times_linear_param N q t + 1) * (1 - 1 / base_dim_64 N t) * θ) := by ring
    _ = N * cubic_expansion_param N q d t * ((scaled_offset N q t + 1) * (1 + 2 / base_dim_64 N t)) := by rw [hθ]; ring
    _ ≤ N * cubic_expansion_param N q d t * ((1 - 1 / base_dim_64 N t) * (scaled_offset N q t + offset_bound_height_and_lattice_definitions N q)) :=
        mul_le_mul_of_nonneg_left F_a_relation (by positivity)
    _ = _ := by simp only [triple_product_param]; push_cast; ring

theorem main_hypothesis_chain_a_witt_vector_filtration_2_2 : main_hypothesis_chain_a_witt_vector_filtration_2_3 := by
  intro h_intro_17 adjoin_subalgebra h_finite_dim h_coord_height_2 h_b_le_c_n h_size_param hDiv
  intro N q d t u hN hd p _ hp R _ σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ j_eq_j_prime hj hM h_continuous_bound det_bound_divisibility c h' hc hh'
  classical
  obtain ⟨n1, shift_two, degree_triple, square_cubic_bound, h_nonneg_n_kappa, galois_topology_filter, h_membership⟩ := dimension_bound_chain (N := N) (q := q) (d := d) (t := t)
      (u := u) hN hd
  have valuation_subring_integral_2 : (0 : ℝ) ≤ cubic_expansion_param N q d t := Nat.cast_nonneg _
  have cubic_expression_bound : (4 * squared_base_times_linear_param N q t + 4) * (squared_base_times_linear_param N q t + 1) * (linear_in_derived_param N q t + 1) ≤ cubic_expansion_param N q d t := by
    unfold cubic_expansion_param; omega
  have cumulative_implication : (4 * squared_base_times_linear_param N q t + 4 : ℝ) ≤ cubic_expansion_param N q d t := by
    have h1 : 4 * squared_base_times_linear_param N q t + 4 ≤ (4 * squared_base_times_linear_param N q t + 4) * ((squared_base_times_linear_param N q t + 1) * (linear_in_derived_param N q t + 1)) :=
      Nat.le_mul_of_pos_right _ (by positivity)
    rw [← mul_assoc] at h1
    exact_mod_cast h1.trans cubic_expression_bound
  choose P0 γ h_eval_ne_zero_8 unit_scaling_witness hds h_choose_result_2 using fun i : Fin d =>
    witt_vector_matrix_bound h_intro_17 d t hN p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (inverse_matrix_witt_map p N q d σ B i)
  have h_pairing_le_theta : ∀ I : grid_index_type fun _ : Fin N => squared_base_times_linear_param N q t + 1, 0 ≤ field_extension_degree p 1 I :=
    fun I => finsupp_nonneg_degree_nonneg (fun _ => zero_le_one) I
  have hframe : ∀ i f (I : grid_index_type fun _ : Fin N => squared_base_times_linear_param N q t + 1), field_extension_degree p 1 I ≤
      4 * (squared_base_times_linear_param N q t : ℝ) + 3 → ∀ j,
      ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Fin N => squared_base_times_linear_param N q t + 1)
          (matrix_witt_vector_eval p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (squared_base_times_linear_param N q t) N (inverse_matrix_witt_map p N q d σ B i f))
          (D p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) I (P0 i)) ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p (fun _ : Fin N => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
              (indicator_function_graded_ideal_witt_constructions {j})
        (scaled_offset N q t * cubic_expansion_param N q d t + 1) := by
    intro i f I hI j
    exact membership_monotone_decreasing_x (h_finite_dim p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) N _ _ (P0 i) _ _ (det_coeff_zero_nonzero σ B i f (det_bound_divisibility i f))
        (h_choose_result_2 i f) I hI j) (by linarith)
  have h_indicator_eval : ∀ i (I : grid_index_type fun _ : Fin N => squared_base_times_linear_param N q t + 1)
      (a : Fin (N - 1) → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)),
      field_extension_degree p 1 I ≤ 4 * (squared_base_times_linear_param N q t : ℝ) + 3 →
      (∃ R' : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1,
          R' ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 (degree_bound_exponent_witt_vector_filtration_2 N q d t) ∧
        R' ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ (fun x => node_weight_assignment N q d t c h' x.1) (weighted_sum_sequence N q d t u h' 0 / d) ∧
        scaled_witt_vector_evaluation p N q d t (squared_base_times_linear_param N q t + 1) i a (D p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) I (P0 i)) - R' ∈ evaluation_submodule_bounded_height_framework p
            (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (squared_base_times_linear_param N q t + 1) (grand_bound_to_the_eight N q d t u)
          (eval_witt_vector_polynomial_map p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ (squared_base_times_linear_param N q t + 1)) * weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 (degree_bound_exponent_witt_vector_filtration_2 N q d t)) ∧
      scaled_witt_vector_evaluation p N q d t (squared_base_times_linear_param N q t + 1) i a (D p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) I (P0 i)) ∈
        (Submodule.span (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) {map_stab p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (index_type_injections.constant_2, i)) ^ cubic_expansion_param N q d t} ⊔
            evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (squared_base_times_linear_param N q t + 1) (grand_bound_to_the_eight N q d t u)
          (eval_witt_vector_polynomial_map p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ (squared_base_times_linear_param N q t + 1))) * weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 (degree_bound_exponent_witt_vector_filtration_2 N q d t) ∧
      scaled_witt_vector_evaluation p N q d t (squared_base_times_linear_param N q t + 1) i a (D p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) I (P0 i)) ∈
        weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1
                                                              (cubic_expansion_param N q d t + (triple_product_param N q d t : ℝ)) := by
    intro i I a hI
    have q_exists := derivative_mem_valuation_set_graded_ideal_witt_constructions_3 I (unit_scaling_witness i)
    have hγ' : γ i - field_extension_degree p 1 I ≤ triple_product_param N q d t := by linarith [hds i, h_pairing_le_theta I]
    exact ⟨h_size_param N q d t u hN hd p hp R σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ det_bound_divisibility c h' hc hh' i a _ _ q_exists hγ'
        (fun f j => membership_monotone_decreasing_x (hframe i f I hI j) (le_add_of_nonneg_right zero_le_one)),
      hDiv adjoin_subalgebra h_finite_dim N q d t u hN hd p hp R σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ hM det_bound_divisibility i a _ _ q_exists hγ'
        (fun f j => hframe i f I hI j),
      ball_monotone_membership (witt_map_valuation_bound_shifted i a q_exists) (by linarith [h_pairing_le_theta I])⟩
  choose R' hR1 valuation_compat valuation_compat_expansion using fun i I a hI => (h_indicator_eval i I a hI).1
  have h_one_le_k : (d : ℝ) * degree_bound_exponent_witt_vector_filtration_2 N q d t ≤ grand_bound_to_the_eight N q d t u := by exact_mod_cast n1
  have pow_bound_q : (d : ℝ) * (cubic_expansion_param N q d t + degree_bound_exponent_witt_vector_filtration_2 N q d t) ≤ grand_bound_to_the_eight N q d t u := by exact_mod_cast shift_two
  have reduce_polynomial_identity_to_S : ∀ ch : Fin d → (grid_index_type (fun _ : Fin N => squared_base_times_linear_param N q t + 1) ×
      (Fin (N - 1) → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))),
      (∀ i, field_extension_degree p 1 (ch i).1 ≤ 4 * (squared_base_times_linear_param N q t : ℝ) + 3) →
      ∏ i, scaled_witt_vector_evaluation p N q d t (squared_base_times_linear_param N q t + 1) i (ch i).2 (D p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (ch i).1 (P0 i)) ∈
        (define_null_submodule p N q d σ (squared_base_times_linear_param N q t + 1) (grand_bound_to_the_eight N q d t u) (define_auxiliary_polynomial_witt_vector_filtration_2 N q d t R B h_lift_growth_bound M M₀ pair_element j₁ j₂)
          (node_weight_assignment N q d t c h') (weighted_sum_sequence N q d t u h') (secondary_sequence_with_step N q d t u) 1 ⊔ evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
              (squared_base_times_linear_param N q t + 1) (grand_bound_to_the_eight N q d t u)
          (eval_witt_vector_polynomial_map p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ (squared_base_times_linear_param N q t + 1))) * weight_le_submodule_graded_ideal_witt_constructions_2 p
          (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1
              (d * (cubic_expansion_param N q d t + (triple_product_param N q d t : ℝ) + degree_bound_exponent_witt_vector_filtration_2 N q d t)) := by
    intro ch hch
    exact witt_vector_product_filtration_bound hd σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ c h' (Nat.cast_nonneg _) h_one_le_k pow_bound_q _
      (fun i => R' i (ch i).1 (ch i).2 (hch i)) (fun i => hR1 _ _ _ _) (fun i => valuation_compat _ _ _ _)
      (fun i => valuation_compat_expansion _ _ _ _) (fun i => (h_indicator_eval i _ _ (hch i)).2.1)
          (fun i => (h_indicator_eval i _ _ (hch i)).2.2)
  have hinj : ∀ i : Fin d,
      Function.Injective (fun x : Fin (N - 1) × Fin N => ((index_type_injections.y x.1 x.2 : index_type_injections N q d), i)) := by
    intro i x y hxy
    have h1 := congrArg Prod.fst hxy
    simp only [index_type_injections.y, Sum.inl.injEq, Prod.mk.injEq] at h1
    exact Prod.ext h1.1 h1.2
  obtain ⟨h, hG, v_le_bound_expr⟩ := filtration_product_selection_bound (p := p)
      (dep := (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1)) (K := (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
          (define_null_submodule p N q d σ (squared_base_times_linear_param N q t + 1) (grand_bound_to_the_eight N q d t u) (define_auxiliary_polynomial_witt_vector_filtration_2 N q d t R B h_lift_growth_bound M M₀ pair_element j₁ j₂)
          (node_weight_assignment N q d t c h') (weighted_sum_sequence N q d t u h') (secondary_sequence_with_step N q d t u) 1 ⊔ evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
              (squared_base_times_linear_param N q t + 1) (grand_bound_to_the_eight N q d t u)
          (eval_witt_vector_polynomial_map p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ (squared_base_times_linear_param N q t + 1)))
    (fun ch : grid_index_type (fun _ : Fin N => squared_base_times_linear_param N q t + 1) × (Fin (N - 1) → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) =>
      field_extension_degree p 1 ch.1 ≤ 4 * (squared_base_times_linear_param N q t : ℝ) + 3)
    (fun i => map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
        (X (index_type_injections.constant_1, i)) ^ cubic_expansion_param N q d t)
    (fun i ch => ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Fin N => squared_base_times_linear_param N q t + 1)
        (witt_vector_linear_combination_witt_vector_filtration_2 p N q d (squared_base_times_linear_param N q t + 1) i ch.2)
      (D p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ch.1 (P0 i)))
    (fun _ => {h | h ≠ 0 ∧ ∃ δ, h.IsHomogeneous δ ∧ δ ≤ composite_bound_function_witt_vector_filtration_2 N q d t})
    (fun i h => map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
        (aeval ![signed_determinant_polynomial (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun b j' => ((index_type_injections.y b j' : index_type_injections N q d), i)) j₁,
            signed_determinant_polynomial (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun b j' => ((index_type_injections.y b j' : index_type_injections N q d), i)) j₂] h))
    (δ₀ := d * (cubic_expansion_param N q d t + (triple_product_param N q d t : ℝ) + degree_bound_exponent_witt_vector_filtration_2 N q d t))
        (b := degree_bound_total N (squared_base_times_linear_param N q t) (triple_product_param N q d t))
    (fun ch hch => reduce_polynomial_identity_to_S ch hch)
        ⟨(0, 0), by
            simp only [field_extension_degree, Finsupp.support_zero, Finset.sum_empty, Finsupp.sum_zero_index,
                map_zero]; positivity⟩
    (fun i topologically_generates hNN => by
      obtain ⟨hb, h_main_bound, b_ne_zero_x, b_is_homogeneous, h_deform_prop, main_result_assembled_ultrametric_germ_davenport⟩ :=
          h_coord_height_2 p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (index_type_injections N q d × Fin d) N (squared_base_times_linear_param N q t)
        (triple_product_param N q d t) (fun b j => ((index_type_injections.y b j : index_type_injections N q d), i)) hN (hinj i)
        (lt_of_le_of_lt h_nonneg_n_kappa hp) (P0 i) (γ i) (h_eval_ne_zero_8 i) (unit_scaling_witness i) (hds i) topologically_generates
        (fun a I hI => hNN (I, a) hI) j₁ j₂ hj
      exact ⟨hb, ⟨b_ne_zero_x, h_main_bound, b_is_homogeneous, h_deform_prop⟩, main_result_assembled_ultrametric_germ_davenport⟩)
  choose δ h_delta_witness h_delta_bound_4 using fun i => (hG i).2
  refine ⟨fun i => shear_substitution_valuation_filter_submodule_properties (pair_element : (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (h i), δ,
    fun i => ⟨elementary_op_nonzero _ (hG i).1, elementary_op_preserves_homogeneity _ (h_delta_witness i), h_delta_bound_4 i⟩, ?_⟩
  have key := degree_bound_for_witt_vector_product hN σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ c h' h_b_le_c_n h_membership h δ h_delta_witness h_delta_bound_4 v_le_bound_expr
  refine mem_valuation_mono _ key ?_
  have hn3 : ((d * (cubic_expansion_param N q d t + triple_product_param N q d t + degree_bound_exponent_witt_vector_filtration_2 N q d t) + d * degree_bound_total N (squared_base_times_linear_param N q t)
      (triple_product_param N q d t) +
      d * composite_bound_function_witt_vector_filtration_2 N q d t : ℕ) : ℝ) ≤ half_degree_bound N q d t u := by exact_mod_cast degree_triple
  have h_n_ge_four : ((d * ((N + 1) * composite_bound_function_witt_vector_filtration_2 N q d t) + d * (cubic_expansion_param N q d t + composite_bound_function_witt_vector_filtration_2 N q d t) : ℕ) : ℝ) ≤
      half_degree_bound N q d t u := by
    exact_mod_cast square_cubic_bound
  push_cast at hn3 h_n_ge_four
  exact max_le (by linarith) (by linarith)

end multivariate_polynomial_homogeneous.polynomial_system_degree_bounds.witt_vector_filtration_2
