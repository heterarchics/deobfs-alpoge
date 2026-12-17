module

public import Proofs.zmod_sieve_equidistribution
public import Proofs.shear_matrix_equidistribution
public import Proofs.free_lattice_independence
public import Proofs.bilinear_form_lower_bound
public import Proofs.l2_tower_comparison_bound
public import Proofs.sieve_distance_bounds
public import Proofs.gauss_sum_approximation_3
public import Proofs.weighted_integral_cone
public import Proofs.independence_factorization

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.zmod_equidistribution_main

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {q Q : ℕ} [NeZero q] [NeZero Q] {a b : ℕ → ℝ → ℝ≥0}

theorem le_act_congr_y {Γ Δ' : Type} [Fintype Γ] [Fintype Δ'] {act : Γ → Δ' → Γ} {ξ : approximation_data_field_sieve_construction w Γ} {y y' : approximation_data_field_sieve_construction w Δ'}
    {δ : ℝ} (h : Le act ξ y δ) (hy : ∀ V, y.Y V = y'.Y V) : Le act ξ y' δ :=
  ⟨h.1, fun A V mem_v_all => by rw [← hy V]; exact h.2 A V mem_v_all⟩

theorem log_bound_from_zmod_solution {Q' : ℕ} [NeZero Q'] (J : w.field_sieve_data sc Q' a) (hX : ∃ X : product_finite_type → ZMod Q', uniform_random_variable X) :
    weighted_integral_sum_additive_combinatorics_sieve sc.n a a ≤ sc.n * Real.log sc.Y := by
  obtain ⟨X, hX⟩ := hX
  obtain ⟨P, h_weighted_homog_sum, _⟩ := prime_weight_structure.weight_exception_sum_bound.exists sc.ω (J.names X hX) sc.epsilon_lt_one
  have h7 := sc.ω.prime_lower_bound_2 P h_weighted_homog_sum
  have hlo : sc.lo ≤ (P : ℝ) := (sc.scaled_component_has P h_weighted_homog_sum).1
  have h_diag : (P : ℝ) ≤ sc.Y := (sc.scaled_component_has P h_weighted_homog_sum).2
  have h_r_bound_le_qy : 1 ≤ sc.Y := by
    have : (7 : ℝ) ≤ P := by exact_mod_cast h7
    linarith
  have hs : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < sc.Y := fun m μ h =>
    ⟨(J.supp m μ h).1, by linarith [(J.supp m μ h).2]⟩
  exact self_bound_by_log J.iterative_join.1 J.le_one h_r_bound_le_qy hs

theorem shift_by_integer_zmod_equidistribution_main {Δ : Type} [Fintype Δ] (κ : Δ → ℤ) :
    uniform_fiber_cardinality fun v : ZMod q × Δ => v.1 + ((κ v.2 : ℤ) : ZMod q) := by
  intro c
  have e : {v : ZMod q × Δ // v.1 + ((κ v.2 : ℤ) : ZMod q) = c} ≃ Δ :=
    { toFun := fun v => v.1.2
      invFun := fun d => ⟨(c - ((κ d : ℤ) : ZMod q), d), by simp⟩
      left_inv := fun v => by
        obtain ⟨⟨x, d⟩, boolean_component_weight⟩ := v
        ext <;> simp [← boolean_component_weight]
      right_inv := fun d => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card, mul_comm]

theorem pow_pow_two {T : ℝ} (hT : 0 < T) (r : ℝ) : (T ^ r) ^ 2 = T ^ (2 * r) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hT.le]
  ring_nf

theorem norm_bound_rk_shifted {X' : Type*} [MetricSpace X'] [normed_smul_metric_space X'] [katet_metric_space X'] {x F : X'} {θ : ℝ≥0}
    (h_theta_le_bound_2 : θ ≤ 1) (hip : inner_product_form x F = 0) {N T : ℝ} (hT : 0 < T) (hx : norm_from_origin x ^ 2 ≤ N) (hF : norm_from_origin F ^ 2 ≤ N)
    (hN : 2 * N ≤ T) : norm_from_origin (x ⊞₂ θ • F) ≤ T ^ (1 / 2 : ℝ) := by
  have h_siegel_exists : (0 : ℝ) ≤ θ := θ.2
  have h_theta_lt_one : (θ : ℝ) ≤ 1 := by exact_mod_cast h_theta_le_bound_2
  have h_theta_bound_3 : (θ : ℝ) ^ 2 ≤ 1 := by nlinarith
  have coeff_bound_6 := mul_le_mul h_theta_bound_3 hF (sq_nonneg _) zero_le_one
  have hs0 : 0 ≤ T ^ (1 / 2 : ℝ) := Real.rpow_nonneg hT.le _
  have pfaffian_as_determinant_of_submatrix : (T ^ (1 / 2 : ℝ)) ^ 2 = T := by rw [pow_pow_two hT]; norm_num
  have hsq : norm_from_origin (x ⊞₂ θ • F) ^ 2 ≤ (T ^ (1 / 2 : ℝ)) ^ 2 := by
    rw [pfaffian_as_determinant_of_submatrix, norm_sq_expansion, norm_smul_nnreal, inner_smul_right_normed_cone_structure, hip, mul_zero, mul_zero, add_zero, mul_pow]
    nlinarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg_normed_cone_structure_3 _) hs0 two_ne_zero).1 hsq

theorem analytic_bound_T_v2 (hT : sieve_condition sc) :
    2 / sc.T + 2 * sieve_decay_power sc 1 + 80 * (sieve_decay_power sc 1 * sc.T ^ (1 / 2000 : ℝ)) ≤ sieve_decay_power sc 2 ^ 2 := by
  have valuation_subring_integral : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
  have analytic_approx : 1 ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) valuation_subring_integral
  have h_t_pos_2 : 0 < sc.T := lt_of_lt_of_le one_pos analytic_approx
  have he1 : sieve_decay_power sc 1 = sc.T ^ (-(1 / 3) : ℝ) := by simp only [sieve_decay_power]; norm_num
  have e2_intertwining : sieve_decay_power sc 2 = sc.T ^ (-(1 / 9) : ℝ) := by simp only [sieve_decay_power]; norm_num
  have hE : sieve_decay_power sc 1 * sc.T ^ (1 / 2000 : ℝ) = sc.T ^ (-(1 / 3) + 1 / 2000 : ℝ) := by
    rw [he1, ← Real.rpow_add h_t_pos_2]
  have sc_reaches_one_le : 1 ≤ sc.T ^ (1 / 2000 : ℝ) := Real.one_le_rpow analytic_approx (by norm_num)
  have h_tail_bound : 1 / sc.T ≤ sieve_decay_power sc 1 * sc.T ^ (1 / 2000 : ℝ) := by
    rw [hE, one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  have h_tail_sum_bound_2 : sieve_decay_power sc 1 ≤ sieve_decay_power sc 1 * sc.T ^ (1 / 2000 : ℝ) :=
    le_mul_of_one_le_right (by rw [he1]; exact Real.rpow_nonneg h_t_pos_2.le _) sc_reaches_one_le
  have h_valuation_sum_2 : (84 : ℝ) ≤ sc.T ^ (1991 / 18000 : ℝ) := by
    have hb : (84 : ℝ) ^ 10 ≤ sc.T := by
      have h1 : (84 : ℝ) ^ 10 ≤ 10 ^ 20 := by norm_num
      have h2 : (10 : ℝ) ^ 20 ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      exact h1.trans (h2.trans valuation_subring_integral)
    have hr := Real.rpow_le_rpow (by positivity) hb (by norm_num : (0 : ℝ) ≤ 1 / 10)
    have h_pow_one_tenth : ((84 : ℝ) ^ 10) ^ ((1 : ℝ) / 10) = 84 := by
      rw [show ((1 : ℝ) / 10) = ((10 : ℕ) : ℝ)⁻¹ by norm_num]
      exact Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)
    rw [h_pow_one_tenth] at hr
    exact hr.trans (Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num))
  have hsplit : sieve_decay_power sc 2 ^ 2 = sc.T ^ (1991 / 18000 : ℝ) * (sieve_decay_power sc 1 * sc.T ^ (1 / 2000 : ℝ)) := by
    rw [hE, ← Real.rpow_add h_t_pos_2, e2_intertwining, pow_pow_two h_t_pos_2]; norm_num
  have hEpos : 0 ≤ sieve_decay_power sc 1 * sc.T ^ (1 / 2000 : ℝ) := by rw [hE]; exact Real.rpow_nonneg h_t_pos_2.le _
  rw [hsplit]
  have h_ramsey_bound : 2 / sc.T = 2 * (1 / sc.T) := by ring
  linarith only [h_ramsey_bound, h_tail_bound, h_tail_sum_bound_2, mul_le_mul_of_nonneg_right h_valuation_sum_2 hEpos]

theorem distance_bound_shifted_characters {θ : ℝ≥0} (h_14 : ∀ m μ, a m μ ≤ θ) (h_theta_le_bound_2 : θ ≤ 1) (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q)
    (pair_second_component : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hT : sieve_condition sc) (_J : w.field_sieve_data sc Q a)
    {Q₂ : ℕ} [NeZero Q₂] (hQ₂ : (Q : ℝ) * sc.T ^ 10 ≤ Q₂) (h_q2_ne_q : Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ)) (h_approx_cond_5 : w.field_sieve_data sc Q₂ a) {ζ : structure_with_cell_distance_bound w sc q a} (hζ : approximation_structure_zmod_equidistribution_main ζ)
    {Δ : Type} [Fintype Δ] {β : product_finite_type → Δ} (hβ : Loc β) (h_beta_in_u : uniform_random_variable β) (hH : H β ≤ sc.T ^ (1 / 1000 : ℝ)) {X : product_finite_type → ZMod q} (hX : uniform_random_variable X)
    (beta_exists : Indep X β) (κ : Δ → ℤ) (hκ : ∀ d, |(κ d : ℝ)| * sc.T ^ 4 ≤ q) :
    dist (ζ.Y (shift_label X (κ ∘ β)) ⊞₂ θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant β) (ζ.Y X ⊞₂ θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant β) ≤
      sieve_decay_power sc 2 := by
  have valuation_subring_integral : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
  have analytic_approx : 1 ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) valuation_subring_integral
  have h_t_pos_2 : 0 < sc.T := lt_of_lt_of_le one_pos analytic_approx
  have t_plus_s1_ne : 1 ≤ sc.T ^ 10 := one_le_pow₀ analytic_approx
  have zero_character_bounded_denominator : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have h_mem_3 : (q : ℝ) ≤ Q := le_trans (le_mul_of_one_le_right zero_character_bounded_denominator t_plus_s1_ne) hQ
  have smooth_fn_bound : ∀ d, |(κ d : ℝ)| * sc.T ^ 4 ≤ Q := fun d => (hκ d).trans h_mem_3
  have h_upper_unipotent_eq := Indep.rel_update hX beta_exists fun d => Equiv.addRight ((κ d : ℤ) : ZMod q)
  have h_comp_data : uniform_random_variable (shift_label X (κ ∘ β)) := h_upper_unipotent_eq.1
  have h_shift_indep_3 : Indep (shift_label X (κ ∘ β)) β := h_upper_unipotent_eq.2
  set F := kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant β with h_theta_zero_linear
  set u := ζ.Y X with hu_def
  set u' := ζ.Y (shift_label X (κ ∘ β)) with h_u_prime_def
  let y : approximation_data_field_sieve_construction w (ZMod q × Δ) :=
    add (preimage_2 Prod.fst prod_fst_is_valid ζ.toapproximation_data_field_sieve_construction) (perturbed_element_construction θ Prod.snd (zero_2 : approximation_data_field_sieve_construction w (ZMod q × Δ)))
  have term_zhoazb : ∀ V : product_finite_type → ZMod q × Δ,
      y.Y V = ζ.Y (fun o => (V o).1) ⊞₂ θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => (V o).2) := by
    intro V
    show ζ.Y (fun o => (V o).1) ⊞₂ ((0 : w.A.M.F) ⊞₂ θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => (V o).2)) = _
    rw [op_commutativity (0 : w.A.M.F), op_zero_right]
  have L1 : Le (fun (b : ZMod Q) (v : ZMod q × Δ) => zmod_add_from_other_mod Q q b v.1) _J.toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction y (sieve_decay_power sc 1) :=
    le_monotone_under_add_right (le_map_index (l2_comparison_with_zeta (fun m μ => le_refl (a m μ)) _J _J hQ₂ h_q2_ne_q h_approx_cond_5 hζ hQ pair_second_component hT)
      (prod_fst_is_valid (Γ := ZMod q) (Φ := Δ))) _
  have h_torsion : Le (fun (b : ZMod Q) (v : ZMod q × Δ) => b + ((κ v.2 : ℤ) : ZMod Q)) _J.toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction
      (perturbed_element_construction θ Prod.snd (zero_2 : approximation_data_field_sieve_construction w (ZMod q × Δ))) (sieve_decay_power sc 1) := by
    refine ⟨fun v => (Equiv.addRight _).bijective, fun A V mem_v_all => ?_⟩
    obtain ⟨hA, hV, a_subset_v⟩ := (indep_pair_iff_probabilistic_independence_bounds_3 (E := A) (E' := V)).1 mem_v_all
    obtain ⟨hV1, hV2, -⟩ := (indep_pair_iff_probabilistic_independence_bounds_3 (E := fun o => (V o).1) (E' := fun o => (V o).2)).1 hV
    have indep_v : Indep A (fun o => (V o).2) := a_subset_v.mono (fun _ _ h => h) (fun _ _ h => by simp only [h])
    have h_coeff_vanishes_2 : H (fun o => (V o).2) ≤ sc.T ^ (1 / 1000 : ℝ) := by
      rw [uniform_random_variable.H hV2]; rw [uniform_random_variable.H h_beta_in_u] at hH; exact hH
    have h := shifted_evaluation_bounds.dist_bound_main_estimate hT pair_second_component _J h_14 hA hV2.1 indep_v h_coeff_vanishes_2 κ smooth_fn_bound
    show dist (_J.Y A ⊞₂ ((0 : w.A.M.F) ⊞₂ θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => (V o).2)))
      (_J.Y (fun o => A o + ((κ (V o).2 : ℤ) : ZMod Q)) ⊞₂
        ((0 : w.A.M.F) ⊞₂ θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => (V o).2))) ≤ sieve_decay_power sc 1
    rw [op_commutativity (0 : w.A.M.F), op_zero_right, dist_comm]
    exact h
  have L2 : Le (fun (b : ZMod Q) (v : ZMod q × Δ) => b + ((κ v.2 : ℤ) : ZMod Q)) _J.toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction y
      (sieve_decay_power sc 1) :=
    le_act_congr_y (le_monotone_under_add_right h_torsion (preimage_2 Prod.fst prod_fst_is_valid ζ.toapproximation_data_field_sieve_construction))
      (fun V => op_commutativity _ _)
  have good_point_analytic_differentiability := le_compose L1 L2
  let χ : ZMod q × Δ → ZMod q := fun v => v.1 + ((κ v.2 : ℤ) : ZMod q)
  have L : Le (fun (b : ZMod Q) (v : ZMod q × Δ) => b + (((χ v).val : ℕ) : ZMod Q)) _J.toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction y
      (4 * sieve_decay_power sc 1) := by
    refine ⟨fun v => (Equiv.addRight _).bijective, fun A V mem_v_all => ?_⟩
    obtain ⟨hA, hV, a_subset_v⟩ := (indep_pair_iff_probabilistic_independence_bounds_3 (E := A) (E' := V)).1 mem_v_all
    obtain ⟨hV1, hV2, v_bound⟩ := (indep_pair_iff_probabilistic_independence_bounds_3 (E := fun o => (V o).1) (E' := fun o => (V o).2)).1 hV
    have h1 := good_point_analytic_differentiability.2 A V mem_v_all
    have h2 := shifted_evaluation_bounds.distribution_approximation_bound_shifted_evaluation_bounds hT pair_second_component hQ _J hA hV1 hV2.1 a_subset_v v_bound κ hκ
    calc dist (_J.Y A ⊞₂ y.Y V) (_J.Y (fun o => A o + (((χ (V o)).val : ℕ) : ZMod Q)) ⊞₂ y.Y V)
        ≤ dist (_J.Y A ⊞₂ y.Y V)
            (_J.Y (fun o => A o + (((V o).1.val : ℕ) : ZMod Q) + ((κ (V o).2 : ℤ) : ZMod Q)) ⊞₂ y.Y V) +
          dist (_J.Y (fun o => A o + (((V o).1.val : ℕ) : ZMod Q) + ((κ (V o).2 : ℤ) : ZMod Q)) ⊞₂ y.Y V)
            (_J.Y (fun o => A o + (((χ (V o)).val : ℕ) : ZMod Q)) ⊞₂ y.Y V) := dist_triangle _ _ _
      _ ≤ (sieve_decay_power sc 1 + sieve_decay_power sc 1) + (2 * sieve_decay_power sc 1 + 0) := by
          refine add_le_add h1 (le_trans (op_lipschitz _ _ _ _) ?_)
          rw [dist_self]
          exact add_le_add h2 le_rfl
      _ = 4 * sieve_decay_power sc 1 := by ring
  have hG : weighted_integral_sum_additive_combinatorics_sieve sc.n a a ≤ sc.T ^ (1 / 1000 : ℝ) :=
    (log_bound_from_zmod_solution _J ⟨_, (probabilistic_independence_bounds.exists_independent_rename (ZMod Q) hX.1).choose_spec.1⟩).trans hT.2.1
  set height_cardinality_instances : ℝ := sc.T ^ (1 / 2000 : ℝ) with sc_reaches_class_def
  have sc_reaches_one_le : 1 ≤ height_cardinality_instances := Real.one_le_rpow analytic_approx (by norm_num)
  have h_le_t_6 : height_cardinality_instances ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  have kronecker_delta_index_expr : height_cardinality_instances ^ 2 = sc.T ^ (1 / 1000 : ℝ) := by
    rw [sc_reaches_class_def, ← Real.rpow_natCast, ← Real.rpow_mul h_t_pos_2.le]; norm_num
  have hga : weighted_integral_sum_additive_combinatorics_sieve sc.n a a ≤ height_cardinality_instances ^ 2 := kronecker_delta_index_expr ▸ hG
  have deriv_u_eq_one : uniform_random_variable (shifted_pair X β) := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hX, h_beta_in_u, beta_exists⟩
  have h_y_pow_ne_zero : ∀ V : product_finite_type → ZMod q × Δ, uniform_random_variable V → norm_from_origin (y.Y V) ≤ sc.T ^ (1 / 2 : ℝ) := by
    intro V hV
    obtain ⟨hV1, hV2, v_bound⟩ := (indep_pair_iff_probabilistic_independence_bounds_3 (E := fun o => (V o).1) (E' := fun o => (V o).2)).1 hV
    rw [term_zhoazb]
    have h_inner_prod_zero_3 : inner_product_form (ζ.Y fun o => (V o).1) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => (V o).2) = 0 :=
      (indep_conditional_expectation_orthogonality (W := w.A.toadmissible_structure_entropy_decomposition_determinant) v_bound (ζ.fix _ hV1)).2
    have log_lead_exists : norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => (V o).2) ^ 2 ≤ sc.T ^ (1 / 1000 : ℝ) := by
      rw [norm_sq_W_eq_H hV2.1, uniform_random_variable.H hV2]; rw [uniform_random_variable.H h_beta_in_u] at hH; exact hH
    have hnx := abs_le.1 (hζ.sq_norm_eq_integral_sq _ hV1)
    have not_in_t1 : 1 / sc.T ≤ 1 := by rw [div_le_one h_t_pos_2]; exact analytic_approx
    have height_one_spectrum_of_maximal : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
    have pfaffian_as_determinant_of_submatrix : (sc.T ^ (1 / 2 : ℝ)) ^ 2 = sc.T := by rw [pow_pow_two h_t_pos_2]; norm_num
    have hs0 : 0 ≤ sc.T ^ (1 / 2 : ℝ) := Real.rpow_nonneg h_t_pos_2.le _
    have h_t_sq_ge_9 : (9 : ℝ) ≤ sc.T :=
      le_trans (le_trans (by norm_num : (9 : ℝ) ≤ 10 ^ 1) (pow_le_pow_right₀ (by norm_num) (by norm_num))) valuation_subring_integral
    have h_unit_valuation : 3 ≤ sc.T ^ (1 / 2 : ℝ) := by nlinarith only [pfaffian_as_determinant_of_submatrix, h_t_sq_ge_9, hs0]
    refine norm_bound_rk_shifted h_theta_le_bound_2 h_inner_prod_zero_3 h_t_pos_2 (N := sc.T ^ (1 / 1000 : ℝ) + 1)
      (by linarith only [hnx.2, hG, not_in_t1]) (by linarith only [log_lead_exists]) ?_
    nlinarith only [height_one_spectrum_of_maximal, pfaffian_as_determinant_of_submatrix, h_unit_valuation, hs0]
  have hip := bilinear_form_lower_bound_zmod_equidistribution_main hT sc_reaches_one_le h_le_t_6 hga hga χ (shift_by_integer_zmod_equidistribution_main κ) _J y h_y_pow_ne_zero L hQ pair_second_component _J hζ deriv_u_eq_one
  rw [term_zhoazb] at hip
  change weighted_integral_sum_additive_combinatorics_sieve sc.n a a - sieve_decay_power sc 1 - 10 * (4 * sieve_decay_power sc 1) * height_cardinality_instances ≤ inner_product_form (u ⊞₂ θ • F) u' at hip
  have norm_sq_eq_3 := abs_le.1 (hζ.sq_norm_eq_integral_sq X hX)
  have h_has_fderiv := abs_le.1 (hζ.sq_norm_eq_integral_sq _ h_comp_data)
  have h0 : inner_product_form u F = 0 := (indep_conditional_expectation_orthogonality (W := w.A.toadmissible_structure_entropy_decomposition_determinant) beta_exists (ζ.fix X hX)).2
  have k_nonneg : inner_product_form u' F = 0 := (indep_conditional_expectation_orthogonality (W := w.A.toadmissible_structure_entropy_decomposition_determinant) h_shift_indep_3 (ζ.fix _ h_comp_data)).2
  set f := θ • F with hf_def
  have rational_in_zmultiples_implies_zero : inner_product_form u f = 0 := by rw [hf_def, inner_smul_right_normed_cone_structure, h0, mul_zero]
  have h_equiv_eq : inner_product_form u' f = 0 := by rw [hf_def, inner_smul_right_normed_cone_structure, k_nonneg, mul_zero]
  have hn1 : norm_from_origin (u ⊞₂ f) ^ 2 = norm_from_origin u ^ 2 + norm_from_origin f ^ 2 := by rw [norm_sq_expansion, rational_in_zmultiples_implies_zero]; ring
  have hn2 : norm_from_origin (u' ⊞₂ f) ^ 2 = norm_from_origin u' ^ 2 + norm_from_origin f ^ 2 := by rw [norm_sq_expansion, h_equiv_eq]; ring
  have hsup : inner_product_form (u ⊞₂ f) u' + inner_product_form (u ⊞₂ f) f ≤ inner_product_form (u ⊞₂ f) (u' ⊞₂ f) := additive_pairing _ _ _
  have hff : norm_from_origin f ^ 2 ≤ inner_product_form (u ⊞₂ f) f := by
    have h := additive_pairing f u f
    rw [inner_symm_normed_cone_structure f u, rational_in_zmultiples_implies_zero, norm_sq_eq_sq_norm, zero_add] at h
    rwa [inner_symm_normed_cone_structure]
  have modular_difference_expression_derivative : dist (u' ⊞₂ f) (u ⊞₂ f) ^ 2 ≤ 2 / sc.T + 2 * sieve_decay_power sc 1 + 80 * (sieve_decay_power sc 1 * height_cardinality_instances) := by
    rw [dist_sq_expansion_normed_cone_structure, hn1, hn2, inner_symm_normed_cone_structure (u' ⊞₂ f)]
    have h_ramsey_bound : 2 / sc.T = 1 / sc.T + 1 / sc.T := by ring
    linarith only [hsup, hff, hip, norm_sq_eq_3.2, h_has_fderiv.2, h_ramsey_bound]
  have h_tail_sum_nonneg_4 : 0 ≤ sieve_decay_power sc 2 := Real.rpow_nonneg h_t_pos_2.le _
  exact (pow_le_pow_iff_left₀ dist_nonneg h_tail_sum_nonneg_4 two_ne_zero).1 (modular_difference_expression_derivative.trans (sc_reaches_class_def ▸ analytic_bound_T_v2 hT))

end spectral_character_approximation.zmod_equidistribution_main
