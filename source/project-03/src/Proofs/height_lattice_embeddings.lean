module
public import Proofs.nonnegativity_thresholds

public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open NumberField

theorem number_field_approximation_existence_height_and_lattice_definitions (C : ℕ → ℕ → ℕ) (hCF : skolem_mahler_lempel_solution) (h_20 : torsion_order_bound_height_and_lattice_definitions)
    (hRS : subsequence_decomposition) (hC : uniform_discriminant_bound_height_and_lattice_definitions_3 C) {k H : ℕ} {a : Fin k → ℤ} {u : ℕ → ℤ}
    (hu : bounded_recurrence_conditions k H a u) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (σ : K →+* ℂ) (τ : K →+* K) (L : ℕ),
      (∀ x, σ (τ x) = starRingEnd ℂ (σ x)) ∧ Module.finrank ℚ K ≤ k.factorial ∧ 0 < L ∧
      L ≤ power_2d_d_plus_1 (Module.finrank ℚ K) ∧
      Real.log |(discr K : ℝ)| ≤ ((C k (Module.finrank ℚ K) * (1 + k * H) : ℕ) : ℝ) ∧
      ∀ r < L, ∃ (n : ℕ) (α e : Fin n → K), n ≤ k ∧ multiplicative_independence_height_and_lattice_definitions α ∧
        (∀ s, e s ≠ 0) ∧ (∀ s, log_height_single_element (α s) ≤ bound_k_H_d k H (Module.finrank ℚ K)) ∧
        (∀ s, log_height_single_element (e s) ≤ bound_k_H_d k H (Module.finrank ℚ K)) ∧
        ∀ m, ((u (L * m + r) : ℤ) : ℂ) = weighted_power_sum_height_and_lattice_definitions (fun s => σ (e s)) (fun s => σ (α s)) m := by
  obtain ⟨K, residue_field_alg_inst, iN, σ, τ, β, γ, total_coeff_degree, hτ, hinj, kernel_nonzero, hadj, quot_bound, group_convolution_form, h_house_bound_7, hcf⟩ :=
    hCF k H a u hu
  obtain ⟨L, l_pos, h_good_structure_bound, h_exp_growth⟩ := h_20 K
  refine ⟨K, residue_field_alg_inst, iN, σ, τ, L, hτ, total_coeff_degree, l_pos, h_good_structure_bound, ?_, ?_⟩
  · refine (hC k (Module.finrank ℚ K) K rfl β hadj).trans ?_
    push_cast
    have h0 : (0 : ℝ) ≤ C k (Module.finrank ℚ K) := Nat.cast_nonneg _
    exact mul_le_mul_of_nonneg_left (by linarith) h0
  · intro r hr
    obtain ⟨n, α, e, hnk, hnd, he, log_height_bound, h_approx_main, fiber_product_construction⟩ :=
      hRS K k L H (bound_k_H k H) β γ hinj kernel_nonzero l_pos h_exp_growth quot_bound h_house_bound_7 r hr
    refine ⟨n, α, e, hnk, hnd, he, fun s => ?_, fun s => ?_, fun m => ?_⟩
    · have hk : 1 ≤ k := by have := s.isLt; omega
      have hN : L * H ≤ bound_k_H_d k H (Module.finrank ℚ K) := by
        unfold bound_k_H_d
        calc L * H ≤ power_2d_d_plus_1 (Module.finrank ℚ K) * H := Nat.mul_le_mul_right _ h_good_structure_bound
          _ ≤ bound_k_H        k H + power_2d_d_plus_1 (Module.finrank ℚ K) * H + 1 := by omega
          _ ≤ k * (bound_k_H   k H + power_2d_d_plus_1 (Module.finrank ℚ K) * H + 1) :=
            Nat.le_mul_of_pos_left _ hk
      refine (log_height_bound s).trans ?_
      exact_mod_cast hN
    · have hN : k * (bound_k_H k H + L * H + 1) ≤ bound_k_H_d k H (Module.finrank ℚ K) := by
        unfold bound_k_H_d
        exact Nat.mul_le_mul_left _ (by have := Nat.mul_le_mul_right H h_good_structure_bound; omega)
      refine (h_approx_main s).trans ?_
      exact_mod_cast hN
    · calc ((u (L * m + r) : ℤ) : ℂ) = σ ((u (L * m + r) : ℤ) : K) := (map_intCast σ _).symm
        _ = σ (∑ j, γ j * β j ^ (L * m + r)) := by rw [hcf]
        _ = σ (∑ s, e s * α s ^ m) := by rw [fiber_product_construction m]
        _ = weighted_power_sum_height_and_lattice_definitions (fun s => σ (e s)) (fun s => σ (α s)) m := by
          simp [weighted_power_sum_height_and_lattice_definitions, map_sum, map_mul, map_pow]

theorem algebraic_elements_injective_embedding {K : Type} [Field K] {n : ℕ} (σ : K →+* ℂ)
    {α : Fin n → K} (hα : multiplicative_independence_height_and_lattice_definitions α) : Function.Injective fun s => σ (α s) := by
  intro i j hij
  have h : α i = α j := σ.injective hij
  by_contra kernel_nonzero
  exact hα.2 i j kernel_nonzero 1 one_pos (by rw [h, div_self (hα.1 j), one_pow])

theorem norm_attains_maximum {K : Type} [Field K] {n : ℕ} (σ : K →+* ℂ) (α : Fin n → K) (hn : 0 < n) :
    ∃ R : ℝ, (∃ s, ‖σ (α s)‖ = R) ∧ ∀ s, ‖σ (α s)‖ ≤ R := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨s, -, hs⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun s => ‖σ (α s)‖)
  exact ⟨_, ⟨s, hs.symm⟩, fun t => Finset.le_sup' (fun s => ‖σ (α s)‖) (Finset.mem_univ t)⟩

theorem main_result_variant_one_height_and_lattice_definitions (A : ℕ → ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ)
    (hCF : skolem_mahler_lempel_solution) (h_20 : torsion_order_bound_height_and_lattice_definitions) (hRS : subsequence_decomposition) (coproduct_pair_prop : real_valued_linear_combination)
    (hCS : sign_consistency_of_real_parts A) (h_reduction_bound : negative_real_persistence) (hC : uniform_discriminant_bound_height_and_lattice_definitions_3 C) :
    eventual_nonnegativity_property (sup_bound_A_C_k_H A C) := by
  intro k H a u hu homogeneous_form_eval_diophantine_approximation_main_2 m₀ hm₀
  obtain ⟨K, residue_field_alg_inst, iN, σ, τ, L, hτ, total_coeff_degree, l_pos, h_good_structure_bound, hD, aeval_gen_zero⟩ :=
    number_field_approximation_existence_height_and_lattice_definitions C hCF h_20 hRS hC hu
  obtain ⟨h_eventually_at_top, h_aeval_substitution⟩ := Filter.eventually_atTop.1 homogeneous_form_eval_diophantine_approximation_main_2
  have hr : m₀ % L < L := Nat.mod_lt _ l_pos
  obtain ⟨n, α, e, hnk, hnd, he, log_height_bound, h_approx_main, fiber_product_construction⟩ := aeval_gen_zero (m₀ % L) hr
  have div_add_mod_eq : L * (m₀ / L) + m₀ % L = m₀ := Nat.div_add_mod m₀ L
  have hW : ∀ m, (weighted_power_sum_height_and_lattice_definitions (fun s => σ (e s)) (fun s => σ (α s)) m).im = 0 := by
    intro m; rw [← fiber_product_construction m]; simp
  have subalg_chart_height : ∀ m, (weighted_power_sum_height_and_lattice_definitions (fun s => σ (e s)) (fun s => σ (α s)) m).re = u (L * m + m₀ % L) := by
    intro m; rw [← fiber_product_construction m]; simp
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have h := subalg_chart_height (m₀ / L)
    simp only [weighted_power_sum_height_and_lattice_definitions, Finset.univ_eq_empty, Finset.sum_empty, Complex.zero_re] at h
    rw [← div_add_mod_eq]
    exact_mod_cast h.le
  obtain ⟨R, hR1, valuation_compat⟩ := norm_attains_maximum σ α hn
  have h_r_nonneg : 0 < R := by
    obtain ⟨s, hs⟩ := hR1
    rw [← hs, norm_pos_iff]
    exact (map_ne_zero σ).2 (hnd.1 s)
  have hV : ∀ m, (restricted_weighted_power_sum (fun s => σ (e s)) (fun s => σ (α s)) R m).im = 0 :=
    fun m => coproduct_pair_prop n _ _ (algebraic_elements_injective_embedding σ hnd) hW R m
  have bounded_dep_constant := fun m hm =>
    hCS K σ τ hτ n (bound_k_H_d k H (Module.finrank ℚ K)) (C k (Module.finrank ℚ K) * (1 + k * H))
      α e hnd he log_height_bound h_approx_main hD hW R hR1 valuation_compat m hm
  have hq : bound_A_n_d_h_D A n (Module.finrank ℚ K) (bound_k_H_d k H (Module.finrank ℚ K))
      (C k (Module.finrank ℚ K) * (1 + k * H)) ≤ m₀ / L := by
    have h1 := Finset.le_sup (f := fun n => bound_A_n_d_h_D A n (Module.finrank ℚ K)
      (bound_k_H_d k H (Module.finrank ℚ K)) (C k (Module.finrank ℚ K) * (1 + k * H)))
      (Finset.mem_range.2 (Nat.lt_succ_of_le hnk))
    have h2 := Finset.le_sup (f := fun d => power_2d_d_plus_1 d * ((Finset.range (k + 1)).sup
      (fun n => bound_A_n_d_h_D A n d (bound_k_H_d k H d) (C k d * (1 + k * H))) + 1))
      (Finset.mem_range.2 (Nat.lt_succ_of_le total_coeff_degree))
    refine Nat.le_of_succ_le ((Nat.le_div_iff_mul_le l_pos).2 ?_)
    rw [mul_comm]
    exact (Nat.mul_le_mul h_good_structure_bound (Nat.succ_le_succ h1)).trans (h2.trans hm₀)
  by_contra hneg
  rw [not_le] at hneg
  have weighted_sum_real_neg : (weighted_power_sum_height_and_lattice_definitions (fun s => σ (e s)) (fun s => σ (α s)) (m₀ / L)).re < 0 := by
    rw [subalg_chart_height, div_add_mod_eq]; exact_mod_cast hneg
  have h_finite_dim_2 : (restricted_weighted_power_sum (fun s => σ (e s)) (fun s => σ (α s)) R (m₀ / L)).re < 0 := by
    rcases (bounded_dep_constant _ hq).2 with h | h
    · exact absurd h.1 (not_lt.2 weighted_sum_real_neg.le)
    · exact h.2
  obtain ⟨m', hm', h_remainder_17⟩ := h_reduction_bound n _ _ R h_r_nonneg hV _ h_finite_dim_2 (max (m₀ / L) h_eventually_at_top)
  have h_re_neg : (weighted_power_sum_height_and_lattice_definitions (fun s => σ (e s)) (fun s => σ (α s)) m').re < 0 := by
    rcases (bounded_dep_constant m' (hq.trans ((le_max_left _ _).trans hm'))).2 with h | h
    · exact absurd h.2 (not_lt.2 h_remainder_17.le)
    · exact h.1
  rw [subalg_chart_height] at h_re_neg
  have h_det_norm_lower_bound : h_eventually_at_top ≤ L * m' + m₀ % L := by
    have := (le_max_right _ _).trans hm'
    have := Nat.le_mul_of_pos_left m' l_pos
    omega
  have := h_aeval_substitution _ h_det_norm_lower_bound
  have h' : (0 : ℝ) ≤ u (L * m' + m₀ % L) := by exact_mod_cast this
  linarith

theorem main_result_variant_two_height_and_lattice_definitions (A : ℕ → ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ)
    (hCF : skolem_mahler_lempel_solution) (h_20 : torsion_order_bound_height_and_lattice_definitions) (hRS : subsequence_decomposition) (coproduct_pair_prop : real_valued_linear_combination)
    (hCS : sign_consistency_of_real_parts A) (h_extend_w : bounded_negativity_window) (hC : uniform_discriminant_bound_height_and_lattice_definitions_3 C) :
    finite_nonnegativity_property (sup_bound_A_C_k_H_with_extra A C) := by
  intro k H a u hu h_kernel_nonzero_2 m₀
  by_contra hneg
  rw [not_le] at hneg
  obtain ⟨K, residue_field_alg_inst, iN, σ, τ, L, hτ, total_coeff_degree, l_pos, h_good_structure_bound, hD, aeval_gen_zero⟩ :=
    number_field_approximation_existence_height_and_lattice_definitions C hCF h_20 hRS hC hu
  have hr : m₀ % L < L := Nat.mod_lt _ l_pos
  obtain ⟨n, α, e, hnk, hnd, he, log_height_bound, h_approx_main, fiber_product_construction⟩ := aeval_gen_zero (m₀ % L) hr
  have div_add_mod_eq : L * (m₀ / L) + m₀ % L = m₀ := Nat.div_add_mod m₀ L
  have hW : ∀ m, (weighted_power_sum_height_and_lattice_definitions (fun s => σ (e s)) (fun s => σ (α s)) m).im = 0 := by
    intro m; rw [← fiber_product_construction m]; simp
  have subalg_chart_height : ∀ m, (weighted_power_sum_height_and_lattice_definitions (fun s => σ (e s)) (fun s => σ (α s)) m).re = u (L * m + m₀ % L) := by
    intro m; rw [← fiber_product_construction m]; simp
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have h := subalg_chart_height (m₀ / L)
    simp only [weighted_power_sum_height_and_lattice_definitions, Finset.univ_eq_empty, Finset.sum_empty, Complex.zero_re] at h
    rw [div_add_mod_eq] at h
    have h' : (u m₀ : ℝ) < 0 := by exact_mod_cast hneg
    linarith
  obtain ⟨R, hR1, valuation_compat⟩ := norm_attains_maximum σ α hn
  have hV : ∀ m, (restricted_weighted_power_sum (fun s => σ (e s)) (fun s => σ (α s)) R m).im = 0 :=
    fun m => coproduct_pair_prop n _ _ (algebraic_elements_injective_embedding σ hnd) hW R m
  have bounded_dep_constant := fun m hm =>
    hCS K σ τ hτ n (bound_k_H_d k H (Module.finrank ℚ K)) (C k (Module.finrank ℚ K) * (1 + k * H))
      α e hnd he log_height_bound h_approx_main hD hW R hR1 valuation_compat m hm
  set T := bound_A_n_d_h_D A n (Module.finrank ℚ K) (bound_k_H_d k H (Module.finrank ℚ K))
      (C k (Module.finrank ℚ K) * (1 + k * H))
  set boolean_formula := bound_n_d_h n (Module.finrank ℚ K) (bound_k_H_d k H (Module.finrank ℚ K))
  have hbound : L * (T + boolean_formula + 1) ≤ sup_bound_A_C_k_H_with_extra A C k H := by
    have h1 := Finset.le_sup (f := fun n => bound_A_n_d_h_D A n (Module.finrank ℚ K)
      (bound_k_H_d k H (Module.finrank ℚ K)) (C k (Module.finrank ℚ K) * (1 + k * H)) +
        bound_n_d_h n (Module.finrank ℚ K) (bound_k_H_d k H (Module.finrank ℚ K)))
      (Finset.mem_range.2 (Nat.lt_succ_of_le hnk))
    have h2 := Finset.le_sup (f := fun d => power_2d_d_plus_1 d * ((Finset.range (k + 1)).sup
      (fun n => bound_A_n_d_h_D A n d (bound_k_H_d k H d) (C k d * (1 + k * H)) +
        bound_n_d_h n d (bound_k_H_d k H d)) + 1))
      (Finset.mem_range.2 (Nat.lt_succ_of_le total_coeff_degree))
    exact (Nat.mul_le_mul h_good_structure_bound (Nat.succ_le_succ h1)).trans h2
  have h_det_norm_lower_bound : sup_bound_A_C_k_H_with_extra A C k H < m₀ :=
    not_le.1 fun hle => not_le.2 hneg (h_kernel_nonzero_2 m₀ hle)
  have hq : T ≤ m₀ / L := by
    refine Nat.le_of_succ_le ((Nat.le_div_iff_mul_le l_pos).2 ?_)
    rw [mul_comm]
    exact (Nat.mul_le_mul_left L (by omega : T + 1 ≤ T + boolean_formula + 1)).trans (hbound.trans h_det_norm_lower_bound.le)
  have weighted_sum_real_neg : (weighted_power_sum_height_and_lattice_definitions (fun s => σ (e s)) (fun s => σ (α s)) (m₀ / L)).re < 0 := by
    rw [subalg_chart_height, div_add_mod_eq]; exact_mod_cast hneg
  have h_finite_dim_2 : (restricted_weighted_power_sum (fun s => σ (e s)) (fun s => σ (α s)) R (m₀ / L)).re < 0 := by
    rcases (bounded_dep_constant _ hq).2 with h | h
    · exact absurd h.1 (not_lt.2 weighted_sum_real_neg.le)
    · exact h.2
  obtain ⟨m', h_one_le_2, m_le_neg_one, h_remainder_17⟩ :=
    h_extend_w K σ τ hτ n (bound_k_H_d k H (Module.finrank ℚ K)) α e R hnd.1 log_height_bound h_approx_main hV ⟨_, h_finite_dim_2⟩ T
  have h_re_neg : (weighted_power_sum_height_and_lattice_definitions (fun s => σ (e s)) (fun s => σ (α s)) m').re < 0 := by
    rcases (bounded_dep_constant m' h_one_le_2).2 with h | h
    · exact absurd h.2 (not_lt.2 h_remainder_17.le)
    · exact h.1
  rw [subalg_chart_height] at h_re_neg
  have h_j_bound_2 : L * m' + m₀ % L ≤ sup_bound_A_C_k_H_with_extra A C k H := by
    have reduction_coordinate_height_dichotomy : L * m' + m₀ % L < L * (T + boolean_formula + 1) := by
      have h7 : L * (m' + 1) ≤ L * (T + boolean_formula + 1) := Nat.mul_le_mul_left _ (by omega)
      rw [Nat.mul_succ] at h7
      omega
    omega
  have := h_kernel_nonzero_2 _ h_j_bound_2
  have h' : (0 : ℝ) ≤ u (L * m' + m₀ % L) := by exact_mod_cast this
  linarith

theorem main_result_variant_three (A : ℕ → ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ)
    (hCF : skolem_mahler_lempel_solution) (h_20 : torsion_order_bound_height_and_lattice_definitions) (hRS : subsequence_decomposition) (coproduct_pair_prop : real_valued_linear_combination)
    (m_le_g : height_ratio_bound_height_and_lattice_definitions_2) (h_height_axiom : height_axioms_height_and_lattice_definitions_3) (h_log_norm_identity : height_sum_inequality_height_and_lattice_definitions) (h_sign_consistency : main_sign_consistency_theorem)
    (hTR : roots_of_unity_approximation_height_and_lattice_definitions_3) (h_intro_param : negative_persistence_implication) (h_extend_w : bounded_negativity_window) :
    combined_threshold_property A C := by
  intro hA hC
  have hCS := h_sign_consistency A m_le_g coproduct_pair_prop h_height_axiom h_log_norm_identity hA
  exact ⟨main_result_variant_one_height_and_lattice_definitions A C hCF h_20 hRS coproduct_pair_prop hCS (h_intro_param hTR) hC,
    main_result_variant_two_height_and_lattice_definitions A C hCF h_20 hRS coproduct_pair_prop hCS h_extend_w hC⟩

theorem derive_height_and_lattice_definitions_2 (h_height_axioms : height_axioms_implies_torsion_bound) (h_20 : torsion_order_bound_height_and_lattice_definitions)
    (mult_relation_imp : multiplicative_relation_implication) (gamma_reduced_eq : small_height_implies_root_of_unity) (h_log_height_bound_6 : height_product_formula_height_and_lattice_definitions) (h_height_axiom : height_axioms_height_and_lattice_definitions_3)
    (h_intro_var_15 : multiplicative_group_structure) (hKW : simultaneous_power_approximation) (sign_dichotomy : sign_dichotomy_implication) (h_intro_10 : optimization_root_of_unity_condition)
    (h_b_le_c_n : matrix_diagonalization_identity) (h_reg_cond : determinant_leading_coefficient_limit_2) (h_divisor_exists_2 : determinant_height_degree_bound) (hr_applied : root_separation_bound_height_and_lattice_definitions) :
    bounded_negativity_window :=
  h_height_axioms h_20 (mult_relation_imp gamma_reduced_eq h_log_height_bound_6 h_height_axiom) h_intro_var_15 hKW (sign_dichotomy h_intro_10 h_b_le_c_n h_reg_cond h_divisor_exists_2 hr_applied h_height_axiom) h_height_axiom

theorem derive_height_and_lattice_definitions_3 (hCF : skolem_mahler_lempel_solution) (h_20 : torsion_order_bound_height_and_lattice_definitions)
    (hRS : subsequence_decomposition) (coproduct_pair_prop : real_valued_linear_combination) (m_le_g : height_ratio_bound_height_and_lattice_definitions_2) (h_height_axiom : height_axioms_height_and_lattice_definitions_3)
    (h_log_norm_identity : height_sum_inequality_height_and_lattice_definitions) (h_sign_consistency : main_sign_consistency_theorem) (hTR : roots_of_unity_approximation_height_and_lattice_definitions_3) (h_intro_param : negative_persistence_implication)
    (h_extend_w : bounded_negativity_window) (intro_hypothesis_6 : computability_of_two_binary_functions) : computable_thresholds_existence_height_and_lattice_definitions_2 := by
  rintro ⟨A, h_chart_def, hA⟩ C h_divisibility_3 hC
  obtain ⟨h1, h2⟩ := main_result_variant_three (fun n e d t => A (n, e, d, t)) (fun n d => C (n, d))
    hCF h_20 hRS coproduct_pair_prop m_le_g h_height_axiom h_log_norm_identity h_sign_consistency hTR h_intro_param h_extend_w hA hC
  obtain ⟨c1, c2⟩ := intro_hypothesis_6 A C h_chart_def h_divisibility_3
  exact ⟨_, _, c1, c2, h1, h2⟩

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
