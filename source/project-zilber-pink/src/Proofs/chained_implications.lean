import Proofs.lie_algebra_approximation_2
import Proofs.valuation_approximation_asymptotics
import Proofs.valuation_subring_cover
set_option autoImplicit false
noncomputable section

section
namespace theta_series_lie_algebra.height_bounds_and_theta_series_approximation.form_preservation_diophantine
open Matrix Complex matrix_quadratic_form_bounds Filter Topology Metric
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (upper_triangle_function sym full_point approximation_structure_probabilistic_independence_bounds good_set_conditions bounded_coefficient_condition_bounded_growth_radical fiber_action_on_point extend_action)
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds (over_element_in_subring integral_closure_with_rationals kernel_sub val eval_ring_hom_transcendence_valuation_bounds_3 presentation_data_descent_data_frobenius_lifting good_element_structure_valuation_integral_closure_convergence truncation_cone_approximation lattice_reindexing_linear_maps integer_matrix_properties)
open matrix_quadratic_form_bounds.number_theoretic_transfer (lie_algebra_basis_structure closure_transfer_across_spans complex_exponential_at_rational covering_set_property p_adic_valuation_bound_spectral_decomposition_core shift_le_out size_bound_class int_to_complex_polynomial rename_polynomial_with_factor matrix_to_complex finite_covering_number analytic_section_into_set zero_t fraction_ring_embedding lift_zmod_equidistribution_approximation analytic_function_algebraic_dependence exponential_growth_rate integrated fin_succ_equiv_apply mem_of_int_mul)
variable {g r M m n : ℕ}
open NumberField
open matrix_quadratic_form_bounds.number_theoretic_transfer.height_bound_thue_siegel (rho_structure)
set_option maxHeartbeats 600000 in
theorem chained_implication_2 (dominates_via : composite_prop_bundle) (l : symplectic_orbit_axioms_bundle) (h0 : quotient_ker_one_minus_sigma_mod_range) : number_field_valuation_alternative → algebraic_specialization_statement → galois_equivariance_statement_height_bounds_and_theta_series_approximation → equal_rank_and_conjugation → matrix_quadratic_form_bounds.number_theoretic_transfer.rational_point_approximation_bound → flat_instance_indexed_norm_entropy_fiber → measurable_bounded_measurable_bounded_integrability → uniform_bound_27 := by
  intro hC h1 field_automorphism_transfer_instance eval_shift_hom left_kernel_of_one_minus_eps wt hM g M lw r R₀ hB₀ hg₀ hr₀ h_continuous_bound hypothesis_3
  have M0 := lw_implies_positive_valuation_height_approximation lw
  classical
  obtain ⟨m, I, finite_index_witness, hI⟩ := finite_indexing_existence g r M
  have h_card_triple_bounded := good_triples_height.R.card_triple_param_bounded_by_E hB₀ hg₀ hr₀ h_continuous_bound
  have h_card_bounded := good_triples_height.R.card_bounded_by_E hB₀ hg₀ h_continuous_bound
  have m_le_growth_bound : m ≤ approximation_growth_bounds.E 2 R₀ := (by refine approximation_growth_bounds.up (approximation_growth_bounds.approximate_function (k := 1) hB₀ ?_) (by norm_num); rw [finite_index_witness]; repeat' first | exact approximation_growth_bounds.Le.le_of_le_R (approximation_growth_bounds.up (by with_reducible assumption) (by norm_num)) | exact approximation_growth_bounds.Le.le_of_le_R (approximation_growth_bounds.le_R_implies_le_E _ (by with_reducible assumption)) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.max) | (apply approximation_growth_bounds.Le.self_2; decide))
  clear finite_index_witness
  obtain ⟨C, c, h_lower_bound_14, h_bound_32, hC⟩ := hC g r M m lw _ (hB₀.E 2) (approximation_growth_bounds.le_R_implies_le_E 2 hg₀) (approximation_growth_bounds.le_R_implies_le_E 2 hr₀) (approximation_growth_bounds.le_R_implies_le_E 2 h_continuous_bound) m_le_growth_bound
    (hypothesis_3.mono (approximation_growth_bounds.E_geq_R_monotone_lower_bound _ _))
  rw [approximation_growth_bounds.E_add_cancel] at h_lower_bound_14 h_bound_32 hC
  obtain ⟨N₀, h_uniform_bound, diag⟩ := uniform_bound_existence_valuation_equivalence_asymptotics dominates_via l g r
  obtain ⟨c', 𝒯, h_mu_property, -⟩ := lw.2.1 g (.inl rfl)
  have graded_alg_hom_iterated := hM g r M c' 𝒯 h_mu_property
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card (separating_model_data g M × Finset (coefficient_sum_type g r M) × coefficient_sum_type g r M) = n := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, Fintype.card (coefficient_sum_type g r M) = q := ⟨_, rfl⟩
  have h_degree_bound_37 : n ≤ approximation_growth_bounds.E 2 R₀ := (by refine approximation_growth_bounds.up (approximation_growth_bounds.approximate_function (k := 1) hB₀ ?_) (by norm_num); rw [← hn, Fintype.card_prod, Fintype.card_prod, Fintype.card_finset]; repeat' first | exact approximation_growth_bounds.Le.le_of_le_R (approximation_growth_bounds.up (by with_reducible assumption) (by norm_num)) | exact approximation_growth_bounds.Le.le_of_le_R (approximation_growth_bounds.le_R_implies_le_E _ (by with_reducible assumption)) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.max) | (apply approximation_growth_bounds.Le.self_2; decide))
  rw [hq] at h_card_triple_bounded
  obtain ⟨eisenstein_e2, growth_bound_2, h_ramification_bound⟩ := ((((approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.const 2).mul approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.identity_is_polynomial_growth).mul (approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.const (n * (m * (q + 6))))).add (approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.const 2)).ex
  have h_nonvanishing_bound : eisenstein_e2 ≤ approximation_growth_bounds.E 70 R₀ := (by refine approximation_growth_bounds.up (approximation_growth_bounds.approximate_function (k := 2) hB₀ ?_) (by norm_num); rw [growth_bound_2]; repeat' first | exact approximation_growth_bounds.Le.le_of_le_R (approximation_growth_bounds.up (by with_reducible assumption) (by norm_num)) | exact approximation_growth_bounds.Le.le_of_le_R (approximation_growth_bounds.le_R_implies_le_E _ (by with_reducible assumption)) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.max) | (apply approximation_growth_bounds.Le.self_2; decide))
  obtain ⟨e, h_growth_bound_4, he⟩ := approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.ex <| (approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.const (M + 1 + N₀)).add ((approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.const (n + 1)).mul
    (((((approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.const 2).mul approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.identity_is_polynomial_growth).mul (approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.const (n * (m * (q + 6))))).add (approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.const 2)).pow c))
  refine ⟨2 * e, (by refine approximation_growth_bounds.up (approximation_growth_bounds.approximate_function (k := 68) hB₀ ?_) (by norm_num); rw [h_growth_bound_4, h_uniform_bound]; repeat' first | exact approximation_growth_bounds.Le.le_of_le_R (approximation_growth_bounds.up (by with_reducible assumption) (by norm_num)) | exact approximation_growth_bounds.Le.le_of_le_R (approximation_growth_bounds.le_R_implies_le_E _ (by with_reducible assumption)) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.max) | (apply approximation_growth_bounds.Le.self_2; decide)),
    fun A A2 => ?_⟩
  clear h_growth_bound_4 h_uniform_bound growth_bound_2 h_card_triple_bounded h_card_bounded m_le_growth_bound h_lower_bound_14 h_bound_32 h_degree_bound_37
  obtain ⟨a, h_ceil_bound_7, a2, a1, top⟩ := ceiling_power_bound_valuation_equivalence_asymptotics A2
  replace top := top e _ (he a a2)
  obtain ⟨P, hP⟩ : ∃ P, 2 * a * (n * (m * (q + 6))) + 2 = P := ⟨_, rfl⟩
  simp only [hP] at top
  push_cast at top
  have w_is_grade_zero : (0 : ℝ) ≤ (P : ℝ) ^ c := pow_nonneg (Nat.cast_nonneg _) _
  have w_of_EE_identity : (0 : ℝ) ≤ n * (P : ℝ) ^ c := mul_nonneg (Nat.cast_nonneg _) w_is_grade_zero
  have w_of_WEx_identity : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have W_cubed_zero : (0 : ℝ) ≤ N₀ := Nat.cast_nonneg _
  obtain ⟨B, h_box_exists, hC⟩ := hC P (by omega)
  refine ⟨B, h_ceil_bound_7 ▸ approximation_growth_bounds.up (good_triples_height.R.shift (hB₀.E 70) (approximation_growth_bounds.E_mono_left (by norm_num) _) h_nonvanishing_bound
    ((hP.symm.trans_le (h_ramification_bound a a2)).trans Nat.lt_two_pow_self.le) h_box_exists), fun 𝔲 T T' k _ y y' hu hy hy' => ?_⟩
  clear h_box_exists h_nonvanishing_bound h_ramification_bound
  have h_val_bound_10 := ht_nonneg_height_degree_bounds_3 y
  have t0 : 0 ≤ ht y / A := by positivity
  have emp : T' ∈ jet_universe_contains_special_set (star_preserves_lie_bracket g r M) (theta_series_lie_algebra.shifted_set (pair_well_formed g 𝔲) T) → p_adic_condition k (fun O => inner_derivation_mod (scaling_factor_existence (theta_series_lie_algebra.co M T)) (scaling_factor_existence (theta_series_lie_algebra.co M T')) O ∧
      (divisibility_and_valuation_minimization M T' O ∧ ¬ toroidal_decomposition_data M ⊥ T' O) ∧ (T' ∉ jet_universe_contains_special_set (star_preserves_lie_bracket g r M) (theta_series_lie_algebra.shifted_set (pair_well_formed g 𝔲) T) ∨ toroidal_decomposition_data M 𝔲 T' O)) (ht y / A + A ^ (2 * e)) :=
    fun h => predicate_empty_satisfaction (by positivity) fun O ⟨_, p, q⟩ => q.elim (· h) fun ⟨χ, x, _, t⟩ =>
      p.2 ⟨χ, x, fun S hS => by rw [(Submodule.mem_bot ℚ).1 hS]; simp [mod_p_map], t⟩
  by_cases eq : scaling_factor_existence (theta_series_lie_algebra.co M T') = scaling_factor_existence (theta_series_lie_algebra.co M T)
  · obtain ⟨x, hx⟩ := (graded_alg_hom_iterated.off T hy.1).2 none
    obtain ⟨γ, g1, g2⟩ := graded_alg_hom_iterated.sep T hy.1 T' hy'.1 (same_norm_implies_conj (fun z => hx (congrFun z _)) eq)
    exact ⟨.inr (g2 ▸ diag 𝔲 γ _ (bounded_element_satisfies_condition l g1) (by linarith) T hy.1), .inl (emp ⟨γ, g1, T, y_in _ hy.1, g2⟩)⟩
  by_cases out : ∃ t, main_conjunction_structure (M := M) 𝔲 (P ^ c) B T T' (.inl t)
  · obtain ⟨t, o⟩ := out
    obtain ⟨nb, 𝔫, n1, -, shift_two, degree_triple, γ, g1, T₁, g2, eta2_over_eta3_cubed⟩ := bound_monotone_in_Y_valuation_equivalence_asymptotics o (by linarith : (P : ℝ) ^ c ≤ A ^ (2 * e))
    refine ⟨.inr nb, or_iff_not_imp_left.2 fun h => ⟨𝔫, n1, degree_triple, fun s => h (emp ?_), shift_two⟩⟩
    have := gamma_action_preserves_relation dominates_via l (bounded_element_satisfies_condition l g1) 𝔲 hy'.1 (s g2)
    rw [← eta2_over_eta3_cubed] at this
    exact ⟨γ⁻¹, inv_mem g1, _, ⟨group_action_preserves_subset dominates_via l (bounded_element_satisfies_condition l g1) hy'.1, by simpa using neg_mem this.2⟩,
      (action_inv_right dominates_via l (bounded_element_satisfies_condition l g1) hy'.1).symm⟩
  obtain ⟨H, hb, hH⟩ := exists_height_bound_for_finite_family y
  have alg : ∀ x : k, IsAlgebraic ℚ (x : ℂ) := fun x => (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).algebraMap (A := ℂ)
  have integer_matrix_one : height_bounds_and_theta_series_approximation.epsilon_M M ^ (8 * M ^ 2) = 1 := matrix_quadratic_form_bounds.number_theoretic_transfer.R.exp_power_identity M0
  have h_cubic_analytic_bound : 8 * M ^ 2 ≠ 0 := by positivity
  have cls : ∀ i, p_adic_condition k (bad_reduction_condition y y' i) ((m * (q + 6) : ℕ) * (ht y + 1) / P + P ^ c) := by
    rintro ⟨c₀, U, c₁⟩
    by_cases ex : ∃ O, bad_reduction_condition y y' (c₀, U, c₁) O
    swap
    · exact predicate_empty_satisfaction (by positivity) (not_exists.1 ex)
    obtain ⟨O₁, v₁, tr, ne, -, un₁, -, σ₁, i₁, s₁⟩ := ex
    obtain ⟨u, hu₁⟩ : ∃ u : coefficient_sum_type g r M → k, ∀ x, y (x, none, c₀) = u x := ⟨_, fun _ => rfl⟩
    obtain ⟨u', hu₂⟩ : ∃ u' : coefficient_sum_type g r M → k, ∀ x, y' (x, none, c₀) = u' x := ⟨_, fun _ => rfl⟩
    have exists_derivative_operator : ∀ x, (u x : ℂ) = F.proportional_entries_from (theta_series_lie_algebra.co M) (none, c₀) T x := fun x => hu₁ x ▸ hy.2.2 _
    have derivative_witness : ∀ x, (u' x : ℂ) = F.proportional_entries_from (theta_series_lie_algebra.co M) (none, c₀) T' x := fun x => hu₂ x ▸ hy'.2.2 _
    have bu : ∀ x, height_bound_condition_valuation_equivalence_asymptotics H (u x) 1 := fun x => hu₁ x ▸ hb _
    replace s₁ : ∀ x, σ₁ (u x) = u' x := fun x => hu₁ x ▸ hu₂ x ▸ s₁ _
    have h_wronskian_nonneg_2 : ∀ x, height_bound_condition_valuation_equivalence_asymptotics H (u' x) 1 := fun x => ⟨(bu x).1, (height_bound_under_sigma h0 σ₁ (s₁ x)).trans_le (bu x).2⟩
    simp only [hu₁, hu₂] at ne un₁
    have h_in_span_2 : ∀ x ∈ U, u' x ≠ 0 := fun x h z => by simpa [z] using un₁ x h
    have u0 : ∀ x ∈ U, u x ≠ 0 := fun x h z => h_in_span_2 x h (by simpa [z] using (s₁ x).symm)
    obtain ⟨x₀, hx₀⟩ := tr.2 none
    have d : theta_series_lie_algebra.co M T (none, c₀) ≠ 0 := fun z => u0 _ hx₀ (Subtype.ext ((exists_derivative_operator _).trans (by rw [F.proportional_entries_from, z, div_zero]; rfl)))
    have d' : theta_series_lie_algebra.co M T' (none, c₀) ≠ 0 := fun z =>
      h_in_span_2 _ hx₀ (Subtype.ext ((derivative_witness _).trans (by rw [F.proportional_entries_from, z, div_zero]; rfl)))
    have z0 : u c₁ - u' c₁ ≠ 0 := sub_ne_zero.2 ne
    obtain ⟨ξ, yz, h_cubic_result, diophantine_soln, h_cubic_bound_7, h_eventual_log_bound, h_obtained_3, diophantine_bound, -, cubic_diophantine_bound_for_helper_fn⟩ := hI k (u c₁ - u' c₁) ⟨_, hy.2.1⟩ (∏ x ∈ U, u x)⁻¹
      (∏ x ∈ U, u' x)⁻¹ u u' (fun x => (u x - u' x) / (u c₁ - u' c₁)) fun _ => 0
    have hat : shift_le_x I c₀ T T' fun i => ξ i :=
      ⟨hy.1, hy'.1, d, d', by simp only [h_cubic_result], fun x => ⟨by simp only [h_eventual_log_bound, exists_derivative_operator], by simp only [h_obtained_3, derivative_witness]⟩⟩
    have his : Is I C P ξ (.inl (U, c₁)) := by
      refine ⟨tr, ?_, ?_, by rw [yz, h_eventual_log_bound, h_obtained_3], fun x => by rw [yz, h_eventual_log_bound, h_obtained_3, diophantine_bound, mul_div_cancel₀ _ z0]⟩
      · simp only [diophantine_soln, h_eventual_log_bound]; exact inv_mul_cancel₀ (Finset.prod_ne_zero_iff.2 u0)
      · simp only [h_cubic_bound_7, h_obtained_3]; exact inv_mul_cancel₀ (Finset.prod_ne_zero_iff.2 h_in_span_2)
    have h_is_i_c_p : Is I C P (fun i => (ξ i : ℂ)) (.inl (U, c₁)) :=
      ⟨tr, by simpa using congrArg (algebraMap k ℂ) his.2.1, by simpa using congrArg (algebraMap k ℂ) his.2.2.1,
        congrArg (algebraMap k ℂ) his.2.2.2.1, fun x => congrArg (algebraMap k ℂ) (his.2.2.2.2 x)⟩
    have colon_bound : O₁.valuation ((8 * M ^ 2 : ℕ) : ℂ) = 1 := by
      obtain ⟨j, hj⟩ : 8 ∣ M := Dvd.dvd.trans (by norm_num) lw.1
      have le : ∀ x : ℕ, O₁.valuation (x : ℂ) ≤ 1 := fun x => (O₁.valuation_le_one_iff _).2 (natCast_mem O₁ x)
      refine le_antisymm (le _) ?_
      have : O₁.valuation ((M : ℂ) ^ 3) = O₁.valuation ((8 * M ^ 2 : ℕ) : ℂ) * O₁.valuation (j : ℂ) := by
        rw [← map_mul, pow_succ' _ 2]; congr 1; nth_rewrite 1 [hj]; push_cast; ring
      rw [map_pow, v₁, one_pow] at this
      exact this.trans_le (mul_le_of_le_one_right' (le j))
    obtain ⟨μ, mk, -⟩ := field_automorphism_transfer_instance g r M lw σ₁ c₀ T hy.1 T' hy'.1 d (matrix_quadratic_form_bounds.number_theoretic_transfer.height_bound_thue_siegel.automorphism_fixes_root_of_unity_height_bound_thue_siegel i₁ colon_bound integer_matrix_one) fun x => by rw [← exists_derivative_operator, ← derivative_witness, s₁]
    have exponent_bound : U.card ≤ q + 6 := (hq ▸ Finset.card_le_univ U).trans (Nat.le_add_right _ _)
    refine wt_monotone ((hC I c₀ _ T T' 𝔲 k ξ hat his (by rwa [yz]) hu (eval_shift_hom g r σ₁ T T' μ 𝔲 mk hu).1).resolve_left
      fun o => out ⟨_, o⟩) ?_ (add_le_add_left (div_le_div_of_nonneg_right (hH m (q + 6) ξ (cubic_diophantine_bound_for_helper_fn (height_bound_condition_valuation_equivalence_asymptotics H · (q + 6))
        (((bu _).sub_2 (h_wronskian_nonneg_2 _)).mono (by omega)) ((bu c₁).weight_split_cross_positive (matrix_quadratic_form_bounds.number_theoretic_transfer.height_bound_thue_siegel.root_of_unity_log_height_zero h_cubic_analytic_bound (Subtype.ext integer_matrix_one)) _)
        (((bu c₁).height_prod_le U bu).action_preserves_membership.mono exponent_bound) (((bu c₁).height_prod_le U h_wronskian_nonneg_2).action_preserves_membership.mono exponent_bound) (fun x => (bu x).mono (by omega))
        (fun x => (h_wronskian_nonneg_2 x).mono (by omega)) (fun x => (((bu x).sub_2 (h_wronskian_nonneg_2 x)).bounded_div_instance ((bu _).sub_2 (h_wronskian_nonneg_2 _))).mono (by omega))
        fun _ => (bu c₁).weight_split_cross_positive Height.logHeight₁_zero _)) (Nat.cast_nonneg _)) _)
    rintro O ⟨unit_divisor, -, -, m', representation_data_extension, max_bound_bounded_arithmetic_instances_3_2, σ, iterated_f_final_property, s⟩
    simp only [hu₁, hu₂] at m' representation_data_extension max_bound_bounded_arithmetic_instances_3_2
    replace s : ∀ x, σ (u x) = u' x := fun x => hu₁ x ▸ hu₂ x ▸ s _
    have mem : ∀ x, (u x : ℂ) ∈ O := fun x => algebraic_element_in_valuation_ring_valuation_equivalence_asymptotics iterated_f_final_property (alg _) (s x ▸ m' x)
    have lt : ∀ x, O.valuation ((u x : ℂ) - u' x) < 1 := fun x => by
      rw [Valuation.map_sub_swap, ← s]; exact iterated_f_final_property _ (alg _) (mem x)
    have un : ∀ x ∈ U, O.valuation (u x : ℂ) = 1 := fun x h => by
      rw [← sub_add_cancel (u x : ℂ) (u' x), Valuation.map_add_eq_of_lt_right _ (by rw [representation_data_extension x h]; exact lt x), representation_data_extension x h]
    have rotated_exponential : ∀ i, (ξ i : ℂ) ∈ O := by
      refine cubic_diophantine_bound_for_helper_fn (fun x => (x : ℂ) ∈ O) (sub_mem (mem _) (m' _))
        ((O.valuation_le_one_iff _).1 (matrix_quadratic_form_bounds.number_theoretic_transfer.height_bound_thue_siegel.ring_hom_preserves_polynomial_root O h_cubic_analytic_bound integer_matrix_one).le) ?_ ?_ mem m' (fun x => ?_) fun _ => zero_mem O
      · rw [← O.valuation_le_one_iff]; simp [Finset.prod_eq_one un]
      · rw [← O.valuation_le_one_iff]; simp [Finset.prod_eq_one representation_data_extension]
      · rw [← O.valuation_le_one_iff]; simpa using div_le_one_of_le₀ (max_bound_bounded_arithmetic_instances_3_2 x) zero_le
    refine ⟨rotated_exponential, by rw [yz]; exact lt c₁, fun O' e p j pp eigenvector_equation _ vp => ?_⟩
    obtain ⟨σ', h_sigma_mem, hσ'⟩ := left_kernel_of_one_minus_eps k O O' σ e.symm iterated_f_final_property
    refine h1 g r M m lw I c₀ _ T T' _ C P 𝔲 (p ^ j) O' σ' hat h_is_i_c_p (fun i => alg _) hu
      (pp.odd_of_ne_two (by omega)).pow (by rw [map_mul, valuation_one_preserved_under_comap_eq e unit_divisor, Nat.cast_pow, map_pow, vp, one_pow, one_mul])
      (fun i => ?_) h_sigma_mem fun x => ?_
    · have : ξ i ∈ O.comap (algebraMap k ℂ) := rotated_exponential i
      rwa [← e] at this
    · simp only [h_eventual_log_bound, h_obtained_3]
      exact (hσ' _ (u x).2 (s x ▸ (u' x).2)).trans (s x)
  have main : p_adic_condition k (fun O => inner_derivation_mod (scaling_factor_existence (theta_series_lie_algebra.co M T)) (scaling_factor_existence (theta_series_lie_algebra.co M T')) O ∧ divisibility_and_valuation_minimization M T' O ∧ ¬ toroidal_decomposition_data M ⊥ T' O)
      (ht y / A + A ^ (2 * e)) := by
    refine wt_monotone ((wt k).1 _ Finset.univ (fun o : Option _ => o.elim (fun O => O.valuation (M : ℂ) < 1) (bad_reduction_condition y y'))
      (fun o => o.elim (Real.log M) fun _ => (m * (q + 6) : ℕ) * (ht y + 1) / P + P ^ c) _ ?_ fun O _ h => ?_)
      (fun _ h => h) ?_
    · rintro (_ | i) -
      exacts [(wt k).2.1 M M0, cls i]
    · rcases ((O.valuation_le_one_iff _).2 (natCast_mem O M)).eq_or_lt with v | v
      · obtain ⟨i, hi⟩ := existence_of_approximation_index M0 hy hy' ((graded_alg_hom_iterated.off T' hy'.1).2 none) eq v h.1 h.2.1 h.2.2
        exact ⟨some i, Finset.mem_univ _, hi⟩
      · exact ⟨none, Finset.mem_univ _, v⟩
    · simp only [Fintype.sum_option, Option.elim, Finset.sum_const, Finset.card_univ, hn, nsmul_eq_mul]
      have := rational_inequality_bound_valuation_equivalence_asymptotics (n := n) (w := m * (q + 6)) (P := P) h_val_bound_10 A2 a1 (by omega)
      have := Real.log_le_self w_of_WEx_identity
      linarith
  exact ⟨.inl main, .inl (wt_monotone main (fun _ h => ⟨h.1, h.2.1⟩) le_rfl)⟩
end theta_series_lie_algebra.height_bounds_and_theta_series_approximation.form_preservation_diophantine
end
section
namespace theta_series_lie_algebra.height_bounds_and_theta_series_approximation.form_preservation_diophantine
open Matrix Complex matrix_quadratic_form_bounds Filter Topology Metric
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (upper_triangle_function sym full_point approximation_structure_probabilistic_independence_bounds good_set_conditions bounded_coefficient_condition_bounded_growth_radical fiber_action_on_point extend_action)
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds (over_element_in_subring integral_closure_with_rationals kernel_sub val eval_ring_hom_transcendence_valuation_bounds_3 presentation_data_descent_data_frobenius_lifting good_element_structure_valuation_integral_closure_convergence truncation_cone_approximation lattice_reindexing_linear_maps integer_matrix_properties)
open matrix_quadratic_form_bounds.number_theoretic_transfer (lie_algebra_basis_structure closure_transfer_across_spans complex_exponential_at_rational covering_set_property p_adic_valuation_bound_spectral_decomposition_core shift_le_out size_bound_class int_to_complex_polynomial rename_polynomial_with_factor matrix_to_complex finite_covering_number analytic_section_into_set zero_t fraction_ring_embedding lift_zmod_equidistribution_approximation analytic_function_algebraic_dependence exponential_growth_rate integrated fin_succ_equiv_apply mem_of_int_mul)
variable {g r M m n : ℕ}
open NumberField
open matrix_quadratic_form_bounds.number_theoretic_transfer.height_bound_thue_siegel (rho_structure)
set_option maxHeartbeats 600000 in
theorem chained_implication (dominates_via : composite_prop_bundle) (l : symplectic_orbit_axioms_bundle) (hM : measurable_bounded_measurable_bounded_integrability) : number_field_valuation_alternative → prime_valuation_divisibility_statement → flat_instance_indexed_norm_entropy_fiber → germ_valuation_axioms → height_or_bound_dichotomy := by
  intro hC h2 wt bound_iterated g M lw r R₀ hB₀ hg₀ hr₀ h_continuous_bound hypothesis_3
  classical
  have M0 := lw_implies_positive_valuation_height_approximation lw
  obtain ⟨m, I, finite_index_witness, hI⟩ := finite_indexing_existence g r M
  have h_card_triple_bounded := good_triples_height.R.card_triple_param_bounded_by_E hB₀ hg₀ hr₀ h_continuous_bound
  have h_card_bounded := good_triples_height.R.card_bounded_by_E hB₀ hg₀ h_continuous_bound
  have m_le_growth_bound : m ≤ approximation_growth_bounds.E 2 R₀ := (by refine approximation_growth_bounds.up (approximation_growth_bounds.approximate_function (k := 1) hB₀ ?_) (by norm_num); rw [finite_index_witness]; repeat' first | exact approximation_growth_bounds.Le.le_of_le_R (approximation_growth_bounds.up (by with_reducible assumption) (by norm_num)) | exact approximation_growth_bounds.Le.le_of_le_R (approximation_growth_bounds.le_R_implies_le_E _ (by with_reducible assumption)) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.max) | (apply approximation_growth_bounds.Le.self_2; decide))
  clear finite_index_witness
  obtain ⟨C, c, h_lower_bound_14, h_bound_32, hC⟩ := hC g r M m lw _ (hB₀.E 2) (approximation_growth_bounds.le_R_implies_le_E 2 hg₀) (approximation_growth_bounds.le_R_implies_le_E 2 hr₀) (approximation_growth_bounds.le_R_implies_le_E 2 h_continuous_bound) m_le_growth_bound
    (hypothesis_3.mono (approximation_growth_bounds.E_geq_R_monotone_lower_bound _ _))
  rw [approximation_growth_bounds.E_add_cancel] at h_lower_bound_14 h_bound_32 hC
  obtain ⟨approx_norm, n0, n1⟩ := bounded_natural_valued_function_exists r
  obtain ⟨c', 𝒯, h_mu_property, hT⟩ := lw.2.1 g (.inl rfl)
  have graded_alg_hom_iterated := hM g r M c' 𝒯 h_mu_property
  obtain ⟨q₀, hq₀⟩ : ∃ q, Fintype.card (separating_model_data g M) = q := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, Fintype.card (coefficient_sum_type g r M) = q := ⟨_, rfl⟩
  have iterate_bound_by_next_a := (approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.const 2).mul approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.identity_is_polynomial_growth
  have transform_neg_I_smul_composition := (approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.const (C + 1)).mul iterate_bound_by_next_a
  have pE := iterate_bound_by_next_a.add ((transform_neg_I_smul_composition.mul iterate_bound_by_next_a).mul (approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.const r))
  have sum_of_coefficients := (approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.const q₀).mul ((approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.const q₀).mul (pE.pow q))
  have w_is := (((approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.const 2).mul pE).add (approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.const 1)).mul ((approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.const 1).add (transform_neg_I_smul_composition.mul (approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.const r)))
  have restrict_first_coords := ((iterate_bound_by_next_a.mul (sum_of_coefficients.mul ((approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.const m).mul w_is))).add pE).add (approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.const 2)
  rw [hq] at h_card_triple_bounded
  rw [hq₀] at h_card_bounded
  obtain ⟨e, h_growth_bound_4, he⟩ := approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.ex <| (approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.const (M + 1)).add ((sum_of_coefficients.add (approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.const 1)).mul (restrict_first_coords.pow c))
  refine ⟨2 * e, (by refine approximation_growth_bounds.up (approximation_growth_bounds.approximate_function (k := 68) hB₀ ?_) (by norm_num); rw [h_growth_bound_4]; repeat' first | exact approximation_growth_bounds.Le.le_of_le_R (approximation_growth_bounds.up (by with_reducible assumption) (by norm_num)) | exact approximation_growth_bounds.Le.le_of_le_R (approximation_growth_bounds.le_R_implies_le_E _ (by with_reducible assumption)) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.max) | (apply approximation_growth_bounds.Le.self_2; decide)),
    fun A A2 T k _ y hy => or_iff_not_imp_right.2 fun nd => ?_⟩
  clear h_growth_bound_4 iterate_bound_by_next_a transform_neg_I_smul_composition pE sum_of_coefficients w_is restrict_first_coords h_card_triple_bounded h_card_bounded m_le_growth_bound h_lower_bound_14 h_bound_32
  obtain ⟨a, a2, a1, top⟩ := integer_rounding_bound_valuation_equivalence_asymptotics A2
  replace top := top e _ (he a a2)
  obtain ⟨⟨U₀, u1, double_submodule_via_product⟩, triple_product_of_t_minus_one_is_zero⟩ := graded_alg_hom_iterated.off T hy.1
  have block_to_move_alt := fun O p => diophantine_approximation_existence_valuation_equivalence_asymptotics (A := 2 * a) (O := O) (p := p) M0 hy ((hT _).1 u1) (Finset.prod_ne_zero_iff.1 double_submodule_via_product) n0
    (fun o => (n1 o).2) C (by omega)
  beta_reduce at top
  generalize 2 * a + (C + 1) * (2 * a) * (2 * a) * r = E at top block_to_move_alt
  generalize (C + 1) * (2 * a) = N₀ at top block_to_move_alt
  obtain ⟨n, hn⟩ : ∃ n, q₀ * (q₀ * E ^ q) = n := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, (2 * E + 1) * (1 + N₀ * r) = W := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, 2 * a * (n * (m * W)) + E + 2 = P := ⟨_, rfl⟩
  rw [hn, hW, hP] at top
  push_cast at top
  have w_is_grade_zero : (0 : ℝ) ≤ (P : ℝ) ^ c := by positivity
  have w_of_EE_identity : (0 : ℝ) ≤ n * (P : ℝ) ^ c := by positivity
  have w_of_WEx_identity : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  obtain ⟨B, -, hC⟩ := hC P (by omega)
  have h_val_bound_10 := ht_nonneg_height_degree_bounds_3 y
  obtain ⟨H, hb, hH⟩ := exists_height_bound_for_finite_family y
  have integer_matrix_one : height_bounds_and_theta_series_approximation.epsilon_M M ^ (8 * M ^ 2) = 1 := matrix_quadratic_form_bounds.number_theoretic_transfer.R.exp_power_identity M0
  have h_cubic_analytic_bound : 8 * M ^ 2 ≠ 0 := by positivity
  have cls : ∀ (c₀ c₁ : separating_model_data g M) (o : coefficient_sum_type g r M → ℕ), (∀ x, o x ≤ E) →
      p_adic_condition k (galois_root_adjoin (fun x => y (x, none, c₀)) approx_norm C N₀ c₁ o) ((m * W : ℕ) * (ht y + 1) / P + P ^ c) := by
    intro c₀ c₁ o h_gamma_bound_9
    by_cases ex : ∃ O, galois_root_adjoin (fun x => y (x, none, c₀)) approx_norm C N₀ c₁ o O
    swap
    · exact predicate_empty_satisfaction (by positivity) (not_exists.1 ex)
    obtain ⟨-, -, z0, approx_zero_diophantine_approximation_main_3, ⟨b, hb₀⟩, cl, -⟩ := ex
    obtain ⟨z, hz⟩ : ∃ z, y ((none, c₁), none, c₀) = z := ⟨_, rfl⟩
    simp only [hz] at z0
    have complex_exponential_at_rational : (z : ℂ) ≠ 0 := fun e => z0 (Subtype.ext e)
    have d : theta_series_lie_algebra.co M T (none, c₀) ≠ 0 := fun e => complex_exponential_at_rational (by rw [← hz, hy.2.2, scaling_factor_existence, e, div_zero])
    have hS : (log z * N₀ / (Real.pi * Complex.I)) • (1 : triplet_structure r) ∈ extend_scalars_submodule_theta_series_lie_algebra ℂ (symmetric_submodule r) := Submodule.smul_mem _ _
      (Submodule.subset_span ⟨1, Submodule.subset_span isSymm_one, Matrix.map_one _ Rat.cast_zero Rat.cast_one⟩)
    have sh := co_add_symmetric_offset l bound_iterated M sub_object_satisfies_condition hy.1 hS
    have w₁ := (((l.orbit_stabilizer_axioms_2 g r).2.2 T hy.1).2.2.2.2.2 _ sub_object_satisfies_condition).2.2.2.ge ⟨_, hS, rfl⟩
    generalize T + corner_pair g _ = T₁ at sh w₁
    replace sh : ∀ x, theta_series_lie_algebra.co M T₁ x = theta_series_lie_algebra.co M T x * z ^ (N₀ * approx_norm x.1) := fun x => by
      have e : evaluate_symmetric_form 1 x.1 = approx_norm x.1 := by
        have := congrArg (Rat.cast : ℚ → ℂ) (n1 x.1).1
        rw [evaluate_symmetric_form, one_mulVec]
        simpa [dotProduct] using this.symm
      have p0 : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
      rw [sh, evaluate_symmetric_form_smul, e, matrix_quadratic_form_bounds.ex]
      nth_rewrite 2 [← exp_log complex_exponential_at_rational]
      rw [← exp_nat_mul]
      congr 2; push_cast; field_simp
    have d₁ : theta_series_lie_algebra.co M T₁ (none, c₀) = theta_series_lie_algebra.co M T (none, c₀) := by rw [sh, n0]; simp
    have p₁ : family_of_points M T₁ k fun i => y i * z ^ (N₀ * approx_norm i.1.1) / z ^ (N₀ * approx_norm i.2.1) := ⟨w₁.1, hy.2.1, fun i => by
      rw [scaling_factor_existence, sh, sh, ← div_mul_div_comm, ← mul_div_assoc]
      simp [hy.2.2, scaling_factor_existence]⟩
    obtain ⟨u, hu⟩ : ∃ u : coefficient_sum_type g r M → k, ∀ x, y (x, none, c₀) * z ^ (N₀ * approx_norm x.1) = u x := ⟨_, fun _ => rfl⟩
    have frobenius_good_unit_preserved : u (none, c₁) = z := by rw [← hu, hz, n0]; simp
    have u0 : ∀ x, u x = 0 ↔ y (x, none, c₀) = 0 := fun x => by rw [← hu, mul_eq_zero, or_iff_left (pow_ne_zero _ z0)]
    have nonunit_shift_preserves_nonunit : ∀ x, theta_series_lie_algebra.co M T x ≠ 0 → u x ≠ 0 := fun x h e => div_ne_zero h d
      ((hy.2.2 (x, none, c₀)).symm.trans (by rw [(u0 x).1 e]; rfl))
    have exists_derivative_operator : ∀ x, (u x : ℂ) = F.proportional_entries_from (theta_series_lie_algebra.co M) (none, c₀) T₁ x := fun x => by
      rw [F.proportional_entries_from, d₁, sh, mul_div_right_comm, ← hu]
      simp [hy.2.2, scaling_factor_existence]
    have bu : ∀ x, height_bound_condition_valuation_equivalence_asymptotics H (u x) (1 + N₀ * r) := fun x => hu x ▸ ((hb _).mul ((hz ▸ hb _ : height_bound_condition_valuation_equivalence_asymptotics H z 1).pow _)).mono
      (by rw [mul_one]; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (n1 _).2.1) 1)
    have coefficient_sum_norm : ∀ x, height_bound_condition_valuation_equivalence_asymptotics H (u x) W := fun x => (bu x).mono (hW ▸ Nat.le_mul_of_pos_left _ (by omega))
    have h_eigenvalue_data : ∀ x, height_bound_condition_valuation_equivalence_asymptotics H (u x ^ o (none, c₁) / z ^ o x) W := fun x =>
      (((bu x).pow _).bounded_div_instance ((frobenius_good_unit_preserved ▸ bu _ : height_bound_condition_valuation_equivalence_asymptotics H z _).pow _)).mono (by
        rw [← add_mul, ← hW]; exact Nat.mul_le_mul_right _ (by have := h_gamma_bound_9 x; have := h_gamma_bound_9 (none, c₁); omega))
    obtain ⟨ξ, yz, h_cubic_result, -, -, h_eventual_log_bound, h_obtained_3, diophantine_bound, h_cubic_bound_3, cubic_diophantine_bound_for_helper_fn⟩ := hI k z ⟨_, hy.2.1⟩ 0 0 u u
      (fun x => u x ^ o (none, c₁) / z ^ o x) fun x => (u x ^ o (none, c₁) / z ^ o x)⁻¹
    have hat : shift_le_x I c₀ T₁ T₁ fun i => ξ i := ⟨w₁.1, w₁.1, d₁ ▸ d, d₁ ▸ d, by simp only [h_cubic_result],
      fun x => ⟨by simp only [h_eventual_log_bound, exists_derivative_operator], by simp only [h_obtained_3, exists_derivative_operator]⟩⟩
    have his : Is I C P ξ (.inr (Finset.univ.filter fun x => u x = 0, o, c₁)) := by
      refine ⟨by simpa [frobenius_good_unit_preserved] using z0, approx_zero_diophantine_approximation_main_3, fun x => (h_gamma_bound_9 x).trans (by omega), by rw [yz, h_eventual_log_bound, frobenius_good_unit_preserved], fun x => by rw [h_eventual_log_bound, h_obtained_3],
        fun x h => by simpa [h_eventual_log_bound] using h, fun x h => ⟨by rw [h_eventual_log_bound, yz, diophantine_bound, mul_div_cancel₀ _ (pow_ne_zero _ z0)], ?_⟩,
        ⟨Finset.univ.filter fun x => ¬ u x = 0, ⟨⟨U₀, (hT _).1 u1, fun x h => Finset.mem_filter.2
          ⟨Finset.mem_univ _, nonunit_shift_preserves_nonunit _ (Finset.prod_ne_zero_iff.1 double_submodule_via_product x h)⟩⟩, fun o => (triple_product_of_t_minus_one_is_zero o).imp fun x h =>
          Finset.mem_filter.2 ⟨Finset.mem_univ _, nonunit_shift_preserves_nonunit _ h⟩⟩, (Finset.disjoint_filter_filter_not _ _ _).symm⟩,
        ⟨b, fun x h => (hb₀ x h).imp_left fun e => Finset.mem_filter.2 ⟨Finset.mem_univ _, (u0 _).2 e⟩⟩, N₀,
        fun x h => (n1 x.1).1 ▸ cl x fun e => h (Finset.mem_filter.2 ⟨Finset.mem_univ _, (u0 _).2 e⟩)⟩
      rw [diophantine_bound, h_cubic_bound_3]
      exact mul_inv_cancel₀ (div_ne_zero (pow_ne_zero _ (by simpa using h)) (pow_ne_zero _ z0))
    have index_three := (coefficient_sum_norm (none, c₁)).weight_split_cross_positive (y := 0) Height.logHeight₁_zero W
    refine wt_monotone ((hC I c₀ _ T₁ T₁ (symmetric_submodule r) k ξ hat his (by rwa [yz]) sub_object_satisfies_condition rfl).resolve_left
      fun o => nd (monotone_bound_transfer_valuation_equivalence_asymptotics dominates_via l hy.1 w₁ o (by linarith))) ?_ (add_le_add_left (div_le_div_of_nonneg_right
        (hH m W ξ (cubic_diophantine_bound_for_helper_fn (height_bound_condition_valuation_equivalence_asymptotics H · W) (frobenius_good_unit_preserved ▸ coefficient_sum_norm _) (index_three.weight_split_cross_positive (matrix_quadratic_form_bounds.number_theoretic_transfer.height_bound_thue_siegel.root_of_unity_log_height_zero h_cubic_analytic_bound (Subtype.ext integer_matrix_one)) _) index_three index_three coefficient_sum_norm coefficient_sum_norm h_eigenvalue_data
          fun x => (h_eigenvalue_data x).action_preserves_membership)) (Nat.cast_nonneg _)) _)
    rintro O ⟨unit_divisor, -, -, -, -, π, pi_ne_zero_3, h_valuation_lt_one, max_bound_bounded_arithmetic_instances_3_2, ord⟩
    simp only [hz, hu, ne_eq, ← u0] at ord
    have g_at_base : O.valuation (π : ℂ) ≠ 0 := (map_ne_zero _).2 fun e => pi_ne_zero_3 (Subtype.ext e)
    have label_set : O.valuation (z : ℂ) = O.valuation (π : ℂ) ^ o (none, c₁) := frobenius_good_unit_preserved ▸ ord _ (frobenius_good_unit_preserved ▸ z0)
    have mem : ∀ x, (u x : ℂ) ∈ O := fun x => by
      by_cases e : u x = 0
      · rw [e]; exact zero_mem O
      · rw [← O.valuation_le_one_iff, ord x e]; exact pow_le_one' h_valuation_lt_one.le _
    have un : ∀ x, u x ^ o (none, c₁) / z ^ o x = 0 ∨ O.valuation ((u x ^ o (none, c₁) / z ^ o x : k) : ℂ) = 1 := fun x => by
      by_cases e : u x = 0
      · left; rw [e, zero_pow approx_zero_diophantine_approximation_main_3.ne', zero_div]
      · right
        simp only [IntermediateField.coe_div, SubmonoidClass.coe_pow, map_div₀, map_pow]
        rw [ord x e, label_set, ← pow_mul, ← pow_mul, mul_comm]
        exact div_self (pow_ne_zero _ g_at_base)
    refine ⟨cubic_diophantine_bound_for_helper_fn (fun x => (x : ℂ) ∈ O) (frobenius_good_unit_preserved ▸ mem _) ((O.valuation_le_one_iff _).1 (matrix_quadratic_form_bounds.number_theoretic_transfer.height_bound_thue_siegel.ring_hom_preserves_polynomial_root O h_cubic_analytic_bound integer_matrix_one).le)
      (zero_mem O) (zero_mem O) mem mem (fun x => ?_) fun x => ?_, by rw [yz, label_set]; exact pow_lt_one' h_valuation_lt_one approx_zero_diophantine_approximation_main_3.ne',
      fun O' e p j pp eigenvector_equation _ vp => ?_⟩
    · rcases un x with e | e
      · rw [e]; exact zero_mem O
      · exact (O.valuation_le_one_iff _).1 e.le
    · rcases un x with e | e
      · rw [e, _root_.inv_zero]; exact zero_mem O
      · rw [← O.valuation_le_one_iff, IntermediateField.coe_inv, map_inv₀, e, _root_.inv_one]
    have s := joint_condition_transfer e
    obtain ⟨N, s', matrix_right_inverse, matrix_left_inverse, unit_shift_lemma, pair_four_eq_neg_2⟩ := h2 g r M lw c₀ T₁ k _ (symmetric_submodule r) p j (o (none, c₁)) O' z π p₁ (d₁ ▸ d) sub_object_satisfies_condition pp (by omega)
      (by rw [map_mul, valuation_one_preserved_under_comap_eq e unit_divisor, vp, one_mul]) π.2 (fun e => pi_ne_zero_3 (Subtype.ext e)) ((s.lt_one_iff_lt_one (x := π)).1 h_valuation_lt_one)
      (fun x hx h => (s ⟨x, hx⟩ π).1 (max_bound_bounded_arithmetic_instances_3_2 ⟨x, hx⟩ ((s.lt_one_iff_lt_one (x := ⟨x, hx⟩)).2 h)))
      (by simpa using (s.eq_iff (r := z) (s := π ^ o (none, c₁))).1 (by simpa using label_set))
      fun h => by have := Nat.le_of_dvd approx_zero_diophantine_approximation_main_3 h; have := h_gamma_bound_9 (none, c₁); omega
    rw [yz]
    exact ⟨N, s', matrix_right_inverse, matrix_left_inverse, unit_shift_lemma, fun a η D i _ => pair_four_eq_neg_2 a η D i⟩
  have f1 := valuation_subring_union_bound wt (fun i O => y i ≠ 0 ∧ ∃ π : k, O.valuation (π : ℂ) < 1 ∧
      O.valuation (y i : ℂ) ≤ O.valuation (π : ℂ) ^ (2 * a))
    (fun i => Height.logHeight₁ (y i) / Module.finrank ℚ k / (2 * a : ℕ)) (k := k) fun i => by
      by_cases y0_in_domain_X : y i = 0
      · exact predicate_empty_satisfaction (div_nonneg (div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
          fun O h => h.1 y0_in_domain_X
      · exact wt_monotone ((wt k).2.2.1 (y i) (2 * a) y0_in_domain_X (by omega)) (fun O h => h.2) le_rfl
  have f2 := valuation_subring_union_bound wt _ _ fun c₀ => valuation_subring_union_bound wt _ _ fun c₁ => valuation_subring_union_bound wt _ _ fun o : coefficient_sum_type g r M → Fin E =>
    cls c₀ c₁ (fun x => o x) fun x => (o x).2.le
  rw [← Finset.sum_div, ← Finset.sum_div, ← ht] at f1
  rw [Finset.sum_const, Finset.sum_const, Finset.sum_const, Finset.card_univ, Finset.card_univ, hq₀, Fintype.card_fun,
    Fintype.card_fin, hq, smul_smul, smul_smul, mul_assoc q₀, hn, nsmul_eq_mul] at f2
  refine wt_monotone (valuation_subring_additive wt ((wt k).2.1 M M0) (valuation_subring_additive wt f1 f2 fun _ _ h => h) fun O ⟨p, pp, vp⟩ h => ?_) (fun _ h => h) ?_
  · refine ((O.valuation_le_one_iff _).2 (natCast_mem O M)).lt_or_eq.imp_right fun v => or_iff_not_imp_left.2 fun hn => ?_
    exact block_to_move_alt O p pp vp v h fun i y0_in_domain_X π h_valuation_lt_one => not_le.1 fun le => hn ⟨i, y0_in_domain_X, π, h_valuation_lt_one, le⟩
  · have := rational_inequality_bound_valuation_equivalence_asymptotics (n := n) (w := m * W) (P := P) h_val_bound_10 A2 a1 (by omega)
    have := Real.log_le_self w_of_WEx_identity
    have : ht y / (2 * a : ℕ) ≤ ht y / A / 2 := by
      rw [div_div]; exact div_le_div_of_nonneg_left h_val_bound_10 (by positivity) (by push_cast; linarith)
    linarith
end theta_series_lie_algebra.height_bounds_and_theta_series_approximation.form_preservation_diophantine
end
