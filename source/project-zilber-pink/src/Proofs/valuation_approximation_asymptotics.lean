import Proofs.valuation_frobenius_approx
set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.height_bounds_and_theta_series_approximation.form_preservation_diophantine
open Matrix Complex matrix_quadratic_form_bounds Filter Topology Metric
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (upper_triangle_function sym full_point approximation_structure_probabilistic_independence_bounds good_set_conditions bounded_coefficient_condition_bounded_growth_radical fiber_action_on_point extend_action)
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds (over_element_in_subring integral_closure_with_rationals kernel_sub val eval_ring_hom_transcendence_valuation_bounds_3 presentation_data_descent_data_frobenius_lifting good_element_structure_valuation_integral_closure_convergence truncation_cone_approximation lattice_reindexing_linear_maps integer_matrix_properties)
open matrix_quadratic_form_bounds.number_theoretic_transfer (lie_algebra_basis_structure closure_transfer_across_spans complex_exponential_at_rational covering_set_property p_adic_valuation_bound_spectral_decomposition_core shift_le_out size_bound_class int_to_complex_polynomial rename_polynomial_with_factor matrix_to_complex finite_covering_number analytic_section_into_set zero_t fraction_ring_embedding lift_zmod_equidistribution_approximation analytic_function_algebraic_dependence exponential_growth_rate integrated fin_succ_equiv_apply mem_of_int_mul)
variable {g r M m n : ℕ}
open NumberField
open matrix_quadratic_form_bounds.number_theoretic_transfer.height_bound_thue_siegel (rho_structure)

theorem algebraic_element_in_valuation_ring_valuation_equivalence_asymptotics {O : ValuationSubring ℂ} {σ : ℂ ≃+* ℂ} (h : valuation_ring_contraction O σ) {x : ℂ} (hx : IsAlgebraic ℚ x) (m : σ x ∈ O) :
    x ∈ O := by
  by_contra n
  have x0 : x ≠ 0 := fun e => n (e ▸ zero_mem O)
  have a := O.mem_nonunits_iff.1 (O.inv_mem_nonunits_iff.2 (.inr n))
  have b := O.valuation.map_add_lt (h _ hx.inv ((O.valuation_le_one_iff _).1 a.le)) a
  rw [sub_add_cancel, map_inv₀, ← O.mem_nonunits_iff, O.inv_mem_nonunits_iff] at b
  exact b.elim ((map_ne_zero σ).2 x0) (· m)
def bad_reduction_condition {k : vector_field_and_frame_conditions} (y y' : coefficient_sum_type g r M × coefficient_sum_type g r M → k) (i : separating_model_data g M × Finset (coefficient_sum_type g r M) × coefficient_sum_type g r M) (O : ValuationSubring ℂ) :
    Prop := O.valuation (M : ℂ) = 1 ∧ is_valid_cover i.2.1 ∧ y (i.2.2, none, i.1) ≠ y' (i.2.2, none, i.1) ∧
  (∀ c, (y' (c, none, i.1) : ℂ) ∈ O) ∧ (∀ c ∈ i.2.1, O.valuation (y' (c, none, i.1) : ℂ) = 1) ∧
  (∀ c, O.valuation ((y (c, none, i.1) : ℂ) - y' (c, none, i.1)) ≤
    O.valuation ((y (i.2.2, none, i.1) : ℂ) - y' (i.2.2, none, i.1))) ∧ ∃ σ, valuation_ring_contraction O σ ∧ ∀ j, σ (y j) = y' j
theorem existence_of_approximation_index (M0 : 0 < M) {T T' : triplet_structure (g + r)} {k : vector_field_and_frame_conditions} {y y' : coefficient_sum_type g r M × coefficient_sum_type g r M → k} (hy : family_of_points M T k y)
    (hy' : family_of_points M T' k y') (off : ∃ c, theta_series_lie_algebra.co M T' (none, c) ≠ 0) (ne : scaling_factor_existence (theta_series_lie_algebra.co M T') ≠ scaling_factor_existence (theta_series_lie_algebra.co M T))
    {O : ValuationSubring ℂ} (unit_divisor : O.valuation (M : ℂ) = 1) (mv : inner_derivation_mod (scaling_factor_existence (theta_series_lie_algebra.co M T)) (scaling_factor_existence (theta_series_lie_algebra.co M T')) O)
    (combined_gauge_map : divisibility_and_valuation_minimization M T' O) (twisted_coeval_term : ¬ toroidal_decomposition_data M ⊥ T' O) : ∃ i, bad_reduction_condition y y' i O := by
  classical
  haveI : Nonempty (separating_model_data g M) := ⟨fun _ => ⟨0, M0⟩⟩
  choose c hc using fun o => Finite.exists_max fun c => O.valuation (theta_series_lie_algebra.co M T' (o, c))
  have d0 : O.valuation (theta_series_lie_algebra.co M T' (none, c none)) ≠ 0 := fun e => by
    obtain ⟨c', h⟩ := off
    exact h ((map_eq_zero _).1 (le_zero_iff.1 (e ▸ hc none c')))
  have top : ∀ o, O.valuation (theta_series_lie_algebra.co M T' (o, c o)) = O.valuation (theta_series_lie_algebra.co M T' (none, c none)) := by
    rintro (_ | p)
    · rfl
    by_contra n
    refine twisted_coeval_term ⟨Pi.single p 1, c, fun S hS => by rw [(Submodule.mem_bot ℚ).1 hS]; simp [mod_p_map], hc, ?_⟩
    rwa [Finset.prod_eq_single p (fun q _ hq => by rw [Pi.single_eq_of_ne hq, zpow_zero]) (by simp), Pi.single_eq_same,
      zpow_one, map_div₀, Ne, div_eq_one_iff_eq d0]
  have v : ∀ x, O.valuation (y' (x, none, c none) : ℂ) =
      O.valuation (theta_series_lie_algebra.co M T' x) / O.valuation (theta_series_lie_algebra.co M T' (none, c none)) := fun x => by rw [hy'.2.2, scaling_factor_existence, map_div₀]
  obtain ⟨σ, s1, s2⟩ := mv
  have cancellation_mod_three : ∀ j, σ (y j) = y' j := fun j => by rw [hy.2.2, hy'.2.2, s2]
  obtain ⟨c₁, max_bound_bounded_arithmetic_instances_3_2⟩ := Finite.exists_max fun x => O.valuation ((y (x, none, c none) : ℂ) - y' (x, none, c none))
  obtain ⟨U₀, u1, double_submodule_via_product⟩ := matrix_quadratic_form_bounds.number_theoretic_transfer.height_bound_thue_siegel.tree_covering_property M0 (fun x => O.valuation (y' ((none, x), none, c none) : ℂ) = 1) fun b =>
    (combined_gauge_map b).imp fun x h => ⟨h.1, by rw [v, le_antisymm (hc none x) (h.2 _), div_self d0]⟩
  refine ⟨(c none, Finset.univ.filter fun x => O.valuation (y' (x, none, c none) : ℂ) = 1, c₁), unit_divisor,
    ⟨⟨U₀, u1, fun x h => Finset.mem_filter.2 ⟨Finset.mem_univ _, double_submodule_via_product x h⟩⟩,
      fun o => ⟨c o, Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [v, top, div_self d0]⟩⟩⟩, fun e => ne ?_,
    fun x => (O.valuation_le_one_iff _).1 ?_, fun x h => (Finset.mem_filter.1 h).2, max_bound_bounded_arithmetic_instances_3_2, σ, s1, cancellation_mod_three⟩
  · have eq : ∀ x, theta_series_lie_algebra.co M T x / theta_series_lie_algebra.co M T (none, c none) = theta_series_lie_algebra.co M T' x / theta_series_lie_algebra.co M T' (none, c none) := fun x => by
      have := max_bound_bounded_arithmetic_instances_3_2 x
      rw [show y (c₁, none, c none) = _ from e, sub_self, map_zero, le_zero_iff, map_eq_zero, sub_eq_zero, hy.2.2,
        hy'.2.2] at this
      exact this
    have d' := (map_ne_zero _).1 d0
    have d : theta_series_lie_algebra.co M T (none, c none) ≠ 0 := fun z => by
      have := eq (none, c none)
      rw [z, div_zero, div_self d'] at this
      exact zero_ne_one this
    funext j
    rw [scaling_factor_existence, scaling_factor_existence, ← div_div_div_cancel_right₀ d', ← eq, ← eq, div_div_div_cancel_right₀ d]
  · rw [v]; exact div_le_one_of_le₀ ((hc x.1 x.2).trans_eq (top _)) zero_le

set_option maxHeartbeats 600000 in
theorem main_implication_chain_three_valuation_equivalence_asymptotics (dominates_via : composite_prop_bundle) (l : symplectic_orbit_axioms_bundle) (h0 : quotient_ker_one_minus_sigma_mod_range) : main_implication_chain_3_height_bounds_and_theta_series_approximation := by
  intro lw hC h1 field_automorphism_transfer_instance eval_shift_hom left_kernel_of_one_minus_eps wt hM _ g
  refine chain_threshold_structure.mono (lw g) fun M M0 lw r => ?_
  classical
  obtain ⟨m, I, hI⟩ := finite_indexed_assignment_existence g r M
  obtain ⟨C, c, hC⟩ := hC g r M m lw
  obtain ⟨N₀, diag⟩ := uniform_threshold_exists_valuation_equivalence_asymptotics dominates_via l g r
  obtain ⟨c', 𝒯, h_mu_property, -⟩ := lw.2.1 g (.inl rfl)
  have graded_alg_hom_iterated := hM g r M c' 𝒯 h_mu_property
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card (separating_model_data g M × Finset (coefficient_sum_type g r M) × coefficient_sum_type g r M) = n := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, Fintype.card (coefficient_sum_type g r M) = q := ⟨_, rfl⟩
  obtain ⟨e, he⟩ := (rho_structure.const (M + 1 + N₀)).add ((rho_structure.const (n + 1)).mul
    (((((rho_structure.const 2).mul rho_structure.identity_is_polynomial_growth).mul (rho_structure.const (n * (m * (q + 6))))).add (rho_structure.const 2)).pow c))
  refine ⟨2 * e, fun A A2 => ?_⟩
  obtain ⟨a, a2, a1, top⟩ := integer_rounding_bound_valuation_equivalence_asymptotics A2
  replace top := top e _ (he a a2)
  obtain ⟨P, hP⟩ : ∃ P, 2 * a * (n * (m * (q + 6))) + 2 = P := ⟨_, rfl⟩
  simp only [hP] at top
  push_cast at top
  have w_is_grade_zero : (0 : ℝ) ≤ (P : ℝ) ^ c := by positivity
  have w_of_EE_identity : (0 : ℝ) ≤ n * (P : ℝ) ^ c := by positivity
  have w_of_WEx_identity : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have W_cubed_zero : (0 : ℝ) ≤ N₀ := Nat.cast_nonneg _
  obtain ⟨B, hC⟩ := hC P (by omega)
  refine ⟨B, fun 𝔲 T T' k _ y y' hu hy hy' => ?_⟩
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
