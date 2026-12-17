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

theorem valuation_subring_union_bound (wt : flat_instance_indexed_norm_entropy_fiber) {k : vector_field_and_frame_conditions} [NumberField k] {ι : Type} [Fintype ι] (P : ι → ValuationSubring ℂ → Prop) (t : ι → ℝ)
    (h : ∀ i, p_adic_condition k (P i) (t i)) : p_adic_condition k (fun O => ∃ i, P i O) (∑ i, t i) :=
  (wt k).1 ι _ P t _ (fun i _ => h i) fun _ _ ⟨i, hi⟩ => ⟨i, Finset.mem_univ i, hi⟩
theorem valuation_subring_additive (wt : flat_instance_indexed_norm_entropy_fiber) {k : vector_field_and_frame_conditions} [NumberField k] {P Q R : ValuationSubring ℂ → Prop} {t t' : ℝ} (h : p_adic_condition k P t)
    (h' : p_adic_condition k Q t') (e : ∀ O, (∃ p : ℕ, p.Prime ∧ O.valuation (p : ℂ) < 1) → R O → P O ∨ Q O) : p_adic_condition k R (t + t') := by
  have := (wt k).1 Bool Finset.univ (fun b => cond b P Q) (fun b => cond b t t') R (by rintro (_ | _) -; exacts [h', h])
    fun O a b => (e O a b).elim (fun x => ⟨true, Finset.mem_univ _, x⟩) fun x => ⟨false, Finset.mem_univ _, x⟩
  rwa [Fintype.sum_bool] at this
def galois_root_adjoin {k : vector_field_and_frame_conditions} (u : coefficient_sum_type g r M → k) (approx_norm : optional_ordered_pair r → ℕ) (C N₀ : ℕ) (c₁ : separating_model_data g M) (a : coefficient_sum_type g r M → ℕ) (O : ValuationSubring ℂ) :
    Prop := O.valuation (M : ℂ) = 1 ∧ u (none, c₁) ≠ 0 ∧ 0 < a (none, c₁) ∧
  (∃ b : lie_algebra_basis_structure g, ∀ c, matrix_quadratic_form_bounds.number_theoretic_transfer.local_data_structure_local_embedding_approximation_2 b c → u (none, c) = 0 ∨ 0 < a (none, c)) ∧
  (∀ c, u c ≠ 0 → C * |(a c : ℚ) - N₀ * a (none, c₁) * approx_norm c.1| ≤ N₀) ∧ ∃ π : k, π ≠ 0 ∧ O.valuation (π : ℂ) < 1 ∧
    (∀ x : k, O.valuation (x : ℂ) < 1 → O.valuation (x : ℂ) ≤ O.valuation (π : ℂ)) ∧
    ∀ c, u c ≠ 0 → O.valuation ((u c * u (none, c₁) ^ (N₀ * approx_norm c.1) : k) : ℂ) = O.valuation (π : ℂ) ^ a c
theorem diophantine_approximation_existence_valuation_equivalence_asymptotics (M0 : 0 < M) {T : triplet_structure (g + r)} {k : vector_field_and_frame_conditions} [NumberField k] {y : coefficient_sum_type g r M × coefficient_sum_type g r M → k} (hy : family_of_points M T k y)
    {U : Finset (separating_model_data g M)} (hU : covering_set_property U) (off : ∀ c ∈ U, theta_series_lie_algebra.co M T (none, c) ≠ 0) {approx_norm : optional_ordered_pair r → ℕ} (n0 : approx_norm none = 0)
    (n1 : ∀ o, approx_norm o ≤ r ∧ (o ≠ none → 0 < approx_norm o)) (C : ℕ) {A : ℕ} (mem_A_zero_iff : 0 < A) {O : ValuationSubring ℂ} {p : ℕ}
    (pp : p.Prime) (vp : O.valuation (p : ℂ) < 1) (unit_divisor : O.valuation (M : ℂ) = 1) (option_condition : ¬ divisibility_and_valuation_minimization M T O)
    (submatrix_2 : ∀ i, y i ≠ 0 → ∀ π : k, O.valuation (π : ℂ) < 1 → O.valuation (π : ℂ) ^ A < O.valuation (y i : ℂ)) :
    ∃ (c₀ c₁ : separating_model_data g M) (a : coefficient_sum_type g r M → Fin (A + (C + 1) * A * A * r)),
      galois_root_adjoin (fun c => y (c, none, c₀)) approx_norm C ((C + 1) * A) c₁ (fun c => a c) O := by
  haveI : Nonempty (separating_model_data g M) := ⟨fun _ => ⟨0, M0⟩⟩
  obtain ⟨c₀, max_bound_bounded_arithmetic_instances_3_2⟩ := Finite.exists_max fun c => O.valuation (theta_series_lie_algebra.co M T (none, c))
  obtain ⟨b₀, hb₀⟩ := not_forall.1 option_condition
  obtain ⟨c₁, q_bracket_bound, pm_identity⟩ := hU.2 b₀
  have d0 : 0 < O.valuation (theta_series_lie_algebra.co M T (none, c₀)) := (zero_lt_iff.2 ((map_ne_zero _).2 (off c₁ q_bracket_bound))).trans_le (max_bound_bounded_arithmetic_instances_3_2 c₁)
  have v : ∀ x, O.valuation (y (x, none, c₀) : ℂ) = O.valuation (theta_series_lie_algebra.co M T x) / O.valuation (theta_series_lie_algebra.co M T (none, c₀)) :=
    fun x => by rw [hy.2.2, scaling_factor_existence, map_div₀]
  have inv_apply_2 : ∀ x, y ((none, c₀), x) = (y (x, none, c₀))⁻¹ := fun x => Subtype.ext (by
    rw [IntermediateField.coe_inv, hy.2.2, hy.2.2, scaling_factor_existence, scaling_factor_existence, inv_div])
  have z0 : y ((none, c₁), none, c₀) ≠ 0 := fun e => by
    have := v (none, c₁)
    rw [e, ZeroMemClass.coe_zero, map_zero] at this
    exact div_ne_zero ((map_ne_zero _).2 (off c₁ q_bracket_bound)) d0.ne' this.symm
  obtain ⟨π, pi_ne_zero_3, h_valuation_lt_one, h_matrix_proximity, ord⟩ := discrete_valuation_generator_exists_valuation_equivalence_asymptotics (k := k) pp vp
  have g_at_base : 0 < O.valuation (π : ℂ) := zero_lt_iff.2 ((map_ne_zero _).2 fun e => pi_ne_zero_3 (Subtype.ext e))
  have : ∀ x : coefficient_sum_type g r M, ∃ b : ℤ, -(A : ℤ) < b ∧ b < A ∧ (x.1 = none → 0 ≤ b) ∧ (y (x, none, c₀) ≠ 0 →
      O.valuation (y (x, none, c₀) : ℂ) = O.valuation (π : ℂ) ^ b ∧ (x.1 = none → matrix_quadratic_form_bounds.number_theoretic_transfer.local_data_structure_local_embedding_approximation_2 b₀ x.2 → 0 < b)) := fun x => by
    by_cases x0 : y (x, none, c₀) = 0
    · exact ⟨0, by omega, by omega, fun _ => le_rfl, fun h => (h x0).elim⟩
    obtain ⟨b, e⟩ := ord _ x0
    have a1 := submatrix_2 _ x0 π h_valuation_lt_one
    have a2 := submatrix_2 ((none, c₀), x) (by rw [inv_apply_2]; exact inv_ne_zero x0) π h_valuation_lt_one
    rw [inv_apply_2, IntermediateField.coe_inv, map_inv₀, e, ← _root_.zpow_neg, ← _root_.zpow_natCast,
      zpow_lt_zpow_iff_right_of_lt_one₀ g_at_base h_valuation_lt_one] at a2
    rw [e, ← _root_.zpow_natCast, zpow_lt_zpow_iff_right_of_lt_one₀ g_at_base h_valuation_lt_one] at a1
    obtain ⟨o, c⟩ := x
    refine ⟨b, by omega, a1, ?_, fun _ => ⟨e, ?_⟩⟩
    · rintro rfl
      rw [← zpow_le_one_iff_right_of_lt_one₀ g_at_base h_valuation_lt_one, ← e, v]
      exact div_le_one_of_le₀ (max_bound_bounded_arithmetic_instances_3_2 c) zero_le
    · rintro rfl cl
      rw [← zpow_lt_one_iff_right_of_lt_one₀ g_at_base h_valuation_lt_one, ← e, v, div_lt_one₀ d0]
      exact not_le.1 fun h => hb₀ ⟨c, cl, fun c' => (max_bound_bounded_arithmetic_instances_3_2 c').trans h⟩
  choose b bound_iterated k_leq_R_bound card_le_two_pow_T block_matrix_assembly using this
  obtain ⟨β, hβ⟩ := Int.eq_ofNat_of_zero_le (card_le_two_pow_T (none, c₁) rfl)
  have h_beta_3 : 0 < β := by have := (block_matrix_assembly _ z0).2 rfl pm_identity; omega
  have proj_to_j_ne : β ≤ A := by have := k_leq_R_bound (none, c₁); omega
  have : ∀ x : coefficient_sum_type g r M, ∃ a : Fin (A + (C + 1) * A * A * r), ((a : ℕ) : ℤ) = b x + ((C + 1) * A * β * approx_norm x.1 : ℕ) := fun x => by
    have matrix_right_inverse : (C + 1) * A * β * approx_norm x.1 ≤ (C + 1) * A * A * r := Nat.mul_le_mul (Nat.mul_le_mul_left _ proj_to_j_ne) (n1 _).1
    have matrix_left_inverse : 0 ≤ b x ∨ A ≤ (C + 1) * A * β * approx_norm x.1 := by
      by_cases h : x.1 = none
      · exact .inl (card_le_two_pow_T x h)
      · exact .inr (((Nat.le_mul_of_pos_left A C.succ_pos).trans (Nat.le_mul_of_pos_right _ h_beta_3)).trans
          (Nat.le_mul_of_pos_right _ ((n1 _).2 h)))
    have := bound_iterated x
    have := k_leq_R_bound x
    generalize (C + 1) * A * β * approx_norm x.1 = s at *
    exact ⟨⟨(b x + s).toNat, by omega⟩, by simp only; omega⟩
  choose a ha using this
  have analytic : ∀ c, ((a (none, c) : ℕ) : ℤ) = b (none, c) := fun c => by rw [ha, n0]; simp
  have a1 : (a (none, c₁) : ℕ) = β := by have := analytic c₁; omega
  refine ⟨c₀, c₁, a, unit_divisor, z0, h_beta_3.trans_eq a1.symm, ⟨b₀, fun c cl => or_iff_not_imp_left.2 fun h => ?_⟩, fun x _ => ?_, π, pi_ne_zero_3, h_valuation_lt_one, h_matrix_proximity,
    fun x h => ?_⟩
  · have := (block_matrix_assembly _ h).2 rfl cl
    have := analytic c
    simp only; omega
  · have e : ((a x : ℕ) : ℚ) = b x + ((C + 1) * A : ℕ) * β * approx_norm x.1 := by exact_mod_cast ha x
    have f : |(b x : ℚ)| ≤ A := by exact_mod_cast (abs_lt.2 ⟨bound_iterated x, k_leq_R_bound x⟩).le
    simp only [a1, e, add_sub_cancel_right]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left f (Nat.cast_nonneg (α := ℚ) C), Nat.cast_nonneg (α := ℚ) A]
  · simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow, map_mul, map_pow]
    rw [(block_matrix_assembly _ h).1, (block_matrix_assembly _ z0).1, hβ, ← _root_.zpow_natCast _ (a x : ℕ), ha, zpow_add₀ g_at_base.ne', _root_.zpow_natCast,
      _root_.zpow_natCast, ← pow_mul]
    congr 2; ring

set_option maxHeartbeats 600000 in
theorem composite_bundle_implies_main_implication_chain_4 (dominates_via : composite_prop_bundle) (l : symplectic_orbit_axioms_bundle) (hM : measurable_bounded_measurable_bounded_integrability) : main_implication_chain_4_height_bounds_and_theta_series_approximation := by
  intro hC h2 wt bound_iterated _ g M lw r
  classical
  have M0 := lw_implies_positive_valuation_height_approximation lw
  obtain ⟨m, I, hI⟩ := finite_indexed_assignment_existence g r M
  obtain ⟨C, c, hC⟩ := hC g r M m lw
  obtain ⟨approx_norm, n0, n1⟩ := bounded_natural_valued_function_exists r
  obtain ⟨c', 𝒯, h_mu_property, hT⟩ := lw.2.1 g (.inl rfl)
  have graded_alg_hom_iterated := hM g r M c' 𝒯 h_mu_property
  obtain ⟨q₀, hq₀⟩ : ∃ q, Fintype.card (separating_model_data g M) = q := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, Fintype.card (coefficient_sum_type g r M) = q := ⟨_, rfl⟩
  have iterate_bound_by_next_a := (rho_structure.const 2).mul rho_structure.identity_is_polynomial_growth
  have transform_neg_I_smul_composition := (rho_structure.const (C + 1)).mul iterate_bound_by_next_a
  have pE := iterate_bound_by_next_a.add ((transform_neg_I_smul_composition.mul iterate_bound_by_next_a).mul (rho_structure.const r))
  have sum_of_coefficients := (rho_structure.const q₀).mul ((rho_structure.const q₀).mul (pE.pow q))
  have w_is := (((rho_structure.const 2).mul pE).add (rho_structure.const 1)).mul ((rho_structure.const 1).add (transform_neg_I_smul_composition.mul (rho_structure.const r)))
  have restrict_first_coords := ((iterate_bound_by_next_a.mul (sum_of_coefficients.mul ((rho_structure.const m).mul w_is))).add pE).add (rho_structure.const 2)
  obtain ⟨e, he⟩ := (rho_structure.const (M + 1)).add ((sum_of_coefficients.add (rho_structure.const 1)).mul (restrict_first_coords.pow c))
  refine ⟨2 * e, fun A A2 T k _ y hy => or_iff_not_imp_right.2 fun nd => ?_⟩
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
  obtain ⟨B, hC⟩ := hC P (by omega)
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
