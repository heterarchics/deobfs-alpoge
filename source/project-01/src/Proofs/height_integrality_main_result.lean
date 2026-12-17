import Proofs.span_submodule_heights
import Proofs.parametric_inequality_bounds
set_option autoImplicit false

open theta_abelian_variety_heights theta_abelian_variety_heights.P.parametric_tower_factorial_inequalities Matrix in
theorem theta_abelian_variety_heights.P.main_opaque_result_with_14_hypotheses (growack_function_properties_holds : theta_abelian_variety_heights.growack_function_properties) (hk : theta_abelian_variety_heights.tensor_extension_with_matrix_compatibility) (ql : theta_abelian_variety_heights.frobenius_degree_bound) (mod : theta_abelian_variety_heights.exists_reduction_family) (main_result_54 : theta_abelian_variety_heights.approximation_height_bound_theta_abelian_variety_heights) (main_result_four_hypotheses : theta_abelian_variety_heights.height_nonneg_seminorm_bound) (opaque_theorem_10 : theta_abelian_variety_heights.bilinear_orthogonality_extension) (exponential_growth_bound_main : theta_abelian_variety_heights.subfield_existence_discriminant_bound) (ker : theta_abelian_variety_heights.subgroup_is_special) (approximation_height_bound_main : theta_abelian_variety_heights.basis_change_with_height_control) (truncated_expansion : theta_abelian_variety_heights.matrix_relation_for_doubled_vectors)
    (main_theorem_16 : theta_abelian_variety_heights.dimension_height_lower_bound) (diophantine_approximation_height_bound_3 : theta_abelian_variety_heights.height_reduction_via_matrix) : theta_abelian_variety_heights.integrality_and_height_lower_bound := by
  intro ι T D _ _ _ k R β x ξ τ M d S t hd t0 proper_subgroup_existence hS eval_composed_with_w_nonzero iso
  obtain ⟨L, G₀, E, -, hL⟩ := mod ι T D k R β x ξ τ M
  obtain ⟨⟨-, pr⟩, hq⟩ := main_result_54 ι T D k R β x ξ τ M L G₀ E
  obtain ⟨field_extension_valuation_closure, -, ev_negation_identity⟩ := ql T _ pr
  have := M.fd
  have d1 : 1 ≤ d := (Module.finrank_pos (R := ℚ) (M := k)).trans_le hd
  have r1 := M.le.1
  replace main_result_four_hypotheses := main_result_four_hypotheses ι T D k R β x ξ τ M
  replace ker := ker ι T D k R β x ξ τ M
  replace approximation_height_bound_main := approximation_height_bound_main ι T D k R β x ξ τ M
  replace truncated_expansion := truncated_expansion ι T D k R β x ξ τ M
  replace main_theorem_16 := main_theorem_16 ι T D k R β x ξ τ M
  replace diophantine_approximation_height_bound_3 := fun g (k₁ : irreducible_bounded_degree) (_ : NumberField k₁) F => diophantine_approximation_height_bound_3 ι T D k R β x ξ τ M g k₁ F (iterated_power_tower_bounded_height_finiteness 9 R)
  beta_reduce at main_result_four_hypotheses ker approximation_height_bound_main truncated_expansion main_theorem_16 diophantine_approximation_height_bound_3 hq hL
  have m := fun j j' h => growack_function_properties_holds.1 j j' R R h le_rfl
  have c0 := growack_function_properties_holds.2.1 3 R
  have c1 := m 1 3 (by omega)
  have c2 := m 2 3 (by omega)
  have four_element_fin_vector := m 4 6 (by omega)
  have shifted_cl_index := m 6 9 (by omega)
  have main_result_104 := (parametric_tower_factorial_inequalities.to_function (show 10 ≤ iterated_power_tower_bounded_height_finiteness 3 R by omega)).trans ((growack_function_properties_holds.2.2.1 3 R _ le_rfl).trans (m (3 + 1) 9 (by omega)))
  have main_classification_result := growack_function_properties_holds.2.1 6 R
  have g1 := lt_ack_right 7 (iterated_power_tower_bounded_height_finiteness 9 R)
  have g2 : _ ≤ ack 8 R := (growack_function_properties_holds.2.2.1 8 _ _ (le_self_add.trans (growack_function_properties_holds.2.1 8 (ack 7 (iterated_power_tower_bounded_height_finiteness 9 R))))).trans (growack_function_properties_holds.2.2.2.2.2 7 R (by omega) (by omega)).2
  generalize ack 7 (iterated_power_tower_bounded_height_finiteness 9 R) = G at diophantine_approximation_height_bound_3 g1 g2
  generalize ack 8 R = W at g2 ⊢
  generalize iterated_power_tower_bounded_height_finiteness 9 R = κ at diophantine_approximation_height_bound_3 shifted_cl_index main_result_104 g1
  generalize iterated_power_tower_bounded_height_finiteness 6 R = e₆ at ker four_element_fin_vector shifted_cl_index main_classification_result
  generalize iterated_power_tower_bounded_height_finiteness 4 R = e₄ at main_theorem_16 four_element_fin_vector
  generalize iterated_power_tower_bounded_height_finiteness 3 R = c at main_result_four_hypotheses hq c0 c1 c2 main_result_104
  generalize iterated_power_tower_bounded_height_finiteness 2 R = w₂ at truncated_expansion c2
  generalize iterated_power_tower_bounded_height_finiteness 1 R = w₁ at approximation_height_bound_main hL c1
  clear m growack_function_properties_holds
  replace c0 : R + 16 ≤ c := by omega
  replace main_classification_result : 1 ≤ e₆ := by omega
  have secondary_classification_result : c ≤ c ^ 3 := Nat.le_self_pow three_ne_zero c
  have C1 : (1 : ℝ) ≤ c := Nat.one_le_cast.2 (by omega)
  have form_preservation_diophantine : (4 : ℝ) ≤ G := by exact_mod_cast (by omega : 4 ≤ G)
  have germ_at_zero : (0 : ℝ) < G := by linarith
  have wd : ∀ e ≤ G, ∀ b, b ∈ orthogonal_complement_set e x {a | a ∈ AddSubgroup.closure S ∧ quadratic_limit_function (ht ∘ x) a ≤ ((G : ℝ) ^ (2 * G)) ^ 2 * t} := fun e he b p hp => by
    have u : ∀ y : ι → Q, (fun r : (Fin e → ι) × (Fin 0 → ι) => p r.1) ⬝ᵥ theta_abelian_variety_heights.to_function (product_powers e y) (product_powers 0 y) = p ⬝ᵥ product_powers e y := fun y => by
      simp [dotProduct, theta_abelian_variety_heights.to_function, product_powers, Fintype.sum_prod_type]
    refine eval_composed_with_w_nonzero b e p fun a s => (u _).symm.trans (opaque_theorem_10 ι ι T x x _ _ e 0 _ S E.box_set E.box_set (fun w r => (u _).trans (hp w ⟨?_,
      (ev_negation_identity S _ t t0 (fun a s => (hS a s).2) w r).trans (mul_le_mul_of_nonneg_right (power_bound_by_tower (by omega) he (by omega)) t0)⟩)) a s)
    obtain ⟨l, -, h, rfl⟩ := r
    exact list_sum_mem fun b hb => (h b hb).elim (fun z => AddSubgroup.subset_closure z) fun z => neg_mem_iff.1 (AddSubgroup.subset_closure z)
  have height_bound_implications : (1 : ℝ) ≤ (G : ℝ) ^ (2 * G) := one_le_pow₀ (by linarith)
  obtain ⟨term_one_x, total_scale, power_p_minus_one_in_closure⟩ := finsupp_of_fin_function (c := c) (R := G) (E := e₆) (by omega) (by omega) d1 (by omega) (by omega) le_rfl (by omega) g2
  have morphism_evaluation_at_points : ((16 * c ^ 2 * G ^ 2 * (G ^ (2 * G)) ^ 2 * d ^ 3 : ℕ) : ℝ) = 16 * c ^ 2 * G ^ 2 * ((G : ℝ) ^ (2 * G)) ^ 2 * d ^ 3 := by push_cast; rfl
  generalize 16 * c ^ 2 * G ^ 2 * (G ^ (2 * G)) ^ 2 * d ^ 3 = Z at term_one_x total_scale power_p_minus_one_in_closure morphism_evaluation_at_points
  generalize (G : ℝ) ^ (2 * G) = N at wd height_bound_implications morphism_evaluation_at_points
  have eq : ∀ (g : (ι → Q) ≃ₗ[Q] ι → Q) (k₁ : irreducible_bounded_degree) (H : ℝ), 0 ≤ H → (∀ a ∈ AddSubgroup.closure S, quadratic_limit_function (ht ∘ x) a ≤ 4 * (N ^ 2 * t) → CompatibleResidueMapClass k₁ (g (x a)) ∧ ht (g (x a)) ≤ H) →
      poly_ring_galois_valuation_descent ξ (c * (c * (H + 1) + 1)) ∧ ∃ F : Matrix ι (Fin 4 → ι) Q, (∀ i, closure_under_ops_analytic_closure_operations k₁ (F i)) ∧ ∀ a, sieve_parameter_conditions (F *ᵥ product_powers 4 (g (x a))) (g (x (2 • a))) := fun g k₁ H H0 h =>
    (truncated_expansion g k₁ _ H (wd (2 * R) (by omega)) fun a ha n hn => h _ (nsmul_mem ha.1 n) (((congrArg _ (natCast_zsmul a n)).symm.trans (field_extension_valuation_closure n a)).trans_le (computable_binary_composition_computable_function_closure_5 hn (by positivity) ha.2))).imp_left
      fun j n a => ((main_result_four_hypotheses _ j).2 n a).trans (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.2 c2) (by linarith)) le_rfl) c.cast_nonneg)
  have main_composite_vanishing_transfer : ∀ y : ι → Q, CompatibleResidueMapClass ⊤ y := fun y => ⟨y, fun _ => IntermediateField.mem_top, 1, one_ne_zero, (one_smul _ _).symm⟩
  have n0 : ∀ H, poly_ring_galois_valuation_descent ξ H → 0 ≤ H := fun H j => (hk _ Unit _ 0).1.trans (j 0 Fin.elim0)
  have h0 := (hk _ Unit (co L G₀) 0).1
  obtain ⟨V, evaluation_tuple_selector, pairwise_condition_2⟩ : ∃ V, poly_ring_galois_valuation_descent ξ V ∧ ∀ H, poly_ring_galois_valuation_descent ξ H → V ≤ H := ⟨sInf {H | poly_ring_galois_valuation_descent ξ H}, fun n a => le_csInf ⟨_, (eq (.refl _ _) ⊤ (4 * (N ^ 2 * t) + c * (ht (co L G₀) + 1)) (by positivity)
    fun a _ l => ⟨main_composite_vanishing_transfer _, (hq a).trans (add_le_add l le_rfl)⟩).1⟩ fun H j => j n a, fun H j => csInf_le ⟨0, n0⟩ j⟩
  have kernel_vanishes_on_range_complement := n0 V evaluation_tuple_selector
  have period_matrix_col0 : (w₁ : ℝ) ≤ c := Nat.cast_le.2 c1
  obtain ⟨u1, primrec_snd_unpair, witt_vector_generator_root_height_bounds_3_2⟩ := height_bound_triple_inequality C1 period_matrix_col0 kernel_vanishes_on_range_complement (hL V evaluation_tuple_selector)
  obtain ⟨U, hU⟩ : ∃ U : ℝ, U = 2 * c ^ 2 * (V + 1) := ⟨_, rfl⟩
  rw [← hU] at u1 primrec_snd_unpair witt_vector_generator_root_height_bounds_3_2
  have sum_is_type_fn : cost_structure k x S t U := ⟨t0, primrec_snd_unpair, hS, fun a => (hq a).trans (add_le_add le_rfl u1)⟩
  have bounded_height_and_index : (1 : ℝ) ≤ Z := Nat.one_le_cast.2 (by omega)
  have key : V ≤ Z ^ e₆ * (t + 1) := not_lt.1 fun h => by
    obtain ⟨ω, rfl⟩ : ∃ ω : ℝ, G * ω = V := ⟨V / G, mul_div_cancel₀ _ germ_at_zero.ne'⟩
    obtain ⟨box_power, box_scalar_multiple, card_le_two_pow_threshold, complex_expression_le_bound, bound_le_two_pow_threshold⟩ := sigma_tendsto_at_top (κ := κ) C1 (by exact_mod_cast main_result_104) form_preservation_diophantine height_bound_implications (Nat.one_le_cast.2 d1) t0 morphism_evaluation_at_points hU
      ((mul_le_mul_of_nonneg_right (le_self_pow₀ bounded_height_and_index (by omega)) (by linarith)).trans h.le)
    have h_omega_nonneg : 0 ≤ U / Z := div_nonneg (by linarith) (by linarith)
    obtain ⟨k₁, reduction_map_nonvanishing_coefficient, ceil_t_pow, fx, snd_equivariant_maps_and_constructible_functions_2⟩ := exponential_growth_bound_main k (U / Z) M.fd h_omega_nonneg
    obtain ⟨g, a1, -, a2⟩ := approximation_height_bound_main S t U sum_is_type_fn eval_composed_with_w_nonzero
    have fiber_over_set := a2 k₁ fun z hz f => fx z hz fun s coefficient_true_branch => f s (iso s (ker s Z S t U proper_subgroup_existence (by omega) sum_is_type_fn (h.le.trans witt_vector_generator_root_height_bounds_3_2) coefficient_true_branch))
    have hb : ∀ a, quadratic_limit_function (ht ∘ x) a ≤ ω → ht (g (x a)) ≤ κ * (G * ω) := fun a l =>
      ((a1 _).trans (add_le_add ((sum_is_type_fn.2.2.2 a).trans (add_le_add l le_rfl)) (mul_le_mul_of_nonneg_right period_matrix_col0 (by linarith)))).trans complex_expression_le_bound
    obtain ⟨F, f1, f2⟩ := (eq g k₁ _ (mul_nonneg κ.cast_nonneg kernel_vanishes_on_range_complement) fun a ha l => ⟨fiber_over_set a ha, hb a (l.trans card_le_two_pow_threshold)⟩).2
    obtain ⟨g', hg⟩ := diophantine_approximation_height_bound_3 g k₁ reduction_map_nonvanishing_coefficient F ω (by omega) f1 f2 (degree_2 (IntermediateField.finrank_le_of_le_right ceil_t_pow) hd h_omega_nonneg snd_equivariant_maps_and_constructible_functions_2 box_power)
      (fun b p hp => wd G le_rfl b p fun a ha => hp a ⟨fiber_over_set a ha.1, (mul_le_mul_of_nonneg_left ha.2 germ_at_zero.le).trans box_scalar_multiple⟩) hb
    exact bound_le_two_pow_threshold.not_ge (pairwise_condition_2 _ (eq g' ⊤ _ (div_nonneg kernel_vanishes_on_range_complement κ.cast_nonneg) fun a ha l => ⟨main_composite_vanishing_transfer _, hg a (fiber_over_set a ha) (l.trans card_le_two_pow_threshold)⟩).1)
  obtain ⟨f1, f2⟩ := small (d := d) C1 (by exact_mod_cast total_scale) (Nat.cast_le.2 (by omega)) (by omega) four_element_fin_vector t0 key fun l =>
    (main_theorem_16 (Z ^ (e₆ + 1)) S t U sum_is_type_fn (((add_le_add (Nat.cast_le.2 hd) hU.le).trans l).trans_eq (Nat.cast_pow _ _).symm) eval_composed_with_w_nonzero).trans_eq (by rw [Nat.cast_pow])
  have four_vector_interleave : (Z : ℝ) ^ (e₆ + 1) ^ 2 * t ≤ (2 * d) ^ W * t := mul_le_mul_of_nonneg_right (by exact_mod_cast power_p_minus_one_in_closure) t0
  exact ⟨f1.trans four_vector_interleave, fun n a => (evaluation_tuple_selector n a).trans (f2.trans four_vector_interleave)⟩
