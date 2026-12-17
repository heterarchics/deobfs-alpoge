import Proofs.power_series_coefficients
set_option autoImplicit false
set_option pp.maxSteps 9
noncomputable section
namespace almost_complex_lattice_automorphic.valuation_frobenius_approximation.general_block_matrix
open Matrix MvPowerSeries almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift almost_complex_lattice_automorphic.derivations_valuations_frobenius
variable {T : structure_equiv_lift} {m : T.main_structure_graded_algebra_evaluation_complex} {V : ValuationSubring ℂ} {p : ℕ} {x : T.X} {I : separating_model_data m} {τ : root_system_parameters T}

theorem power_coefficient_single_formula {σ : Type} (b : σ) (F : MvPowerSeries σ ℂ) (n : ℕ) : coeff (.single b 1) (F ^ (n + 1)) =
    (n + 1 : ℕ) * constantCoeff F ^ n * coeff (.single b 1) F := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, coordinate_in_W_one, ih, map_pow]; push_cast; ring
theorem opaque_triple_implication_result (diag_weight_shift : axiom_set_for_main_theorem) (coefficient_integrality_and_semilinear_holds : coefficient_integrality_and_semilinear) (ptr : approximation_with_valuation_bound_valuation_frobenius_approximation) : matrix_valuation_comparison := by
  intro T m V p G s g Φ x I τ A π s' θ Θ σ commutator_x mp x1 dt o le pair_relation_preserves_integrality pi pb fx int_seq_to_bounded_denom scale_integer_matrix sum_x_coords hσ b
  obtain ⟨c, submonoid_element_is_nonsingular⟩ := commutator_x.is_rat_of
  obtain ⟨lt, pi_ne_zero_3, h_valuation_lt_one⟩ := valuation_conditions_from_pi_pow G pi
  have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 G.1.ne_zero
  have countable_alg_closed := (coefficient_integrality_and_semilinear_holds T m V p G x I τ c).1 submonoid_element_is_nonsingular
  have vector_x : ∀ i, m.z i ∈ T.span_implies m.Γ := fun i => (m.full _).2 (Algebra.subset_adjoin ⟨i, rfl⟩)
  obtain ⟨ω, hω⟩ : ∃ ω, ω = σ π / π := ⟨_, rfl⟩
  have tree_node_val : ω ∈ V := (root_of_unity_in_k V G.1.one_lt (by
    rw [← mul_pow_sub_one G.1.ne_zero, hω, div_pow, ← map_pow, pi, map_neg, map_natCast, div_self (neg_ne_zero.2 p0), mul_one])).1
  have h_pi_mem_closure : π ∈ algebraic_closure_Q_in_C := mem_algebraicClosure_iff.2 (.of_pow (Nat.sub_pos_of_lt G.1.one_lt) (pi ▸ (isAlgebraic_nat p).neg))
  rw [← hω]
  refine valuation_linear_dependence_frobenius V G.1 lt _ (fun b d => ⟨?_, mul_mem (inv_mem (natCast_mem _ p)) (sub_mem (countable_alg_closed _ _) (mul_mem (submonoid_element_is_nonsingular _) (countable_alg_closed _ _)))⟩) dt _
    (fun d => sub_mem (sub_mem (int_seq_to_bounded_denom _ _) (mul_mem (c.1.1 _) (int_seq_to_bounded_denom _ _))) (ite_mem.2 ⟨fun _ => tree_node_val, fun _ => zero_mem _⟩)) fun S hS => ?_
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero G.1.ne_zero
    have m0 := mp (I b.succ) (I 0) 0
    have m1 := mp (I b.succ) (I 0) (.single d.succ 1)
    simp only [coeff_zero_eq_constantCoeff_apply, map_sub, map_mul, map_pow, coordinate_in_W_one, power_coefficient_single_formula, c.2.2.1, commutator_x.pb.1 x, commutator_x.pb.2, x1,
      coeff_single_one_of_z_image c _ 0, if_neg (Fin.succ_ne_zero d)] at m0 m1
    refine Set.mem_of_eq_of_mem ?_ (sub_mem (add_mem m1 (mul_mem (pow_mem (c.1.1 (I b.succ)) n) (pair_relation_preserves_integrality _ (z_in_gamma_invariant (le.trans inf_le_left)
      (one_point_measure_def m V (I b.succ)).2) (.single d.succ 1)))) (mul_mem m0 ((commutator_x.fr (I 0)).1 (.single d.succ 1))))
    simp only [Matrix.smul_apply, smul_eq_mul, good_dim, of_apply, one_point_measure_def]
    field_simp
    ring
  obtain ⟨y, ⟨a, ha, t, e⟩, ry, modular_form_norm_estimates⟩ := ptr T m V p G s g Φ x I τ A π S commutator_x mp x1 dt o (le.trans inf_le_left) pair_relation_preserves_integrality pi hS
  obtain ⟨t', ht⟩ := hσ a ha
  rw [← e, T.mapped_G_satisfies_condition, inv_smul_smul, T.mapped_G_satisfies_condition] at ht
  obtain ⟨u, hu⟩ : ∃ u : T.R → ℂ, ∀ f, u f = (T.ev y f - T.ev x f) / π := ⟨_, fun _ => rfl⟩
  simp only [← hu] at modular_form_norm_estimates
  have h_scaled_construction : ∀ f ∈ T.span_implies A, lifting_data_pade_approximation_main V (τ f) → u f ∈ V := fun f h i => sub_add_cancel (u f) _ ▸ add_mem (mem_V_of_valuation_lt_one (modular_form_norm_estimates f h i))
    (sum_mem fun d _ => mul_mem (i _) (hS d).1)
  have integer_matrix_one : ∀ i, m.z i ∈ T.span_implies A := fun i a k => vector_x i a (le k).1
  have total_scale : ∀ i, lifting_data_pade_approximation_main V (τ (m.z i)) := fun i => pair_relation_preserves_integrality _ (z_in_gamma_invariant (le.trans inf_le_left) (one_point_measure_def m V i).2)
  have power_p_minus_one_in_closure : ∀ i, Θ (m.z i) ∈ T.span_implies A := fun i a k => fixes_f_under_conj diag_weight_shift pb (vector_x i _ (le k).2)
  have trace_zero_sl2_subalgebra : ∀ i, V.valuation (σ (u (m.z i)) - u (m.z i)) < 1 := fun i => by
    simpa only [pow_one] using scale_integer_matrix _ (h_scaled_construction _ (integer_matrix_one i) (total_scale i)) (mem_algebraicClosure_iff.1 (hu _ ▸ div_mem (sub_mem (ry i) (submonoid_element_is_nonsingular i)) h_pi_mem_closure))
  have sV : ∀ i, σ (u (m.z i)) ∈ V := fun i => sub_add_cancel (σ (u (m.z i))) _ ▸ add_mem (mem_V_of_valuation_lt_one (trace_zero_sl2_subalgebra i)) (h_scaled_construction _ (integer_matrix_one i) (total_scale i))
  have embed_torsion_mem := fun i => h_scaled_construction _ (power_p_minus_one_in_closure i) (int_seq_to_bounded_denom i)
  have matrix_right_inverse : ∀ i, σ t.1 * (T.ev x (m.z i) + ω * π * σ (u (m.z i))) * s'.1 = t' * t.1 * (T.ev x (m.z i) + π * u (Θ (m.z i))) := fun i => by
    have a1 : T.ev (t • y) (m.z i) = _ := m.integer_matrix_one i t y
    have a2 : T.ev (t • θ • y) (m.z i) = _ := m.integer_matrix_one i t _
    have a3 : T.ev (s' • θ • y) (m.z i) = _ := m.integer_matrix_one i s' _
    have := ht i
    rw [a1, a2, map_mul, pow_one] at this
    rw [hω, div_mul_cancel₀ _ pi_ne_zero_3, ← map_mul, hu, hu, mul_div_cancel₀ _ pi_ne_zero_3, mul_div_cancel₀ _ pi_ne_zero_3, map_sub, sum_x_coords, pb x, fx,
      add_sub_cancel, add_sub_cancel, this, pb, a3]
    ring
  have matrix_left_inverse := matrix_right_inverse (I 0)
  have unit_shift_lemma := matrix_right_inverse (I b.succ)
  have e0 := modular_form_norm_estimates _ (integer_matrix_one (I 0)) (total_scale _)
  have prime_bound := modular_form_norm_estimates _ (integer_matrix_one (I b.succ)) (total_scale _)
  simp only [coeff_single_one_of_z_image c, Fin.succ_ne_zero, Fin.succ_inj, if_false, ite_mul, one_mul, zero_mul, Finset.sum_const_zero, sub_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true] at e0 prime_bound
  have binomial_transform_element := c.1.1 (I b.succ)
  refine Eq.trans_lt (congrArg _ ?_) (V.valuation.map_add_lt (V.valuation.map_sub_lt (V.valuation.map_add_lt (V.valuation.map_sub_lt
    (strong_pred_mul_left (modular_form_norm_estimates _ (power_p_minus_one_in_closure (I 0)) (int_seq_to_bounded_denom _)) binomial_transform_element) (modular_form_norm_estimates _ (power_p_minus_one_in_closure (I b.succ)) (int_seq_to_bounded_denom _))) (strong_pred_mul_left (V.valuation.map_add_lt (trace_zero_sl2_subalgebra (I b.succ)) prime_bound) tree_node_val))
    (strong_pred_mul_left (V.valuation.map_add_lt (trace_zero_sl2_subalgebra (I 0)) e0) (mul_mem binomial_transform_element tree_node_val))) (strong_pred_mul_left h_valuation_lt_one (mul_mem tree_node_val (sub_mem
      (mul_mem (sV (I b.succ)) (embed_torsion_mem (I 0))) (mul_mem (sV (I 0)) (embed_torsion_mem (I b.succ)))))))
  simp only [dotProduct, good_dim, of_apply, sub_mul _ _ (S _), Finset.sum_sub_distrib, mul_assoc (T.ev x _), ← Finset.mul_sum, ite_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero ((map_ne_zero σ).2 t.ne_zero) s'.ne_zero) pi_ne_zero_3) ?_
  rw [x1] at matrix_left_inverse
  linear_combination (T.ev x (m.z (I b.succ)) + π * u (Θ (m.z (I b.succ)))) * matrix_left_inverse - (1 + π * u (Θ (m.z (I 0)))) * unit_shift_lemma

end almost_complex_lattice_automorphic.valuation_frobenius_approximation.general_block_matrix
