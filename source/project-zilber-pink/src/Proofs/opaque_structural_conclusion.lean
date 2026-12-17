import Proofs.valuation_ring_homomorphism
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.valuation_frobenius_approximation.galois_descent_valuation
open MvPowerSeries almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.derivations_valuations_frobenius almost_complex_lattice_automorphic.cell_lifting_data.T
open almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift hiding X ext

theorem full_step (ge : adjoin_closure_property) (coefficient_true_branch : quadratic_form_bound_under_symplectic_action_matrix_determinant_diophantine_approximation) (block_extract_lower_right : rank_preserving_integrality) (nat_log_eval : good_point_characterization_derivations_valuations_frobenius) : main_implication_statement_valuation_frobenius_approximation := by
  intro T m V p G Δ x I τ K k H
  have key : ∀ F ∈ m.A V ⊤, divisibility_at_point V Δ x F → ∀ η ∈ Δ, ∀ t : ℂˣ, V.valuation t.1 = 1 → ∀ τ', bounded_spectrum_degree m V (t • η • x) I τ' →
      ∀ b, V.valuation (coeff (.single b 1) (τ' F)) < 1 := fun F a h η u t v τ' k' b => by
    have v' : V.valuation t⁻¹.1 = 1 := by rw [Units.val_inv_eq_inv_val, map_inv₀, v, inv_one]
    obtain ⟨σ, s1, s2⟩ := eval2_U_j_scaling k'.2.2.1
    rw [← graded_map_eval_one F, Polynomial.eval_eq_sum_range, map_sum, map_sum]
    refine V.valuation.map_sum_lt one_ne_zero fun j _ => ?_
    have h' : divisibility_at_point V Δ x ((T.indicator_nnreal_module_map_teichmuller F).coeff j) := fun g o s r => by
      have := of_finite_family (V := V) (P := (T.indicator_nnreal_module_map_teichmuller F).map (T.ev (s • g • x) : T.R →+* ℂ)) (fun j => by
        rw [Polynomial.coeff_map]; exact m.ev_preserves_valuation_on_integral_closure (jet_universe_contains_special_set K k.1 o r).1 _ (m.integral_element_coeffs_in_integral_closure a j)) (fun s' r' => by
        rw [Polynomial.eval_map, graded_map_eval_spec, ← mul_smul]; exact h g o _ (by rw [Units.val_mul, map_mul, r, r', one_mul])) j
      rwa [Polynomial.coeff_map] at this
    have := (map_submodule_by_linear block_extract_lower_right G k (σ.comp (T.ρ η : T.R →ₐ[algebraic_closure_Q_in_C] T.R)) (fun f => (s1 _).trans (T.evaluation_invariant_under_group_action_kth_power_subalgebra_galois_action ..)) (fun b => (s2 1 _ (rho_invariant (m.integer_matrix_one _))).symm ▸
      (mem_coeffs_in_subring_iff (S := V.toSubring)).1 (mul_mem (mem_coeffs_in_subring_iff.2 ((K η u).2 _ _ _ k' _)) (constant_in_coeffs_in_subring (pow_mem ((V.valuation_le_one_iff _).1 v'.le) _))))
      _).2 (H j _ (((K _ (inv_mem u)).1.1 _).2 (m.integral_closure_top_le_B bot_le (m.integral_element_coeffs_in_integral_closure a j))) (rho_invariant (graded_map_coeff_is_graded F j)) (fun y I τ c =>
        algebra_map_preserves (τ.comp (T.ρ η⁻¹ : T.R →ₐ[algebraic_closure_Q_in_C] T.R)) ((K _ (inv_mem u)).2 y I τ c) (m.integral_element_coeffs_in_integral_closure a j)) (rho_action_preserves_property h' (inv_mem u))) b
    change V.valuation (coeff _ (σ (T.ρ η _))) < 1 at this
    rwa [rho_inv, s2 j _ (graded_map_coeff_is_graded F j), coeff_mul_C, map_mul, map_pow, v', one_pow, mul_one, ← mul_one ((T.indicator_nnreal_module_map_teichmuller F).coeff j),
      ← one_pow j (M := T.R)] at this
  obtain ⟨c, hc, u⟩ := k.2.1
  obtain ⟨Θ, hΘ⟩ := coefficient_true_branch T m V p G c hc I fun e => by simp [e] at u
  let S := {s : Δ × ℂˣ // V.valuation s.2.1 = 1 ∧ V.valuation (T.ev (s.2 • s.1.1 • x) (h_lift_zmod m c I)) = 1}
  choose P p1 p2 two_pow_le_ack_three using fun s : S => exists_commute (jet_universe_contains_special_set K k.1 s.1.1.2 s.2.1)
  obtain ⟨L, _, χ, c1, c2⟩ := finite_index_covering_point G.1 (fun b => one_point_measure_def m V (I b)) (I := ⨅ s, P s) (Ideal.mem_iInf.2 fun s => (two_pow_le_ack_three s _).2 (by
      obtain ⟨_, _, _, _, -, g⟩ := G
      simpa using g.div_p_in_V.1))
    (ne_top_of_le_ne_top (p1 ⟨(1, 1), by simp, by simpa using u⟩).ne_top (iInf_le _ _))
    (fun a h => Ideal.mem_iInf.2 fun s => (p1 s).mem_of_pow_mem _ (Ideal.mem_iInf.1 h s)) fun i Q h => Ideal.mem_iInf.2 fun s => by
      obtain ⟨τ', t, -⟩ := hΘ.ev (s.1.2 • s.1.1.1 • x) fun e => by simpa [e] using s.2.2
      have k' : bounded_spectrum_degree m V _ I τ' := ⟨jet_universe_contains_special_set K k.1 s.1.1.2 s.2.1, ⟨c, hc, s.2.2⟩, t⟩
      have := key _ (mul_mem (in_A_V_top G c I) (MvPolynomial.aeval (fun b => one_point_measure_def m V (I b)) Q).2) (fun g o s r => by
        have a := m.ev_preserves_valuation_on_integral_closure (jet_universe_contains_special_set K k.1 o r).1 _ (in_A_V_top G c I)
        rw [map_mul]
        by_cases e : V.valuation (T.ev (s • g • x) (h_lift_zmod m c I)) < 1
        · exact valuation_mul_lt_one_polynomial_eval_valuation_reduction V e (m.ev_preserves_valuation_on_integral_closure (jet_universe_contains_special_set K k.1 o r).1 _ (Subtype.prop _))
        · exact valuation_mul_lt_one_of_mem_galois_descent_valuation V a ((two_pow_le_ack_three ⟨(⟨g, o⟩, s), r, (unit_mul_mem_iff V a).2 e⟩ _).1 (Ideal.mem_iInf.1 h _))) _ s.1.1.2 _ s.2.1 τ' k' i
      rw [map_mul, ad_exponential_additive, t.1, t.1] at this
      have := V.valuation.map_sub_lt this (valuation_mul_lt_one_of_mem_galois_descent_valuation V (((nat_log_eval T m V p G _).2 I τ' k' ⟨_, in_A_V_top G c I⟩).1 (.single i 1))
        ((two_pow_le_ack_three s _).1 (Ideal.mem_iInf.1 h s)))
      rw [add_sub_cancel_right, map_mul, s.2.2, one_mul] at this
      refine (two_pow_le_ack_three s _).2 ((congrArg _ ?_).trans_lt this)
      rw [← t.1]
      exact (single_variable_coefficient_aeval_derivative ((τ' : T.R →+* analytic_path_structure T ℂ).comp (m.A V ⊤).subtype) (y := fun b => one_point_measure_def m V (I b)) t.2 i Q).symm
  exact fun a h => ge T m V p G L χ _ I (fun _ => rfl) (fun a h => c1 a (le_iInf p2 h)) c2 a
    (c1 a (Ideal.mem_iInf.2 fun s => (two_pow_le_ack_three s _).2 (h _ s.1.1.2 _ s.2.1)))

end almost_complex_lattice_automorphic.valuation_frobenius_approximation.galois_descent_valuation
