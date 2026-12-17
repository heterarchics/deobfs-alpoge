import Proofs.analytic_matrix_cocycle
import Proofs.analytic_deformation_zeros
set_option autoImplicit false
noncomputable section
namespace good_triples_height.matrix_entry_bound_diophantine_approximation_bounds_7
open matrix_quadratic_form_bounds matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds Filter Topology MvPolynomial
open approximation_growth_bounds (growth_param_conditions iterated_power_tower_bounded_height_finiteness Le)
open good_triples_height.H (unit_conjugate)
variable {ι σ : Type}

theorem prime_exponent_existence [Fintype σ] (Q : Set (ℂ → ℂ)) (h : ∀ φ ∈ Q, AnalyticAt ℂ φ 0 ∧ φ 0 = 0 ∧ ∃ a ψ : σ → ℂ → ℂ,
    (∀ s, AnalyticAt ℂ (a s) 0 ∧ ψ s ∈ Q) ∧ ∀ᶠ t in 𝓝 (0 : ℂ), deriv φ t = ∑ s, a s t * ψ s t) :
    ∀ φ ∈ Q, ∀ᶠ t in 𝓝 (0 : ℂ), φ t = 0 := by
  have key : ∀ n : ℕ, ∀ φ ∈ Q, (n : ℕ∞) ≤ analyticOrderAt φ 0 := by
    intro n
    induction n with
    | zero => exact fun _ _ => bot_le
    | succ n ih =>
      intro φ hφ
      obtain ⟨h1, h2, a, ψ, h3, h4⟩ := h φ hφ
      have a1 := h1.analyticOrderAt_deriv_add_one
      simp only [h2, sub_zero] at a1
      rw [← a1, Nat.cast_succ]
      gcongr
      choose G g1 g2 using fun s => (natCast_le_analyticOrderAt (h _ (h3 s).2).1).1 (ih _ (h3 s).2)
      refine (natCast_le_analyticOrderAt h1.deriv).2 ⟨fun t => ∑ s, a s t * G s t,
        Finset.analyticAt_fun_sum _ fun s _ => (h3 s).1.mul (g1 s), ?_⟩
      filter_upwards [h4, eventually_all.2 g2] with t t1 t2
      simp only [t1, t2, smul_eq_mul, Finset.mul_sum, mul_left_comm]
  exact fun φ hφ => analyticOrderAt_eq_top.1 (ENat.eq_top_iff_forall_ge.2 fun n => key n φ hφ)

theorem chain_rule_multivariate_polynomial_height_bounds_and_homogenization [Fintype ι] {y : ℂ → ι → ℂ} {w : ι → ℂ} {t : ℂ} (h : HasDerivAt y w t) (f : MvPolynomial ι ℤ) :
    HasDerivAt (fun s => aeval (y s) f) (dvd_map (y t) w f) t := by
  induction f using MvPolynomial.induction_on with
  | C a => simp only [aeval_C, lambda_action_on_constant]; exact hasDerivAt_const _ _
  | add p q hp hq => simp only [map_add, frechet_deriv_add]; exact hp.add hq
  | mul_X p j hp =>
    simp only [map_mul, frechet_deriv_mul, aeval_X, derivation_sum_on_variable]
    exact (hp.fun_mul (hasDerivAt_pi.1 h j)).congr_deriv (by ring)
theorem analytic_at_ev [Fintype ι] {y : ℂ → ι → ℂ} (h : AnalyticAt ℂ y 0) (f : MvPolynomial ι ℤ) :
    AnalyticAt ℂ (fun s => aeval (y s) f) 0 := Complex.analyticAt_iff_eventually_differentiableAt.2
  ((Complex.analyticAt_iff_eventually_differentiableAt.1 h).mono fun _ a => (chain_rule_multivariate_polynomial_height_bounds_and_homogenization a.hasDerivAt f).differentiableAt)
theorem monotonicity_in_degree_parameter {F : Type} [Field F] {X X' Z : ℕ} {z : ι → F} {I : σ → ι} {P} (h : matrix_inverse_data X Z z I P) (l : X ≤ X') : matrix_inverse_data X' Z z I P :=
  ⟨h.ind, fun j => (h.sz j).mono l, h.root, h.sep, h.free⟩
theorem natural_number_inequality_height_bounds_and_homogenization {X : ℕ} (h : growth_param_conditions X) : X + X * X ≤ iterated_power_tower_bounded_height_finiteness 4 X := ((Le.le_of_le_R le_rfl).add ((Le.le_of_le_R (j := 2) le_rfl).mul (Le.le_of_le_R le_rfl))) h
theorem aeval_coe_field_extension [Fintype ι] {k : theta_series_lie_algebra.height_bounds_and_theta_series_approximation.vector_field_and_frame_conditions} (z : ι → k) (f : MvPolynomial ι ℤ) : aeval (unit_conjugate z) f = ((aeval z f : k) : ℂ) :=
  (derivative_ring_hom_compatibility (v := z) (algebraMap k ℂ) f).1.symm

theorem deformation_preserves_zeros_via_subvariety_existence (two_pow_le_ack_three : gaussian_sum_period_domain) (gen : adjoin_closure_property) : deformation_preserves_zeros_under_ode := by
  intro ι _ k X Y z 𝒟 c st sz tan y y0_in_domain_X hy f hf f_i_nonzero
  have image_of_X_in_quotient : X ≤ Y := (approximation_growth_bounds.iterate_extensive 4 X).trans st.le
  have right_gap_positive_part_langlands_T_sequence_bounds := st.tower_one_lower_bound.mono image_of_X_in_quotient
  obtain ⟨ρ, n, J, I, P, -, ch, -⟩ := lifting_decomposition (γ := Empty) st.lift_matrix_invariance (le_trans (by norm_num) st.tower_one_lower_bound)
    (image_of_X_in_quotient.trans (approximation_growth_bounds.iterate_extensive 40 Y)) Empty.elim
  obtain ⟨q, q_bracket_bound, pm_identity, ev_negation_identity, -⟩ := gen _ _ k (iterated_power_tower_bounded_height_finiteness 5 Y) _ z _ P (monotonicity_in_degree_parameter ch ((natural_number_inequality_height_bounds_and_homogenization st.tower_one_lower_bound).trans (st.le.trans (approximation_growth_bounds.iterate_extensive 5 Y))))
    (right_gap_positive_part_langlands_T_sequence_bounds.iterated_power_tower_bounded_height_finiteness 5) (st.card.trans (image_of_X_in_quotient.trans (approximation_growth_bounds.iterate_extensive 5 Y))) (by rw [approximation_growth_bounds.polynomial_ring_hom_composition]; exact approximation_growth_bounds.iterated_op_monotone (by norm_num) Y)
  replace ev_negation_identity := ev_negation_identity 𝒟 fun j => pm_identity _ (fun t r r1 r2 => ?_) (by
    rw [derivative_formal_composition]; exact tan _ (rank_preserved_under_injective_rename ((ch.sz j).mono (natural_number_inequality_height_bounds_and_homogenization st.tower_one_lower_bound)) _) (by rw [aeval_rename, ch.root]))
  · have def_delta_applied_term : AnalyticAt ℂ y 0 := Complex.analyticAt_iff_eventually_differentiableAt.2 (hy.mono fun _ a => a.differentiableAt)
    refine prime_exponent_existence (σ := Unit) ((fun f s => aeval (y s) f) '' q) ?_ _ ⟨f, pm_identity f (hf.mono (approximation_growth_bounds.iterate_extensive 5 Y)) f_i_nonzero, rfl⟩
    rintro _ ⟨f, hf, rfl⟩
    refine ⟨analytic_at_ev def_delta_applied_term f, by simp only [y0_in_domain_X, aeval_coe_field_extension, q_bracket_bound f hf, ZeroMemClass.coe_zero], fun _ _ => c, _,
      fun _ => ⟨analyticAt_const, _, ev_negation_identity f hf, rfl⟩, hy.mono fun t ht => ?_⟩
    rw [(chain_rule_multivariate_polynomial_height_bounds_and_homogenization ht f).deriv, Fintype.sum_unique]
    simp only [derivative_formal_composition]
    simp only [dvd_map, Finset.mul_sum, mul_assoc]
  rw [derivative_explicit_formula, map_sum]
  refine (norm_sum_le_of_le _ fun l _ => integer_matrix_properties.mul (sz l) ((two_pow_le_ack_three _ _ _ _ l).1
    (rank_preserved_under_injective_rename ((ch.sz j).mono ((natural_number_inequality_height_bounds_and_homogenization st.tower_one_lower_bound).trans st.le)) _)) t r r1 r2).trans ?_
  have a : ∀ j, Le j Y Y := fun _ => Le.le_of_le_R le_rfl
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
  refine mul_le_mul (le_trans ?_ (pow_le_pow_right₀ one_le_two (((a 4).add ((a 3).add ((a 2).add (a 2)))) right_gap_positive_part_langlands_T_sequence_bounds)))
    (pow_le_pow_right₀ r1 (((a 4).add (a 4)) right_gap_positive_part_langlands_T_sequence_bounds)) (pow_nonneg (zero_le_one.trans r1) _) (pow_nonneg zero_le_two _)
  rw [pow_add, pow_add, pow_add]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (st.card.trans image_of_X_in_quotient).trans Nat.lt_two_pow_self.le)
    (by clear * -; positivity)

theorem implicit_function_local_uniqueness_height_bounds_and_homogenization [Fintype σ] (c0 : good_uniformization_hypotheses.eigenvalue_bound_set) (P : MvPolynomial (Option σ) ℤ) (x : Option σ → ℂ) (h0 : aeval x P = 0)
    (h1 : aeval x (pderiv none P) ≠ 0) : ∃ η : (σ → ℂ) → ℂ, AnalyticAt ℂ η (x ∘ some) ∧ η (x ∘ some) = x none ∧
      (∀ᶠ w in 𝓝 (x ∘ some), aeval (fun o : Option σ => o.elim (η w) w) P = 0) ∧
      ∀ᶠ p in 𝓝 (x ∘ some, x none), aeval (fun o : Option σ => o.elim p.2 p.1) P = 0 → p.2 = η p.1 := by
  have e : ∀ (f : MvPolynomial (Option σ) ℤ) (x : Option σ → ℂ),
      good_uniformization_hypotheses.eval_mod_p ((U f).map (MvPolynomial.map (Int.castRingHom ℂ))) (x ∘ some) (x none) = aeval x f := fun f x => by
    rw [aeval_option_eq_eval2_U, good_uniformization_hypotheses.eval_mod_p, Polynomial.map_map, Polynomial.eval_map]
    congr 1
    exact ringHom_ext' (RingHom.ext_int _ _) fun i => by simp [adjoin_aeval_eq]
  obtain ⟨η, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := c0 σ ((U P).map (MvPolynomial.map (Int.castRingHom ℂ))) (x ∘ some) (x none) (by rwa [e])
    (by rwa [Polynomial.derivative_map, ← U_pderiv_none_eq_derivative, e])
  exact ⟨η, a1, a2, a3.mono fun w h => (e P _).symm.trans h, a_le_t_minus_invR_times_J_with_Q.mono fun p h h' => h ((e P _).trans h')⟩

theorem analytic_deformation_from_algebraic_subvariety (c0 : good_uniformization_hypotheses.eigenvalue_bound_set) (gen : adjoin_closure_property) : analytic_deformation_from_algebraic := by
  intro γ ν _ _ k X Y κ x st v boolean_component_weight
  have image_of_X_in_quotient : X ≤ Y := (approximation_growth_bounds.iterate_extensive 4 X).trans st.le
  have witt_trunc_lift := (natural_number_inequality_height_bounds_and_homogenization st.tower_one_lower_bound).trans st.le
  obtain ⟨ρ, n, J, I₀, P, Q, ch, int_to_rat_coe⟩ := lifting_decomposition st.lift_matrix_invariance (le_trans (by norm_num) st.tower_one_lower_bound) (image_of_X_in_quotient.trans (approximation_growth_bounds.iterate_extensive 40 Y))
    (Sum.inl : γ → γ ⊕ ν)
  obtain ⟨q, q_bracket_bound, pm_identity, -, four_arg_typed_product⟩ := gen _ _ k Y _ _ _ P (monotonicity_in_degree_parameter ch witt_trunc_lift) (st.tower_one_lower_bound.mono image_of_X_in_quotient) (st.card.trans image_of_X_in_quotient)
    (approximation_growth_bounds.iterated_op_monotone (by norm_num) Y)
  rw [membership_via_inclusion] at boolean_component_weight
  obtain ⟨z, hz⟩ : ∃ z, z = Sum.elim κ x := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = Sum.elim (0 : γ → k) v := ⟨_, rfl⟩
  obtain ⟨I, hI⟩ : ∃ I, I = Sum.elim J (Sum.inl ∘ I₀) := ⟨_, rfl⟩
  rw [← hz] at ch int_to_rat_coe q_bracket_bound pm_identity boolean_component_weight
  rw [← hw] at boolean_component_weight
  rw [← hI] at ch four_arg_typed_product
  have theta_nonzero_on_X : ∀ {a : k}, a ≠ 0 → (a : ℂ) ≠ 0 := fun h e => h (ZeroMemClass.coe_eq_zero.1 e)
  choose η e1 e2 g_inverse_lipschitz _ using fun j => implicit_function_local_uniqueness_height_bounds_and_homogenization c0 (P j) (unit_conjugate (z ∘ option_elim_extend I j)) (by rw [aeval_coe_field_extension, ch.root, ZeroMemClass.coe_zero])
    (by rw [aeval_coe_field_extension]; exact theta_nonzero_on_X (ch.sep j))
  let l : ℂ → Fin ρ ⊕ Fin n → ℂ := fun t s => z (I s) + t * w (I s)
  have p_adic_prime_nonzero : l 0 = fun s => (z (I s) : ℂ) := funext fun s => by simp [l]
  have la : AnalyticAt ℂ l 0 := analyticAt_pi_iff.2 fun s => analyticAt_const.add (analyticAt_id.mul analyticAt_const)
  have lt : Tendsto l (𝓝 0) (𝓝 fun s => (z (I s) : ℂ)) := p_adic_prime_nonzero ▸ la.continuousAt.tendsto
  obtain ⟨y, hy⟩ : ∃ y : ℂ → γ ⊕ ν → ℂ, ∀ t j, y t j = η j (l t) := ⟨_, fun _ _ => rfl⟩
  have def_delta_applied_term : AnalyticAt ℂ y 0 := analyticAt_pi_iff.2 fun j => by
    simp only [hy]; exact (e1 j).comp_of_eq la p_adic_prime_nonzero
  have y0_in_domain_X : y 0 = unit_conjugate z := funext fun j => by rw [hy, p_adic_prime_nonzero]; exact e2 j
  have r1 : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ j, aeval (fun o : Option (Fin ρ ⊕ Fin n) => o.elim (y t j) (l t)) (P j) = 0 :=
    eventually_all.2 fun j => by
      simp only [hy]; exact lt.eventually (g_inverse_lipschitz j)
  have r2 : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ s, y t (I s) = l t s := r1.mono fun t h s => by
    simpa [ch.free, sub_eq_zero] using h (I s)
  have minimum_exponential_sum_implies_zero_derivative : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ j, aeval (y t) (rename (option_elim_extend I j) (P j)) = 0 := (r1.and r2).mono fun t h j => by
    rw [aeval_rename, ← h.1 j]
    congr 2
    funext o
    cases o
    exacts [rfl, h.2 _]
  have pa : ∀ j, AnalyticAt ℂ (fun t => aeval (y t ∘ option_elim_extend I j) (pderiv none (P j))) 0 := fun j => by
    simpa only [aeval_rename] using analytic_at_ev def_delta_applied_term (rename (option_elim_extend I j) (pderiv none (P j)))
  have p0 : ∀ j, aeval (y 0 ∘ option_elim_extend I j) (pderiv none (P j)) ≠ 0 := fun j => by
    rw [y0_in_domain_X]; exact (aeval_coe_field_extension (z ∘ option_elim_extend I j) _).trans_ne (theta_nonzero_on_X (ch.sep j))
  have fin24_to_fin4_integer_table := eventually_all.2 fun j => (pa j).continuousAt.eventually_ne (p0 j)
  have unique_solution_bound : ∀ (a u : γ ⊕ ν → ℂ) j, aeval (a ∘ option_elim_extend I j) (pderiv none (P j)) ≠ 0 → dvd_map a u (rename (option_elim_extend I j) (P j)) = 0 →
      u j = ∑ s, u (I s) * construct_H_from_e a I P s j := fun a u j h1 h2 => by
    rw [rename_shift_derivative_formula] at h2
    simp only [construct_H_from_e, ← mul_div_assoc, ← Finset.sum_div, mul_neg, Finset.sum_neg_distrib]
    exact eq_div_of_mul_eq h1 (eq_neg_of_add_eq_zero_left h2)
  have etale_lifting_2 : ∀ᶠ t in 𝓝 (0 : ℂ), HasDerivAt y (fun j => ∑ s, w (I s) * construct_H_from_e (y t) I P s j) t := by
    filter_upwards [Complex.analyticAt_iff_eventually_differentiableAt.1 def_delta_applied_term, r2.eventually_nhds, minimum_exponential_sum_implies_zero_derivative.eventually_nhds, fin24_to_fin4_integer_table]
      with t t1 t2 sum_bounded_by_next_growth opaque_implication_3
    obtain ⟨u, hu⟩ : ∃ u, HasDerivAt y u t := ⟨_, t1.hasDerivAt⟩
    have a1 : ∀ s, u (I s) = w (I s) := fun s => by
      have a2 : HasDerivAt (fun t => l t s) (w (I s)) t := (hasDerivAt_mul_const (w (I s) : ℂ)).const_add (z (I s) : ℂ)
      have a3 : (fun t => y t (I s)) =ᶠ[𝓝 t] fun t => l t s := t2.mono fun _ h => h s
      exact (hasDerivAt_pi.1 hu (I s)).unique (a2.congr_of_eventuallyEq a3)
    refine hu.congr_deriv (funext fun j => ?_)
    have a_le_t_minus_invR_times_J_with_Q : (fun t => aeval (y t) (rename (option_elim_extend I j) (P j))) =ᶠ[𝓝 t] fun _ => 0 := sum_bounded_by_next_growth.mono fun _ h => h j
    simpa only [a1] using unique_solution_bound _ u j (opaque_implication_3 j) ((chain_rule_multivariate_polynomial_height_bounds_and_homogenization hu _).unique ((hasDerivAt_const t 0).congr_of_eventuallyEq a_le_t_minus_invR_times_J_with_Q))
  have invariant_poly_extension : ∀ f, theta_function_properties_trace_identities_and_valuation_bounds Y f → aeval z f = 0 → ∀ᶠ t in 𝓝 (0 : ℂ), aeval (y t) f = 0 := fun f s f_i_nonzero => by
    refine prime_exponent_existence (σ := Fin ρ ⊕ Fin n) ((fun f s => aeval (y s) f) '' q) ?_ _ ⟨f, pm_identity f s f_i_nonzero, rfl⟩
    rintro _ ⟨f, hf, rfl⟩
    choose f' g1 g2 using fun s => four_arg_typed_product s f hf
    refine ⟨analytic_at_ev def_delta_applied_term f, by simp only [y0_in_domain_X, aeval_coe_field_extension, q_bracket_bound f hf, ZeroMemClass.coe_zero],
      fun s t => w (I s) * (∏ j, aeval (y t ∘ option_elim_extend I j) (pderiv none (P j)))⁻¹, _, fun s => ⟨analyticAt_const.mul
        ((Finset.analyticAt_fun_prod _ fun j _ => pa j).inv (Finset.prod_ne_zero_iff.2 fun j _ => p0 j)), _, g1 s, rfl⟩,
      (etale_lifting_2.and fin24_to_fin4_integer_table).mono fun t ht => ?_⟩
    simp only [(chain_rule_multivariate_polynomial_height_bounds_and_homogenization ht.1 f).deriv, fun s => g2 s ℂ (y t) ht.2, mul_assoc,
      inv_mul_cancel_left₀ (Finset.prod_ne_zero_iff.2 fun j _ => ht.2 j)]
    simp only [dvd_map, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  have valuation_growth_bound : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ c, y t (.inl c) = κ c := eventually_all.2 fun c => by
    obtain ⟨θ, -, a2, -, a_le_t_minus_invR_times_J_with_Q⟩ := implicit_function_local_uniqueness_height_bounds_and_homogenization c0 (Q c) (unit_conjugate ((z ∘ Sum.inl) ∘ option_elim_extend I₀ c))
      (by rw [aeval_coe_field_extension, int_to_rat_coe.root, ZeroMemClass.coe_zero]) (by rw [aeval_coe_field_extension]; exact theta_nonzero_on_X (int_to_rat_coe.sep c))
    have ackermann_bound_by_A : Tendsto (fun t => y t (.inl c)) (𝓝 0) (𝓝 (y 0 (.inl c))) :=
      (analyticAt_pi_iff.1 def_delta_applied_term (.inl c)).continuousAt.tendsto
    rw [y0_in_domain_X] at ackermann_bound_by_A
    filter_upwards [(tendsto_const_nhds.prodMk_nhds ackermann_bound_by_A).eventually a_le_t_minus_invR_times_J_with_Q, r2, invariant_poly_extension (rename (Sum.inl ∘ option_elim_extend I₀ c) (Q c))
      (rank_preserved_under_injective_rename ((int_to_rat_coe.sz c).mono witt_trunc_lift) _) (by rw [aeval_rename]; exact int_to_rat_coe.root c)] with t t1 t2 sum_bounded_by_next_growth
    refine (t1 ?_).trans (a2.trans (by rw [hz]; rfl))
    rw [← sum_bounded_by_next_growth, aeval_rename]
    congr 2
    funext o
    cases o with
    | none => rfl
    | some s =>
      have := t2 (.inr s)
      simp only [l, hI, hw, Sum.elim_inr, Function.comp_apply, Sum.elim_inl, Pi.zero_apply, ZeroMemClass.coe_zero,
        mul_zero, add_zero] at this
      exact this.symm
  refine ⟨fun t i => y t (.inr i), analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.1 def_delta_applied_term _,
    funext fun i => by simp only [y0_in_domain_X, hz]; rfl, hasDerivAt_pi.2 fun i => (hasDerivAt_pi.1 etale_lifting_2.self_of_nhds _).congr_deriv ?_,
    fun f s f_i_nonzero => ?_⟩
  · refine (unique_solution_bound (y 0) (unit_conjugate w) _ (p0 _) ?_).symm.trans (by rw [hw]; rfl)
    rw [y0_in_domain_X]
    refine (derivative_ring_hom_compatibility (algebraMap k ℂ) _).2.symm.trans ?_
    rw [boolean_component_weight _ (rank_preserved_under_injective_rename ((ch.sz _).mono (natural_number_inequality_height_bounds_and_homogenization st.tower_one_lower_bound)) _) (by rw [aeval_rename, ch.root]), map_zero]
  · rw [show Sum.elim (unit_conjugate κ) (unit_conjugate x) = unit_conjugate z from funext (by rw [hz]; rintro (_ | _) <;> rfl), aeval_coe_field_extension] at f_i_nonzero
    filter_upwards [invariant_poly_extension f s (ZeroMemClass.coe_eq_zero.1 f_i_nonzero), valuation_growth_bound] with t t1 t2
    rw [← t1]
    congr 2
    funext j
    rcases j with c | i
    exacts [(t2 c).symm, rfl]

end good_triples_height.matrix_entry_bound_diophantine_approximation_bounds_7
