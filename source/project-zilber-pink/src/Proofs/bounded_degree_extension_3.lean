import Proofs.intertwining_semiconjugacy

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.integer_matrix_properties
open Matrix lie_adjoint_and_bilinear_forms Polynomial
open matrix_quadratic_form_bounds (matrix_over triplet_structure fin_g_coproduct cast_to_complex neg_j_times_tau symm_implies)
variable {D : data_bundle_almost_complex_lattice_automorphic} {g : ℕ} {y : vec_2 D.n ℝ} {U : nat_le_mul_class D.n} {ρ : vec_2 D.n ℚ →ₗ[ℚ] matrix_over g ℚ} {τ : triplet_structure g} {i : matrix_over g ℚ}
  {c c₁ c₂ c₃ : compatible_data y U ρ i}

theorem from_many_hypotheses (l1 : matrix_quadratic_form_bounds.inverse_sq_list) (choice_q_H_pi_bound : matrix_quadratic_form_bounds.symplectic_action_axiom) (red : matrix_quadratic_form_bounds.self_referential_property) (s1 : matrix_quadratic_form_bounds.zero_block_matrix) (cancellation_mod_three : matrix_quadratic_form_bounds.sl2_triple_structure_matrix_determinant_diophantine_approximation) (existence_bound_nat_param : matrix_quadratic_form_bounds.group_element_matrix_bound) (iterated_ack_right_bound : matrix_quadratic_form_bounds.ring_hom_row_transfer) (base : matrix_quadratic_form_bounds.divisibility_base_property)
    (a1 : matrix_quadratic_form_bounds.self_referential_minimal_divisor) (fourier_transform_sum_b_identity : matrix_quadratic_form_bounds.gaussian_sum_period_domain.standard_and_rational_evaluation) (c2 : bilinear_form_shift_operator.connected_component_subgroup) (f1 : bilinear_form_shift_operator.solve_linear_system) (component_x : opaque_prop_composite_with_structural_conditions) (r1 : uniform_algebraic_conditions) (double_submodule_via_product : def_radius_doubling) (shifted_finsupp_construction : def_existence_of_refined_params) (gp : gl_n_over_l) (is : def_conjecture_hypothesis_coercions_4)
    (bp : bounded_finite_fiber_structure) (S : zeta_measure_structure) (matrix_conjugate : isogeny_relation_ideal S) : bounded_degree_extension_property_lie_adjoint_and_bilinear_forms S := fun D g => by
  classical
  obtain ⟨m, shifted_finsupp_construction⟩ := shifted_finsupp_construction D g
  dsimp only at shifted_finsupp_construction
  generalize 4 * Fintype.card (fin_g_coproduct g) = G at shifted_finsupp_construction
  obtain ⟨a, gp⟩ := gp D G
  obtain ⟨b, is⟩ := is D G
  obtain ⟨c, bp⟩ := bp D G
  obtain ⟨d, matrix_conjugate⟩ := matrix_conjugate D G
  obtain ⟨e, matrix_entry_bound_conjTranspose⟩ := floor_log_theta_inverse_over_f l1 choice_q_H_pi_bound red s1 cancellation_mod_three existence_bound_nat_param iterated_ack_right_bound G
  obtain ⟨f, fl⟩ := galois_field_degree_bound l1 choice_q_H_pi_bound base a1 fourier_transform_sum_b_identity c2 f1 G
  obtain ⟨C, hC⟩ : ∃ C, C = f * d * b * (c + 1) ^ (a.factorial * m).primeFactors.card * (2 * c.factorial) ^ e := ⟨_, rfl⟩
  refine ⟨G + m + (c + 1) + (e + C), fun y k U N ρ τ i r hk un cr bounded_of_succ => ?_⟩
  have m0 : 0 < m := let ⟨_, _, _, h, _⟩ := shifted_finsupp_construction y U ρ τ i un 1 one_pos; h.pos
  have M0 := mul_pos (mul_pos a.factorial_pos m0) bounded_of_succ.1
  obtain ⟨ρ, τ, i, h, h_coord_valuation⟩ := shifted_finsupp_construction y U ρ τ i un _ M0
  have z := (r1 D G).choose_spec y U ρ τ i h.un
  obtain ⟨k₁, matrix_right_inverse, matrix_left_inverse, unit_shift_lemma, matrix_conjugate⟩ := matrix_conjugate y U ρ τ i h.un k hk
  obtain ⟨F, hF⟩ := is y U ρ τ i h.un
  choose F' hF' using fun l : (a.factorial * m * N).primeFactors =>
    (@bp y U ρ τ i m _ h l ⟨Nat.prime_of_mem_primeFactors l.2⟩ (Nat.dvd_of_mem_primeFactors l.2)).1
  obtain ⟨q, q_bracket_bound, pm_identity⟩ := Nat.exists_infinite_primes (a.factorial * m * N + 1)
  have := Fact.mk pm_identity
  obtain ⟨T, t1, t2⟩ := finsupp_of_tuple (fun _ => True) (fun x v => (F x, fun l => F' l x) = v) (fun x t => ∃ γ : matrix_quadratic_form_bounds.multiplicative_submultiplicative G, matrix_quadratic_form_bounds.multiplicative_action_instance γ.1 x.τ = t)
    (P := fun _ => True) ⟨.univ, le_rfl, fun v _ => Finset.mem_univ v⟩ (fun x _ => ⟨_, trivial, rfl⟩) fun c₁ _ _ p =>
      (matrix_entry_bound_conjTranspose _ (mul_pos c.factorial_pos (mul_pos two_pos cr.1)) _ c₁.re.2.1).imp fun T t => ⟨t.1, fun c₂ s => by
        obtain ⟨s, s'⟩ := Prod.ext_iff.1 (p.trans s.2.symm)
        obtain ⟨⟨u, u1⟩, h_snd_unpair⟩ := hF _ _ s
        obtain ⟨γ, w⟩ := t.2 _ c₂.re.2.1 ⟨semiconj_submodule c₁ c₂ ℚ, ⟨u, u1, u.isUnit⟩, h_snd_unpair, fun T complex_test_function => by
          obtain ⟨φ, p, -⟩ := gp y U ρ τ i m _ N h bounded_of_succ c₁ c₂ q (Nat.not_dvd_of_pos_of_lt M0 q_bracket_bound) T complex_test_function
          refine ⟨φ, p.1, local_integrality_criterion fun l hl => (em (l ∣ a.factorial * m * N)).elim (fun v => (bp y U ρ τ i m _ h l v).2 _
            ((double_submodule_via_product D G).choose_spec y U ρ τ i h.un r (h_coord_valuation r cr)) c₁ c₂ T φ (hF' ⟨l, Nat.mem_primeFactors.2 ⟨hl.1, v, M0.ne'⟩⟩ _ _
              (congrFun s' _) ⟨u, u1⟩) complex_test_function p) fun v => ?_, fun ψ v => p.2 _ (intertwiner_property.digit_weighted_with_piecewise_gamma z v)⟩
          obtain ⟨φ', p', w⟩ := gp y U ρ τ i m _ N h bounded_of_succ c₁ c₂ l v T complex_test_function
          have o : intertwiner_property c₁ c₂ (φ - φ') := (semiconj_submodule c₁ c₂ ℚ).sub_mem p.1 p'.1
          rw [sub_eq_zero.1 (embedding_rat_injective ((trace_zero_implies_zero_under_posdef ((l1 G).1 _ c₁.re.2.1).2.2.1 ((l1 G).1 _ c₂.re.2.1).2.2.1
            (transpose_intertwining_symmetry l1 c₁.re.2.1 c₂.re.2.1 (h_snd_unpair _ o)) (by
              rw [← valuation_commutes_with_scalar_lift, ← map_mul, rat_matrix_cast_trace_preserved, mul_sub, trace_sub, p.2 _ (o.digit_weighted_with_piecewise_gamma z), p'.2 _ (o.digit_weighted_with_piecewise_gamma z), sub_self,
                Rat.cast_zero])).trans (map_zero _).symm)), map_commutes_with_nsmul, Rat.cast_natCast]
          exact scalar_mul_quotient_rule (natCast_mem _ _) w⟩
        exact ⟨_, w, γ, rfl⟩⟩
  obtain ⟨k', delta_x_expansion_sum, delta_eq_difference, h_main_implication, commutator_prop_imp⟩ := fl k₁ τ T matrix_left_inverse fun σ s => by
    obtain ⟨x, v, w⟩ := matrix_conjugate σ s
    obtain ⟨_, p, γ, rfl⟩ := t2 x trivial
    exact ⟨_, v, γ, w, p⟩
  refine ⟨G, by omega, ρ, τ, i, k', h.un, matrix_right_inverse.trans delta_x_expansion_sum, delta_eq_difference, h_main_implication.trans ?_, fun x p => ?_,
    fun σ u s w => (commutator_prop_imp σ s).imp fun v p => ⟨p.1, p.2, component_x S D G U ρ σ y u τ v h.un.1 w p.1 p.2⟩⟩
  swap
  · obtain ⟨n, hn⟩ := Nat.dvd_factorial m0 (show m ≤ G + m + (c + 1) + (e + C) by omega)
    refine (local_integrality_criterion fun l _ => ?_).ex
    rw [map_commutes_with_nsmul, Rat.cast_natCast, hn, mul_comm m, Nat.cast_mul, mul_smul]
    exact scalar_mul_quotient_rule (natCast_mem _ n) (h.int l _ (.inr ⟨_, ⟨Submodule.subset_span ⟨_, p, rfl⟩, fun j => by
      simp only [cast_vec_int_to_rat, Rat.cast_intCast]; exact intCast_mem _ _⟩, congrArg _ (representation_to_matrix_rational ρ _ _)⟩))
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_pi, Finset.prod_const, Fintype.card_coe,
    Nat.primeFactors_mul (mul_pos a.factorial_pos m0).ne' bounded_of_succ.1.ne'] at t1
  have : C ≤ (r + 2) ^ C := (Nat.lt_pow_self (by omega)).le
  calc _ ≤ f * (d * Module.finrank ℚ k) * (b * (c + 1) ^ ((a.factorial * m).primeFactors.card + N.primeFactors.card) *
        (2 * c.factorial * (r + 2)) ^ e) := by
        gcongr
        refine t1.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left c.le_succ _).trans
          (Nat.pow_le_pow_right c.succ_pos (Finset.card_union_le _ _)))) (Nat.pow_le_pow_left ?_ _))
        nlinarith [c.factorial_pos]
    _ = Module.finrank ℚ k * (c + 1) ^ N.primeFactors.card * ((r + 2) ^ e * C) := by rw [hC, mul_pow _ (r + 2)]; ring
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) ((Nat.mul_le_mul_left _ this).trans
        ((pow_add (r + 2) e C).ge.trans (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_add_left _ _))))

end almost_complex_lattice_automorphic.integer_matrix_properties
