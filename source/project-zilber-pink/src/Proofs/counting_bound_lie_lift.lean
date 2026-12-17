import Proofs.lie_bound_elimination

set_option autoImplicit false
open fast_growing_bounds_algebraic.master_hypotheses_and_witness_extraction (exists_le_A_k_R triangular_action_conditions rho_image_in_adjoin mul_le_pow_add pow_le_pow_mul_master_hypotheses_and_witness_extraction le_self_pow_one evaluate_symmetric_form)
variable {R₀ : ℕ} (B₀ : fast_growing_bounds_algebraic.growth_param_conditions R₀)
include B₀

section

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.lie_adjoint_and_bilinear_forms.Ab
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.integer_matrix_properties almost_complex_lattice_automorphic.p_adic_galois_framework.M
open matrix_quadratic_form_bounds (matrix_over omega_is_good fin_g_coproduct)
open E (vector_field_and_frame_conditions)
variable {g : ℕ} {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {y : vec_2 D.n ℝ} {U V : nat_le_mul_class D.n} {ρ : vec_2 D.n ℚ →ₗ[ℚ] matrix_over g ℚ} {τ : matrix_quadratic_form_bounds.triplet_structure g} {k k' : vector_field_and_frame_conditions}
  {O : ValuationSubring ℂ}
theorem main_counting_bound_counting_bounds_and_lie_subalgebra_lifts (l1 : matrix_quadratic_form_bounds.inverse_sq_list) (choice_q_H_pi_bound : matrix_quadratic_form_bounds.symplectic_action_axiom) (base : matrix_quadratic_form_bounds.divisibility_base_property) (a1 : matrix_quadratic_form_bounds.self_referential_minimal_divisor) (fourier_transform_sum_b_identity : matrix_quadratic_form_bounds.gaussian_sum_period_domain.standard_and_rational_evaluation) (c2 : bilinear_form_shift_operator.connected_component_subgroup) (f1 : bilinear_form_shift_operator.solve_linear_system) (le_H_plus_one_times_pi : F.gram_matrix_determinant)
    (field_descent_valuation_3 : F.field_descent_valuation) (t1 : ring_homomorphism_properties) {S : zeta_measure_structure} (pl : arith_frob_at_existence) (unit_l_adic_element : transfer_structure_congruence.relation_preservation_under_U) (ge : adjoin_closure_property S) {D : data_bundle_almost_complex_lattice_automorphic} {U₀ : nat_le_mul_class D.n} {c₀ nat_matrix_to_real c_i_in_E c_k_in_T cF R₁ : ℕ}
    (trace_zero_sl2_subalgebra : fast_growing_bounds_algebraic.master_hypotheses_and_witness_extraction.from_master_hypotheses_and_witness_extraction_2 D c₀) (re : fast_growing_bounds_algebraic.master_hypotheses_and_witness_extraction.from_master_hypotheses_and_witness_extraction_3 D nat_matrix_to_real) (twisted_eval_hom : fast_growing_bounds_algebraic.master_hypotheses_and_witness_extraction.bounded_degree_property_via_witness_extraction S D c_i_in_E) (tor : fast_growing_bounds_algebraic.master_hypotheses_and_witness_extraction.from_conj_S_D_U0_master_hypotheses_and_witness_extraction_2 S D U₀ c_k_in_T) (fl : fast_growing_bounds_algebraic.master_hypotheses_and_witness_extraction.from_conj_S_D_U0_master_hypotheses_and_witness_extraction_3 S D U₀ cF)
    (volume_bound_measure : ∀ g ≤ nat_matrix_to_real, triangular_action_conditions R₁ (fast_growing_bounds_algebraic.master_hypotheses_and_witness_extraction.apply_bounded_degree_extension_to_D_g S D g)) (sp : ∀ g ≤ R₁, triangular_action_conditions R₀ (fast_growing_bounds_algebraic.master_hypotheses_and_witness_extraction.uniform_lie_bound_application g)) (lc : ∀ g ≤ R₁, triangular_action_conditions R₀ (fast_growing_bounds_algebraic.master_hypotheses_and_witness_extraction.from_with_c0 D g c₀))
    (r₀ : R₁ ≤ R₀) (_ : c_i_in_E ≤ R₀) (_ : c_k_in_T ≤ R₀) (_ : cF ≤ R₀) (_ : (transpose_relation D.L ℤ).det.natAbs ≤ R₀) : exists_le_A_k_R 30 R₀ (fast_growing_bounds_algebraic.master_hypotheses_and_witness_extraction.from_conj_S_D_U0_master_hypotheses_and_witness_extraction_5 S D U₀) := by
  classical
  choose! combined_param A₀ volume_bound_measure using volume_bound_measure
  choose! cS S₀ sp using sp
  choose! supported_by_K_only L₀ lc using lc
  obtain ⟨E, E₀, hE⟩ : ∃ E ≤ fast_growing_bounds_algebraic.A 20 R₀, ∀ p ≤ nat_matrix_to_real, ∀ q ≤ combined_param p, ((supported_by_K_only q).factorial + (c_k_in_T + c_k_in_T + (1 + combined_param p +
      (cF + 2) * combined_param p + (q + q + 1) + 2) * cS q + (combined_param p).factorial + ((transpose_relation D.L ℤ).det.natAbs + c_i_in_E))) * supported_by_K_only q ≤ E :=
    ⟨_, le_rfl, fun p p₀ q q₀ => by
      have := (A₀ p p₀).trans r₀
      have := q₀.trans this
      have := S₀ q (q₀.trans (A₀ p p₀))
      have := L₀ q (q₀.trans (A₀ p p₀))
      exact (by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | with_reducible (first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad B₀ | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step B₀ | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates B₀ | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound B₀ | apply fast_growing_bounds_algebraic.master_hypotheses_and_witness_extraction.lie_ideal_is_full) | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements B₀ (by decide))⟩
  refine ⟨E * 2 + (4 ^ E + 1) ^ (4 ^ E + 1), (by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | with_reducible (first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad B₀ | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step B₀ | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates B₀ | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound B₀ | apply fast_growing_bounds_algebraic.master_hypotheses_and_witness_extraction.lie_ideal_is_full) | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements B₀ (by decide)), fun y hy k η i h U V d => ?_⟩
  have ex := (le_H_plus_one_times_pi D U y d.2.1.1).1
  have bounded_of_succ := Nat.find_spec ex
  have basis_product := fun M => Nat.find_min' ex (m := M)
  generalize Nat.find ex = N at bounded_of_succ basis_product
  have span_of_pair : (2 : ℝ) ≤ Module.finrank ℚ k + η + 2 := le_add_of_nonneg_left (add_nonneg (Nat.cast_nonneg _) h.1)
  refine ⟨N, bounded_of_succ, shift_le_out.fin span_of_pair bounded_of_succ.1 ?_⟩
  obtain ⟨g₀, g_at_base, ρ₀, τ₀, i₀, -, u₀, -⟩ := re y U V d
  obtain ⟨r, r1, r2⟩ := fl y hy k η i h U V g₀ ρ₀ τ₀ d u₀.re
  obtain ⟨g, g1, ρ, τ, i', k', u, le, f, dg, hm, volume_bound_measure⟩ := volume_bound_measure g₀ g_at_base y k U N ρ₀ τ₀ i₀ r i u₀ r1 bounded_of_succ
  obtain ⟨N', n1, shift_two⟩ := twisted_eval_hom y k η V i h d.1
  obtain ⟨p, t, _, p1, -, t0, t2, -, sum_bounded_by_next_growth⟩ := tor y hy k η i h 0
  obtain ⟨p', t', _, p2, pp, h_t_nonneg, h_t_prop_2, -, h_bound_92⟩ := tor y hy k η i h p
  have := Fact.mk p1
  replace volume_bound_measure : ∀ σ ∈ bounded_chart_structure k', ∃ u v, (S.C D).is_Galois_equivariant_pair σ y y u ∧ matrix_quadratic_form_bounds.is_Galois_equivariant_pair σ τ τ v ∧ matrix_quadratic_form_bounds.approx_mod_integer 3 (v 3) 1 ∧ approx_agreement_structure U ρ u v := fun σ m => by
    obtain ⟨_, u, q, -⟩ := subfield_fixed_twist_existence (p := p) (F := k.toSubfield) ⟨i.1, i.2.2⟩ fun z q => m z (le q)
    exact ⟨u, (volume_bound_measure σ u m q).imp fun _ h => ⟨q, h⟩⟩
  have matrix_compatibility_under_map : ∀ k₂, k' ≤ k₂ → FiniteDimensional ℚ k₂ → Over k₂ τ := fun k₂ l f => ⟨f, fun σ m =>
    (volume_bound_measure σ fun z q => m z (l q)).elim fun _ h => h.imp fun _ h => h.2.1⟩
  obtain ⟨-, s1, s2, cancellation_mod_three⟩ := trace_zero_sl2_subalgebra y i.1
  have lm : V ⊔ U ≤ D.minimal_sub_object y := d.2.2.1.trans_le (le_sup_right.trans s1.ge)
  have key : ∀ l : N.primeFactors, ∃ (H : Subgroup (bounded_chart_structure k')) (k₁ : vector_field_and_frame_conditions), H.index ≠ 0 ∧ H.index ≤ g + g + 1 ∧ involutive_structure H k₁ ∧
      ∃ (_ : Fact l.1.Prime) (P : transcendental_witness l), ∀ k₂ b, k' ≤ k₂ → involutive_structure H k₂ → b ≤ (Module.finrank ℚ k' * (g + g + 1) ^ N.primeFactors.card + 2) ^ cS g →
        multiplicative_submultiplicative U ρ τ k₂ b → good_action_structure D.L P.O (((supported_by_K_only g).factorial * (t * t' * b * (combined_param g₀).factorial * ((transpose_relation D.L ℤ).det.natAbs * N') : ℕ)) ^ supported_by_K_only g)
          (cons_bit U) := fun l => by
    have := Fact.mk (Nat.prime_of_mem_primeFactors l.2)
    obtain ⟨P⟩ := (pl l).1
    obtain ⟨bound_iterated, -, k_leq_R_bound, -⟩ := ge D y k l P i U V d
    obtain ⟨t₁, e, d1, tr⟩ : ∃ t₁ : ℕ, ∃ e, t₁ ∣ t * t' ∧ toroidal_decomposition_data D.L P.O t₁ (cons_bit (twist_unit y)) (at_5 (S.C D) k y P) e := by
      by_cases c : l.1 = p
      exacts [(h_bound_92 l P (c.trans_ne pp.symm)).elim fun e h => ⟨t', e, dvd_mul_left _ _, h.1⟩,
        (sum_bounded_by_next_growth l P c).elim fun e h => ⟨t, e, dvd_mul_right _ _, h.1⟩]
    obtain ⟨H, k₁, h1, h2, h3, h4⟩ := unit_avoidance_subset l1 choice_q_H_pi_bound unit_l_adic_element t1 P i le d u.re (Nat.factorial_ne_zero _) hm volume_bound_measure
      (fun N => exists_extension_with_coprime_evaluation l1 choice_q_H_pi_bound base a1 fourier_transform_sum_b_identity c2 f1 (matrix_compatibility_under_map _ le_rfl f)) (lc g (g1.trans (A₀ _ g_at_base)) P.O) ⟨⟨(cancellation_mod_three V U d).1, (cancellation_mod_three V U d).2.1, bound_iterated,
        inf_le_left.trans (by rw [← d.2.2.1, span_sup_distributive])⟩, ⟨fun a m b q => span_orthogonality_from_subspace inf_le_right a m b (by
          rwa [s1, ← d.2.2.1, span_sup_distributive, span_sup_distributive, ← sup_assoc]), span_orthogonality_from_subspace d.2.2.2.1⟩, s2, k_leq_R_bound⟩ tr n1 _
    exact ⟨H, k₁, h1, h2, h3, this, P, fun k₂ b q_bracket_bound pm_identity ev_negation_identity four_arg_typed_product => h4 k₂ b _ q_bracket_bound pm_identity ev_negation_identity four_arg_typed_product (((d1.mul_right _).mul_right _).mul_right _)
      (((dvd_mul_left _ _).mul_right _).mul_right _) ((dvd_mul_left _ _).mul_right _) (dvd_mul_left _ _)⟩
  choose H k₁ h1 h2 h3 h4 using key
  have := fun l => (h3 l).1
  obtain ⟨k₂, le', matrix_entry_bound_conjTranspose, height_bound_transfer_abstract⟩ := exists_bounded_degree_compatible_extension f1 (k₁ := ⨆ l, k₁ l) (Subgroup.index_iInf_ne_zero h1) ⟨inferInstance, fun σ m =>
    Subgroup.mem_iInf.2 fun l => (h3 l).2 σ fun z q => m z (le_iSup k₁ l q)⟩
  replace height_bound_transfer_abstract := height_bound_transfer_abstract.trans (Nat.mul_le_mul_left _ ((Subgroup.index_iInf_le H).trans (Finset.prod_le_pow_card _ _ _ fun l _ => h2 l)))
  rw [Finset.card_univ, Fintype.card_coe] at height_bound_transfer_abstract
  obtain ⟨b, bound_iterated, k_leq_R_bound⟩ := sp g (g1.trans (A₀ _ g_at_base)) k₂ τ _ (matrix_compatibility_under_map _ le' matrix_entry_bound_conjTranspose.1) (real_data_implies_property l1 u.re) (subalgebra_bound_by_tau le_H_plus_one_times_pi u ((field_descent_valuation_3 D U y).2 d.2.1).2.1 (le_sup_right.trans lm))
  replace bound_iterated := bound_iterated.trans (Nat.pow_le_pow_left (Nat.add_le_add_right height_bound_transfer_abstract 2) _)
  have index_three := k_leq_R_bound.1.1
  have d0 := (Int.natAbs_pos (a := (transpose_relation D.L ℤ).det)).2 fun z => M_nonsingular (R := ℚ) D.mem (by rw [val_D_L ℚ, ← RingHom.map_det, z, map_zero])
  have n0 := n1.1
  have o : (1 : ℝ) ≤ 2 ^ N.primeFactors.card := one_le_pow₀ one_le_two
  have image_of_X_in_quotient := le_mul_of_one_le_right (zero_le_two.trans span_of_pair) o
  have homogeneous_valuation_norm_bounds := span_of_pair.trans image_of_X_in_quotient
  have place_log_bound : shift_le_out _ (2 ^ N.primeFactors.card) 1 := (Nat.cast_pow _ _).trans_le ((le_mul_of_one_le_left (by positivity)
    (one_le_two.trans span_of_pair)).trans_eq (pow_one _).symm)
  have bp : ∀ a, shift_le_out _ (a ^ N.primeFactors.card) a := fun a => (one_mul a ▸ place_log_bound.pow a :).of_exists_and_bound (by
    rw [← pow_mul, mul_comm, pow_mul]; exact Nat.pow_le_pow_left a.lt_two_pow_self.le _)
  have up : ∀ {x e : ℕ}, (x : ℝ) ≤ _ ^ e → shift_le_out _ x e := fun h => h.trans (pow_le_pow_left₀ (zero_le_two.trans span_of_pair) image_of_X_in_quotient _)
  refine le_trans (shift_le_out.of_exists_and_bound (((shift_le_out.ring_hom_agreement_on_vanishing_elements homogeneous_valuation_norm_bounds _).mul (((((up (x := p * t) ((Nat.cast_mul p t).trans_le t2)).of_exists_and_bound (Nat.le_mul_of_pos_left _ p1.pos)).mul
    ((up (x := p' * t') ((Nat.cast_mul p' t').trans_le h_t_prop_2)).of_exists_and_bound (Nat.le_mul_of_pos_left _ p2.pos))).mul (((((((up (e := 1) (by
      linarith [h.1, pow_one (Module.finrank ℚ k + η + 2)])).mul (bp _)).mul (((up r2).iterate_R_ge_two homogeneous_valuation_norm_bounds).pow _)).of_exists_and_bound dg).mul (bp _)).iterate_R_ge_two homogeneous_valuation_norm_bounds).pow _ |>.of_exists_and_bound bound_iterated)).mul
        (shift_le_out.ring_hom_agreement_on_vanishing_elements homogeneous_valuation_norm_bounds _) |>.mul ((shift_le_out.ring_hom_agreement_on_vanishing_elements homogeneous_valuation_norm_bounds _).mul (up shift_two)))).pow _) (basis_product _ (eq_on_X_from_aeq bounded_of_succ (by positivity) fun l m => ?_)))
    (pow_le_pow_right₀ (one_le_two.trans homogeneous_valuation_norm_bounds) (hE g₀ g_at_base g g1))
  obtain ⟨_, P, q⟩ := h4 ⟨l, m⟩
  exact ⟨_, P, by
    rw [Nat.cast_pow, Nat.cast_mul]
    exact q k₂ b le' ⟨matrix_entry_bound_conjTranspose.1, fun σ s => Subgroup.mem_iInf.1 (matrix_entry_bound_conjTranspose.2 σ s) _⟩ bound_iterated k_leq_R_bound⟩
end almost_complex_lattice_automorphic.lie_adjoint_and_bilinear_forms.Ab
end
end
