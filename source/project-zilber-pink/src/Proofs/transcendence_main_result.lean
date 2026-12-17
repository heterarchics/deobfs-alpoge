import Proofs.matrix_convergence_commutator_limits

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.lie_adjoint_and_bilinear_forms.TransferData
open Matrix Complex almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.integer_matrix_properties W Ab PadicInt IntermediateField
open p_adic_galois_framework.M hiding map_ad_map ring_hom_map_matVec_mul
open p_adic_galois_framework (fixed_weight_structure structure_special_element_closure_congruence pos_sqrt_matrix)
open E (vector_field_and_frame_conditions)

theorem gen (l1 : matrix_quadratic_form_bounds.inverse_sq_list) (choice_q_H_pi_bound : matrix_quadratic_form_bounds.symplectic_action_axiom) (base : matrix_quadratic_form_bounds.divisibility_base_property) (a1 : matrix_quadratic_form_bounds.self_referential_minimal_divisor) (fourier_transform_sum_b_identity : matrix_quadratic_form_bounds.gaussian_sum_period_domain.standard_and_rational_evaluation) (c2 : bilinear_form_shift_operator.connected_component_subgroup) (f1 : bilinear_form_shift_operator.solve_linear_system) (le_H_plus_one_times_pi : F.gram_matrix_determinant)
    (field_descent_valuation_3 : F.field_descent_valuation) (unit_l_adic_element : transfer_structure_congruence.relation_preservation_under_U) (hk : transfer_structure_congruence.tensor_extension_with_matrix_compatibility) (embed_to_r_vector : transfer_structure_congruence.integer_matrix_properties) (sk : transfer_structure_congruence.field_automorphism_transfer) (fin : expressible_by_small_shifted_circuit.exists_torsion_bound) (S : zeta_measure_structure) : condition_set_b S := by
  intro _ _ fx theta_log_map pl trace_zero_sl2_subalgebra re sp _ s0 ht rk volume_bound_measure ad_orthogonality D y k l hl P i U 𝔢 d
  have f_i_nonzero : ∀ c : ℂ, (∀ σ : fixed_weight_structure, σ c = c) → ∃ q : ℚ, (q : ℂ) = c := fun c h => by
    obtain ⟨k', _, -, r, m⟩ := f1 ⊥ Unit (fun _ => c) {fun _ => c} fun σ _ => Finset.mem_singleton.2 (funext fun _ => h σ)
    rw [IntermediateField.finrank_bot, Finset.card_singleton] at r
    exact IntermediateField.mem_bot.1 ((IntermediateField.finrank_eq_one_iff.1 (r.antisymm Module.finrank_pos)).le (m ()))
  obtain ⟨-, m, -, kl⟩ := (trace_zero_sl2_subalgebra D).choose_spec y i.1
  obtain ⟨g₀, -, ρ₀, τ₀, i₀, r, u₀, c₀⟩ := (re D).choose_spec y U 𝔢 d
  obtain ⟨c, volume_bound_measure⟩ := volume_bound_measure D g₀
  obtain ⟨g, -, ρ, τ, j, k₁, h, le, f₁, -, int, volume_bound_measure⟩ := volume_bound_measure y k U _ ρ₀ τ₀ i₀ r i u₀ c₀ (le_H_plus_one_times_pi D U y d.2.1.1).1.choose_spec
  refine lift_concat fx f_i_nonzero d m (kl _ _ d).1 (kl _ _ d).2.1 h (ad_orthogonality D y k l P i).2.1 (ad_orthogonality D y k l P i).1.1 (fun x p =>
    Set.mem_of_eq_of_mem (complex_embedding_of_rational_vector P.j x).symm (module_finite_bound P theta_log_map (rk D y k 𝔢 i d.1 l x p))) (height_of_finite_family_nonneg P theta_log_map pl fin ht i)
    (fun N B n1 shift_two degree_triple square_cubic_bound triple_product_cubic_bound => ?_) _ rfl
  have mk : ∀ σ ∈ bounded_chart_structure k₁, ∃ (a : sq_matrix D.n ℤ_[l]), ∃ u v, structure_special_element_closure_congruence (S.C D) σ y y a ∧ (S.C D).is_Galois_equivariant_pair σ y y u ∧ matrix_quadratic_form_bounds.is_Galois_equivariant_pair σ τ τ v ∧
      matrix_quadratic_form_bounds.approx_mod_integer 3 (v 3) 1 ∧ approx_agreement_structure U ρ u v := fun σ s => by
    obtain ⟨a, u, p⟩ := subfield_fixed_twist_existence (p := l) (F := k.toSubfield) ⟨i.1, i.2.2⟩ fun z m => s z (le m)
    obtain ⟨v, q⟩ := volume_bound_measure σ u s p.1
    exact ⟨a, u, v, ⟨u, p⟩, p.1, q⟩
  obtain ⟨D', ρ', π, s⟩ := s0 g
  have := adjoin.finiteDimensional ((S.C D').base 3 three_pos dvd_rfl).2.isIntegral
  have power_p_minus_one_in_closure : (S.C D').ζ 3 ∈ k₁ ⊔ ℚ⟮(S.C D').ζ 3⟯ := le_sup_right (a := k₁) (mem_adjoin_simple_self _ _)
  obtain ⟨k₃, f₃, h_le_scaled, -, r₃⟩ := f1 (k₁ ⊔ ℚ⟮(S.C D').ζ 3⟯) (_ × _) (fun p => (S.C D').θ 3 (π τ) p.1 / (S.C D').θ 3 (π τ) p.2) {_}
    fun σ p => Finset.mem_singleton.2 (funext fun q => by
      obtain ⟨-, -, v, -, -, v1, v2, -⟩ := mk σ fun a m => p a (le_sup_left (a := k₁) m)
      obtain ⟨-, ⟨w, m, -⟩, -⟩ := existence_of_integral_element_satisfying_intertwining P s (C := S.C D') hk embed_to_r_vector sk (p _ power_p_minus_one_in_closure) v1 v2 (exists_b_matching_v v1).choose_spec
      exact (map_div₀ σ _ _).trans (transfer_structure_congruence.p_adic_density_averaging.normalize_proportional (((S.C D').ex 3 σ three_pos dvd_rfl (p _ power_p_minus_one_in_closure)).2 _ _ w m
        ((S.C D').wf _ _ _ _ m).2.2.1).2.2 q.1 q.2).symm)
  have i' : (S.C D').monotone_predicate_le k₃ (π τ) := ⟨s.2.2.2.2.1.1 h.re.2.1, f₃, h_le_scaled power_p_minus_one_in_closure, fun a b => r₃ (a, b)⟩
  obtain ⟨E, lift_to_zmod_p_pow, dp⟩ := deep l fin i
  obtain ⟨E', h_finitely_generated_2, h_splitting_succ⟩ := deep l fin i'
  obtain ⟨k₄, f₄, op⟩ := exists_extension_with_coprime_evaluation l1 choice_q_H_pi_bound base a1 fourier_transform_sum_b_identity c2 f1 (k := k₁) (τ := τ) ⟨f₁, fun σ p => let ⟨_, _, v, q⟩ := mk σ p; ⟨v, q.2.2.1⟩⟩
    (linear_map_lift (p := l) (j := 2))
  have shifted_finsupp_construction : ∀ {k k' : vector_field_and_frame_conditions}, k ≤ k' → bounded_chart_structure k' ≤ bounded_chart_structure k := fun e _ p a m => p a (e m)
  obtain ⟨t, -, st⟩ := (sp g).choose_spec (k₃ ⊔ k₄ ⊔ (E ⊔ E')) τ (proj_first_component h.re) ⟨inferInstance, fun σ p =>
    (op σ (shifted_finsupp_construction (le_sup_right.trans le_sup_left) p)).imp fun _ => And.left⟩ (real_data_implies_property l1 h.re) (subalgebra_bound_by_tau le_H_plus_one_times_pi h ((field_descent_valuation_3 D U y).2 d.2.1).2.1
      ((le_sup_right.trans d.2.2.1.le).trans (le_sup_right.trans m.ge)))
  have k := scaled_sum_in_span P l1 choice_q_H_pi_bound (U := U) (ρ := ρ) st (W := B.toSubmodule.restrictScalars P.O) fun σ p _ _ => by
    have p₃ := shifted_finsupp_construction (le_sup_left.trans le_sup_left) p
    have p₁ := shifted_finsupp_construction (le_sup_left.trans h_le_scaled) p₃
    obtain ⟨v, v1, v2, v3⟩ := op σ (shifted_finsupp_construction (le_sup_right.trans le_sup_left) p)
    obtain ⟨b, hb⟩ := exists_b_matching_v (l := l) v1
    obtain ⟨e, he⟩ := diff_divisible_by_l_pow_j ((hb 2).trans ((matrix_quadratic_form_bounds.gaussian_sum_period_domain.equiv_iff_mod_n_matrix_eq.1 v3).trans ((map_one _).trans (map_one _).symm)))
    obtain ⟨Λ, lb⟩ := (theta_log_map l _ P.j).1 (b.map Coe.ringHom) fun a a' => by
      rw [← map_one (Coe.ringHom (p := l)).mapMatrix, ← RingHom.mapMatrix_apply, ← map_sub, he]
      change ‖(l : ℤ_[l]) ^ 2 * e a a'‖ ≤ _
      rw [norm_mul, norm_pow, PadicInt.norm_p, inv_pow]
      exact mul_le_of_le_one_right (by positivity) (norm_le_one _)
    obtain ⟨bound_iterated, -, k_leq_R_bound⟩ := (theta_log_map l _ P.j).2.1 _ _ lb
    obtain ⟨a, u, w, admissible_from_relation, mu, w_of_EE_identity, w_of_WEx_identity, component_x⟩ := mk σ p₁
    obtain ⟨x, x1, -, c0_prime_bound⟩ := rank_monotone_in_submodule P theta_log_map admissible_from_relation (shifted_finsupp_construction le p₁) (dp σ (shifted_finsupp_construction (le_sup_left.trans le_sup_right) p) a admissible_from_relation)
    obtain ⟨a', ma', iterated_power_tower_bounded_height_finiteness⟩ := existence_of_integral_element_satisfying_intertwining P s (C := S.C D') hk embed_to_r_vector sk (p₃ _ i'.2.2.1) v1 v2 hb
    obtain ⟨x', one_le_y_x, -, y2⟩ := rank_monotone_in_submodule P theta_log_map ma' p₃ (h_splitting_succ σ (shifted_finsupp_construction (le_sup_right.trans le_sup_right) p) a' ma')
    refine ⟨b, ⟨v, v1, v2, hb⟩, adjoin_map_mem_subalgebra (B := B) (s := {Λ}) P.j (fun _ e => e ▸ triple_product_cubic_bound _ (membership_in_galois_stable_subalgebra s f_i_nonzero v1.src n1 shift_two degree_triple square_cubic_bound ((ad_orthogonality D' _ k₃ l P i').1.1 y2)
      (commutator_map_identity P one_le_y_x k_leq_R_bound fun z _ => ⟨lie_algebra_galois_descent.2 fun _ => trivial, iterated_power_tower_bounded_height_finiteness z⟩)) _ c0_prime_bound (commutator_map_identity P x1 k_leq_R_bound fun z q => ⟨valuation_comap_le P unit_l_adic_element d.2.1 admissible_from_relation q,
        commutation_relation_mapped P unit_l_adic_element d.2.1 c.factorial_ne_zero int admissible_from_relation mu (int_matrix_diff_converges l1 choice_q_H_pi_bound ⟨v, v1, v2, hb⟩ w_of_EE_identity w_of_WEx_identity) component_x z q⟩))
      (bound_iterated ▸ Algebra.self_mem_adjoin_singleton _ _)⟩
  refine (submodule_leq_iff_on_integer_tuples (W := B.toSubmodule.comap (block_embed ρ ℂ))).2 fun a p => ?_
  obtain ⟨A, e⟩ := int a p
  have q := submodule_leq_iff_on_integer_tuples.1 le_rfl a p
  have := k _ (Submodule.smul_mem _ (c.factorial : ℂ) q) fun u v => by
    rw [map_smul, ← lift_to_complex_matches_coe, cast_hom_composition, representation_to_matrix_rational]
    exact Set.mem_of_eq_of_mem (by simpa [matrix_quadratic_form_bounds.omega_is_good] using (congrArg (fun M => (M u v : ℂ)) e).symm) (intCast_mem P.O (A u v))
  rw [map_smul, smul_smul] at this
  exact (B.toSubmodule.smul_mem_iff (mul_ne_zero (Nat.cast_ne_zero.2 st.1.1.ne') (Nat.cast_ne_zero.2 c.factorial_ne_zero))).1 this

end almost_complex_lattice_automorphic.lie_adjoint_and_bilinear_forms.TransferData
