import Proofs.adic_norm_module_bounds

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace almost_complex_lattice_automorphic.valuation_integrality_spectral.form_preservation_diophantine
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.E.p_adic_complete_regular Module Filter NumberField
open frobenius_lift_framework (rule_entry map_int_to_rat is_clearable_by_scaling OpSubgroupStructure)
open E (vector_field_and_frame_conditions theta_linear_map transfer_relation_at_N arc_relation_property)
open lie_adjugation_intertwining hiding transcendental_witness field_data weight_data_structure_analytic_structural_axioms
open weight_decomposition_proximity (transcendental_witness theta_function_properties_trace_identities_and_valuation_bounds)
open matrix_determinant_diophantine_approximation (map_ofReal_formula)
open A (ball_norm_equivalence contraction_matrix_vector_bound unit_iff_two_sided_inverse_norm_one lift_matrix_invariance mem_ad_stabilizer_iff mem_proj_second_iff norm_sub_le_max norm_add_le_of_norm_le)
open B (fixing_subgroup_membership product_sum_eval)
variable {l : ℕ} [Fact l.Prime] {D : data_bundle_almost_complex_lattice_automorphic} {𝔱 V : nat_le_mul_class D.n} {N d : ℕ} {z : vec_2 D.n ℤ} {f : Polynomial ℤ}

theorem unit_inverse_in_set {A : is_symplectic_form D.n ℚ_[l]} {W : sq_matrix D.n ℚ_[l]} (u : IsUnit W) (h : W ∈ lift_matrix_invariance A) : W⁻¹ ∈ lift_matrix_invariance A := fun a m => by
  have e : A.map W.mulVecLin = A := Submodule.eq_of_le_of_finrank_eq (by rintro _ ⟨b, i, rfl⟩; exact h b i)
    (valuation_integrality_spectral.A.finrank_map_eq_of_injective_on fun b _ => eq_zero_of_mulVec_eq_zero ((isUnit_iff_isUnit_det _).1 u).ne_zero)
  obtain ⟨b, i, rfl⟩ := e.ge m
  rwa [mulVecLin_apply, mulVec_mulVec, (scaled_sequence_is_cauchy u).2, one_mulVec]
theorem approximate_function (twisted_coeval_term : gaussian_lipschitz_bound) (span_of_algebra_map_image : existence_of_l_adic_element) (combined_gauge_map : adjoin_closure_property) (st : refinement_existence) (kernel_rank_uniqueness_from_axioms : kernel_rank_uniqueness) (submodule_image_existence_holds : submodule_image_existence) {C : D.galois_descent_data_approximation_admissibility} {k K : vector_field_and_frame_conditions} {y} (R : galois_representation_structure_valuation_integrality_spectral C k y) {U t B e ω}
    (G : height_growth_structure D y U t B) (over_morphism_component_properties : transfer_relation_at_N D (closure_transfer_across_spans D U)) (F : circuit_element D U e) {p p'} {v : rule_entry p} {v' : rule_entry p'} {σ σ' : bounded_chart_structure k} {E E' x x' w w' hecke_witness δ₀ δ' B₁ B₂ z' f' d'}
    (s : v.σ = σ) (s' : v'.σ = σ') (h : good_data_existence C y U t v E x w 𝔱 δ₀) (h' : good_data_existence C y U t v' E' x' w' hecke_witness δ') (T : kernel_structure_data_valuation_integrality_spectral D 𝔱 B₁ z f d)
    (T' : kernel_structure_data_valuation_integrality_spectral D hecke_witness B₂ z' f' d') (action_preserves_C : finite_type_cartan_matrix D.L e (etale_and_subring e 𝔱)) (ca' : finite_type_cartan_matrix D.L e (etale_and_subring e hecke_witness)) (exp_decay_factor : etale_and_subring e hecke_witness = etale_and_subring e (hecke_witness ⊓ closure_transfer_across_spans D U)) {h_coefficient_gap c₂ : ℕ}
    (bounded_of_succ : D.valuation_divisibility_property_bounded_integer_matrix_constructions (closure_transfer_across_spans D U) h_coefficient_gap) (ne : l ≠ p) (ne' : l ≠ p') (num_poly_map_comm : ¬ l ∣ h_coefficient_gap) (nd : ¬ l ∣ d) (dvd_map : l ^ (c₂ + 3) ∣ N) (cn : R.differential_matrix_data N σ' σ)
    (jet_universe_contains_special_set : ∀ W, contraction_like_map p w W → respects_quadratic_scaling c₂ (global_lift_condition l (closure_transfer_across_spans D U)) ((global_lift_condition l 𝔱).map W.mulVecLin) (R.ϱ l σ)) (lv : OpSubgroupStructure p (3 * N)) (step_function_half : OpSubgroupStructure p' (3 * N))
    {ν : transcendental_witness l} {τ : fixed_weight_structure} (col_dot_symm : ν.direct_sum_decomposition τ) (gamma_def : τ ∈ bounded_chart_structure K) (m₀ : galois_action_condition_valuation_integrality_spectral D.L e (etale_and_subring e 𝔱) (etale_and_subring e 𝔱) τ ω 1) :
    good_element_condition_valuation_integrality_spectral_2 D.L e (map_ofReal_formula (map_int_to_rat (w (3 * N)).1)) ∧ good_element_condition_valuation_integrality_spectral_2 D.L e (map_ofReal_formula (map_int_to_rat (w' (3 * N)).1))⁻¹ ∧ ∃ τ ∈ bounded_chart_structure K, ∃ g ∈ admissible_automorphism D.L e,
      galois_action_condition_valuation_integrality_spectral D.L e (etale_and_subring e 𝔱) (etale_and_subring e hecke_witness) τ ω ((map_ofReal_formula (map_int_to_rat (w' (3 * N)).1))⁻¹ * g * map_ofReal_formula (map_int_to_rat (w (3 * N)).1)) := by
  obtain ⟨s1, -, cancellation_mod_three⟩ := st D U y G.energy_minus_max_def.1.1
  obtain ⟨-, -, cm, -⟩ := cancellation_mod_three e F
  have order_preserved : l ^ 2 ∣ 3 * N := ((pow_dvd_pow _ (by omega)).trans dvd_map).mul_left _
  obtain ⟨W, w_of_EE_identity, w_of_WEx_identity, W_cubed_zero, -, h_val_eq_max⟩ := unit_avoidance_subset span_of_algebra_map_image st combined_gauge_map R G over_morphism_component_properties F s h ne ν.κ
  obtain ⟨W', -, v2, v3, bound_g_by_beta_J, height_one_spectrum_at_five⟩ := unit_avoidance_subset span_of_algebra_map_image st combined_gauge_map R G over_morphism_component_properties F s' h' ne' ν.κ
  obtain ⟨π, hπ⟩ := linear_map_lift s1.1.2.1 bounded_of_succ num_poly_map_comm
  have ring_homomorphism_composition_special_vectors_and_weights := scaled_sequence_is_cauchy w_of_WEx_identity.1.1.1
  have W_divisibility_four : ∀ a, W *ᵥ W⁻¹ *ᵥ a = a ∧ W⁻¹ *ᵥ W *ᵥ a = a := fun a => by simp only [mulVec_mulVec, ring_homomorphism_composition_special_vectors_and_weights, one_mulVec, and_self]
  have h_cancel_2 := unit_inverse_in_set w_of_WEx_identity.1.1.1 W_cubed_zero
  have eqv_scaling := w_of_WEx_identity.action_preserves_membership.mul v2
  obtain ⟨g, g1, g2⟩ := submodule_image_existence_holds _ D.L _ ⟨_, D.mem⟩ _ π _ ((global_lift_condition _ (hecke_witness ⊓ closure_transfer_across_spans D U)).map (W⁻¹ * W').mulVecLin) (W⁻¹ * R.ϱ _ σ * W) (W⁻¹ * R.ϱ _ σ' * W)
    c₂ (unit_l_adic_element T nd) hπ
    (stable_element_in_module ((commutativity_and_module_closure st G h).2 _ ((T.ker _).1.2 (ad_self_zero _)))) (fun a m => by
      obtain ⟨_, ⟨i, b, j, rfl⟩, q⟩ := jet_universe_contains_special_set W w_of_EE_identity _ (W_cubed_zero a m)
      refine ⟨b, ⟨(W_divisibility_four b).2 ▸ h_cancel_2 _ i, (eval_eq_identity_under_condition T).ge j⟩, ((W_divisibility_four (a - b)).2 ▸ contraction_matrix_vector_bound (integral_element_norm_le_one_form_preservation_diophantine w_of_WEx_identity.1).2 _).trans ?_⟩
      rw [mulVec_sub]
      refine q.trans (mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) (contraction_matrix_vector_bound (integral_element_norm_le_one_form_preservation_diophantine w_of_WEx_identity.1).1 _)) (by positivity))
      rw [mulVec_sub, ← mulVec_mulVec, ← mulVec_mulVec, (W_divisibility_four _).1])
    ((ball_norm_equivalence (by positivity)).2 (by
      rw [← sub_mul, ← mul_sub]
      exact (fiber_norm_scaling (integral_element_norm_le_one_form_preservation_diophantine w_of_WEx_identity.1).1 _).trans ((coordinate_cell (integral_element_norm_le_one_form_preservation_diophantine w_of_WEx_identity.1).2 _).trans (((ball_norm_equivalence (norm_nonneg _)).1 (valuation_integrality_spectral.B.congruence_symm_congruence_subgroup_bounds cn _)).trans (norm_le_pow_of_pow_dvd dvd_map)))))
    (Submodule.map_le_iff_le_comap.2 (rational_form_leq fun b m => mul_mem h_cancel_2 v3 _ (embedding_maps_into_rational_form m.2))) (by
      rintro _ ⟨a, m, rfl⟩
      refine ⟨rational_form_leq (S := LinearMap.eqLocus ((W⁻¹ * R.ϱ l σ' * W).mulVecLin ∘ₗ (W⁻¹ * W').mulVecLin) (W⁻¹ * W').mulVecLin) (fun b m => ?_) m, ?_⟩
      · simp only [LinearMap.mem_eqLocus, LinearMap.comp_apply, mulVecLin_apply, ← mulVec_mulVec, (W_divisibility_four _).1, bound_g_by_beta_J b m.1]
      · rintro _ ⟨b, j, rfl⟩
        refine (parabolic_automorphism_structure.commutator_x eqv_scaling.1.1.2 a b).symm.trans ((congrArg _ ?_).trans (mulVec_zero _))
        refine rational_form_leq (S := proj_second_component D.L a) (fun b j => mem_proj_second_iff.2 ?_) j
        rw [ad_antisymmetric_simultaneous_diagonalization_lie, mem_proj_second_iff.1 (rational_form_leq (S := proj_second_component D.L (option_elim_nat b)) (fun a m => mem_proj_second_iff.2 ?_) m), neg_zero]
        obtain ⟨-, _, _, _, _, _, -, i, -⟩ := h'
        rw [ad_commutes_with_embedding_form_preservation_diophantine, matrix_mult_commutes_with_embedding, (i.tor.2.1 a).1 m.1 b j.1]; exact funext fun _ => Rat.cast_zero) (by
      rw [A.finrank_map_eq_of_injective_on fun b _ j => eq_zero_of_mulVec_eq_zero ((isUnit_iff_isUnit_det _).1 eqv_scaling.1.1.1).ne_zero j, rational_form_finrank_eq, eval_eq_identity_under_condition T]
      refine (Submodule.finrank_mono (s := global_lift_condition l (closure_transfer_across_spans D U) ⊓ global_lift_condition l 𝔱) (t := global_lift_condition l (𝔱 ⊓ closure_transfer_across_spans D U)) fun a m => rational_form_characterization.2 fun φ => ⟨rational_form_characterization.1 m.2 φ, rational_form_characterization.1 m.1 φ⟩).trans ?_
      have i := Submodule.finrank_sup_add_finrank_inf_eq 𝔱 (closure_transfer_across_spans D U)
      have j := Submodule.finrank_sup_add_finrank_inf_eq hecke_witness (closure_transfer_across_spans D U)
      rw [(commutativity_and_module_closure st G h).1, kernel_rank_uniqueness_from_axioms D _ _ _ _ _ _ _ _ _ _ T T'] at i
      rw [(commutativity_and_module_closure st G h').1] at j
      rw [rational_form_finrank_eq]; omega)
  have gg : hypothesis_structure_nonzero_weights D.L ν.κ e g := ad_in_commutant_implies_good g1 (rational_form_leq (S := (exists_skew_eigenspace ν.κ e).toSubmodule.comap (ad_linear_map_simultaneous_diagonalization_lie D.L _)) fun b m => by
    show Commute (ν.κ.mapMatrix (ad D.L _ (option_elim_nat b))) e
    rw [map_ad_map]
    refine cm _ (mem_ad_stabilizer_iff.2 fun _ m' => (Submodule.span_le (p := (cons_bit (closure_transfer_across_spans D U)).comap (ad D.L ℂ (ν.κ ∘ option_elim_nat b)).mulVecLin)).2 ?_ m')
    rintro _ ⟨a, i, rfl⟩
    show ad D.L ℂ (ν.κ ∘ option_elim_nat b) *ᵥ unit_conjugate (int_to_rat_coe a) ∈ cons_bit (closure_transfer_across_spans D U)
    rw [← real_inner_product_compatibility (κ := ν.κ), ← ring_hom_adjoint_compat]
    exact kappa_maps_rational_form_into (hπ.2.2.2.2 _ (embedding_maps_into_rational_form m) _ (embedding_maps_into_rational_form i)))
  obtain ⟨x1, c0_prime_bound⟩ := h_val_eq_max _ lv
  obtain ⟨one_le_y_x, y2⟩ := height_one_spectrum_at_five _ step_function_half
  rw [← valuation_integrality_spectral.B.rational_matrix_embedding_compatibility ν.κ, ← valuation_integrality_spectral.B.rational_matrix_embedding_compatibility ν.κ]
  refine ⟨x1.recursive_sequence_def, preserves_form_inv one_le_y_x.recursive_sequence_def, τ, gamma_def, _, mul_mem (mul_mem
    (one_le_y_x.property_downward twisted_coeval_term v2 (norm_sub_rev W' _ ▸ y2 order_preserved)) (w_of_WEx_identity.property_downward twisted_coeval_term x1 (c0_prime_bound order_preserved))) ((x1.mul gg).property_downward twisted_coeval_term x1 (by
      rw [← mul_sub_one]; exact (coordinate_cell (integer_matrix_norm_bound _) _).trans (A.unit_approx_one_bound g1))), ?_⟩
  convert good_element_conjugation_bound col_dot_symm action_preserves_C ca' one_preserves_form m₀ (eqv_scaling.action_preserves_membership.mul gg) (exp_decay_factor ▸ eigenvalue_bound_le_submodule fun b m => ?_) using 1
  · rw [← inv_map_ring_hom one_le_y_x.1.1.1, mul_one, Matrix.mul_inv_rev, nonsing_inv_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 w_of_WEx_identity.1.1.1)]
    simp only [← Matrix.map_mul, mul_assoc, (scaled_sequence_is_cauchy x1.1.1.1).2, mul_one, nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 x1.1.1.1),
      nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 one_le_y_x.1.1.1)]
  · obtain ⟨a, i, j⟩ := g2.ge ⟨_, embedding_maps_into_rational_form m, rfl⟩
    refine ⟨e *ᵥ (ν.κ ∘ a), ⟨_, kappa_maps_rational_form_into ((eval_eq_identity_under_condition T).le i.2), rfl⟩, ?_⟩
    rw [mulVecLin_apply, mulVec_mulVec, (eqv_scaling.action_preserves_membership.mul gg).recursive_sequence_def.2.1, ← mulVec_mulVec, ← ring_hom_matrix_vector_compat, ← mulVec_mulVec, show g *ᵥ a = _ from j,
      mulVecLin_apply, mulVec_mulVec, (scaled_sequence_is_cauchy eqv_scaling.1.1.1).2, one_mulVec, real_inner_product_compatibility]
end almost_complex_lattice_automorphic.valuation_integrality_spectral.form_preservation_diophantine
