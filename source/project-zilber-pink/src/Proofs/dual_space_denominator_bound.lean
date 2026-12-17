import Proofs.involution_eigenvector_action
import Proofs.lie_algebra_ad_stability
import Proofs.arc_relation_property
import Proofs.lie_algebra_normalizer

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.weight_decomposition_proximity.dual_space_involution_construction
open Matrix Finset Complex almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.LT almost_complex_lattice_automorphic.lie_adjugation_intertwining.R matrix_valuation_torsion p_adic_norm_denominator_and_twist_reduction almost_complex_lattice_automorphic.E.centralizer_idempotent_matrix_embedding
open matrix_determinant_diophantine_approximation (map_ofReal_formula)
open lie_adjugation_intertwining (closure_transfer_across_spans complex_analytic_bound eigenspace_decomposition_condition main_claim_30)
variable {D : data_bundle_almost_complex_lattice_automorphic} {U : nat_le_mul_class D.n} {t : vec_2 D.n ℤ} {a : vec_2 D.n ℚ}
theorem orthogonality_in_dual_space (h : a ∈ D.exists_commute U) : ∀ b ∈ closure_transfer_across_spans D U, ad D.L ℚ a *ᵥ b = 0 :=
  (span_le_of_mem (V := LinearMap.ker (ad D.L ℚ a).mulVecLin)).2 fun ω m b u => by
    rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_mulVec, ← mem_centralizer_iff_commute_eigenspace_valuation_conjugation.1 m, ← mulVec_mulVec, ad_antisymmetric_simultaneous_diagonalization_lie, mem_iff_ad_zero.1 h b u, neg_zero, mulVec_zero]
theorem bottom_module_is_trivial {n : ℕ} {x : vec_2 n ℂ} (h : x ∈ cons_bit ⊥) : x = 0 := (span_le_iff (S := ⊥)).2 (fun a m => by rw [m]; exact map_zero _) h
theorem integer_scalar_implies_denominator_bound {n N : ℕ} {A : sq_matrix n ℤ} {α : sq_matrix n ℚ} (h : frobenius_lift_framework.map_int_to_rat A = (N : ℚ) • α) : is_integer_matrix_shimura_heights_and_zariski_topology N (map_ofReal_formula α) := fun i j => by
  rw [show ((N : ℂ) • map_ofReal_formula α) i j = (A i j : ℂ) by simpa [map_ofReal_formula, frobenius_lift_framework.map_int_to_rat] using congrArg (Rat.cast : ℚ → ℂ) (congrFun₂ h i j).symm]
  exact isIntegral_intCast _

set_option maxHeartbeats 800000 in
theorem faithfulness_of_pairing (ty : eigenspace_decomposition_condition) (el : main_claim_30) (pl : uniform_bounded_prime_existence) : idempotent_decomposition_bound := by
  intro D
  have le_H_plus_one_times_pi := main_result_assembly_simultaneous_diagonalization_lie lie_algebra_property_instance lie_instance arc_relation_property_instance eventual_algebraicity_holds
  have field_descent_valuation_3 := lie_algebra_normalizer_from_invariant lie_algebra_property_instance lie_instance le_H_plus_one_times_pi (main_existence_result_simultaneous_diagonalization_lie lie_algebra_property_instance lie_instance arc_relation_property_instance)
  obtain ⟨c₀, el⟩ := el D
  obtain ⟨K, hK⟩ : ∃ K, K = ∑ i, ∑ j, (transpose_relation D.L ℤ i j).natAbs := ⟨_, rfl⟩
  refine ⟨(K + 2 + 1 + 1) * c₀ + 1, fun y U t B E q e x 𝔱 δ R F gp fa tr scaling_factor_existence => ?_⟩
  have trans_basis_subset := gp.energy_minus_max_def.1.1
  have s := from_simple_lie_algebra_realization field_descent_valuation_3 trans_basis_subset
  have h := eigenvalue_equiv_extended_module.1 fa
  obtain ⟨⟨t1, t2⟩, sum_bounded_by_next_growth, opaque_implication_3⟩ := gp.linear_form_in_ideal
  have tt : cast_vec_int_to_rat t ∈ complex_analytic_bound D U t := ⟨t1, ad_self_zero _⟩
  have tV : ∀ a ∈ complex_analytic_bound D U t, ∀ b ∈ closure_transfer_across_spans D U ⊔ complex_analytic_bound D U t, ad D.L ℚ a *ᵥ b = 0 := fun a m =>
    sup_le (c := LinearMap.ker (ad D.L ℚ a).mulVecLin) (orthogonality_in_dual_space m.1) fun b k => opaque_implication_3 a m b k.2
  have h_product_ne_bot : ∀ a ∈ closure_transfer_across_spans D U ⊔ complex_analytic_bound D U t, ∀ b ∈ closure_transfer_across_spans D U ⊔ complex_analytic_bound D U t, ad D.L ℚ a *ᵥ b ∈ closure_transfer_across_spans D U := fun a m b k => by
    obtain ⟨a, a1, a', a2, rfl⟩ := Submodule.mem_sup.1 m
    rw [ad_additive_adjoint_structure_constants, add_mulVec, tV a' a2 b k, add_zero]
    obtain ⟨b, bound_iterated, b', k_leq_R_bound, rfl⟩ := Submodule.mem_sup.1 k
    rw [mulVec_add, ad_antisymmetric_simultaneous_diagonalization_lie a b', orthogonality_in_dual_space k_leq_R_bound.1 a a1, neg_zero, add_zero]
    exact (preserved_by_extension_simple_lie_algebra_realization_2 trans_basis_subset.1).2.1 a a1 b bound_iterated
  have h_le_3 : complex_analytic_bound D U t ≤ 𝔱 := fun a m => tr.tor.2.1 ▸ mem_iff_ad_zero.2 fun b k => by rw [ad_antisymmetric_simultaneous_diagonalization_lie, tV a m b (tr.sub.2 k), neg_zero]
  have good_element_structure_graded_factorization_step : ad D.L ℝ y *ᵥ int_to_rat_coe (cast_vec_int_to_rat t) = 0 := t2 _ t1 (ad_self_zero _)
  have diagonal_torus_element_root_group_frobenius := fun e fa => (ty D U y gp.energy_minus_max_def.1).2 e (closure_transfer_across_spans D U ⊔ complex_analytic_bound D U t) x 𝔱 fa ⟨trans_basis_subset.1.1, fun a m b k => Submodule.mem_sup_left (h_product_ne_bot a m b k), by
    obtain ⟨a, a1, a2⟩ := (le_H_plus_one_times_pi D U y trans_basis_subset.1).2.2.1
    rw [real_span_sup, ← add_sub_cancel a y]
    refine Submodule.add_mem_sup (real_span_mono.2 U_subset_extended_module a1) (real_span_inf.ge ⟨a2, toR_mem_span_toR.2 fun φ => ?_⟩)
    rw [LinearMap.mem_ker, mulVecLin_apply, ad_antisymmetric_simultaneous_diagonalization_lie, ← ad_map_linear_eq, ad_subtractive_simultaneous_diagonalization_lie, sub_mulVec, good_element_structure_graded_factorization_step, mem_span_iff_ad_zero.1 (coe_mem_real_span t1) a a1, sub_zero,
      neg_eq_zero]
    exact funext fun _ => map_zero φ⟩ (fun a m b k => h_product_ne_bot a m b (Submodule.mem_sup_left k))
    ⟨tr.sub.1.1, real_span_mono.2 le_sup_left tr.sub.1.2⟩ tr.tor.1 tr.tor.2.1 tr.sub.2
  obtain ⟨fin24_to_fin4_integer_table, ε, σ, μ, ν, h_radius_3, h_eps_prop_2, ex_witness, torus_root_frob, hμ, sl, nu_nonzero_parabolic, h_intro_assumption_4, h_sq_bound_4, good_dim, kind⟩ := diagonal_torus_element_root_group_frobenius e fa
  have h_action_relations : ∀ a ∈ cons_bit 𝔱, ∀ b ∈ cons_bit (closure_transfer_across_spans D U), commutator_x D.L a b ∈ cons_bit (closure_transfer_across_spans D U) :=
    bracket_span_closure fun a m b k => h_product_ne_bot a (tr.sub.2 m) b (Submodule.mem_sup_left k)
  have cone_vector : ∀ a ∈ cons_bit (complex_analytic_bound D U t), ∀ b ∈ cons_bit (closure_transfer_across_spans D U), commutator_x D.L a b = 0 := fun a m b k =>
    bottom_module_is_trivial (bracket_span_closure (V := complex_analytic_bound D U t) (W' := ⊥) (fun a m => orthogonality_in_dual_space m.1) a m b k)
  have wronskian_transcendence : ∀ P : Submodule ℂ (sq_matrix D.n ℂ), (∀ ω ∈ W.commutant_of_lie_element D, map_ofReal_formula ω ∈ P) → ε ∈ P := fun P k =>
    Submodule.span_le.2 (by rintro _ ⟨ω, m, rfl⟩; exact k ω m) ex_witness
  have h_t_decomposition : ε ∈ exists_commute D.L ℂ := fun a => wronskian_transcendence (LinearMap.eqLocus (LinearMap.mulRight ℂ _) (LinearMap.mulLeft ℂ _)) fun ω m =>
    (span_le_iff (W := ⊤) (S := LinearMap.eqLocus (LinearMap.mulLeft ℂ (map_ofReal_formula ω) ∘ₗ ad_linear_map_simultaneous_diagonalization_lie D.L ℂ) (LinearMap.mulRight ℂ (map_ofReal_formula ω) ∘ₗ ad_linear_map_simultaneous_diagonalization_lie D.L ℂ))).2
      (fun b _ => by
        change map_ofReal_formula ω * ad D.L ℂ (rational_to_complex_matrix_embedding _ b) = ad D.L ℂ (rational_to_complex_matrix_embedding _ b) * map_ofReal_formula ω
        rw [ad_rational_lift]; exact (mapMatrix_mul _ _).symm.trans ((congrArg map_ofReal_formula (m b)).trans (mapMatrix_mul _ _))) (lie_algebra_galois_descent.2 fun _ => trivial)
  have h_extra_14 : ∀ a b, commutator_x D.L a (ε *ᵥ b) = ε *ᵥ commutator_x D.L a b := fun a b => by rw [commutator_x, commutator_x, mulVec_mulVec, mulVec_mulVec, h_t_decomposition]
  have h_ratio : ∀ V : nat_le_mul_class D.n, (∀ ω ∈ W.commutant_of_lie_element D, ∀ a ∈ V, ω *ᵥ a ∈ V) → ∀ a ∈ cons_bit V, ε *ᵥ a ∈ cons_bit V := fun V k a m =>
    wronskian_transcendence ((cons_bit V).comap ((mulVecBilin ℂ ℂ).flip a)) fun ω o => map_le_map_mulVecLin (fun b u => rational_matrix_complexification_compat ω b ▸ set_Q_membership (k ω o b u)) a m
  have w_scalar_closed : ∀ a ∈ cons_bit 𝔱, ε *ᵥ a ∈ cons_bit 𝔱 := fun a m => all_transform_zero_implies_in_T R fun b k => by rw [h_extra_14, commutator_x, (R.span_covers_top b k).1 a m, mulVec_zero]
  have h_closed_under_scalar := h_ratio _ fun ω o => extended_module_closed_under_scalar (U := U) (mem_centralizer_iff_commute_eigenspace_valuation_conjugation.2 o)
  have int_weight_to_lie := P_idempotent R h.id fun a m => h.special_perm_commutes_with_product s (h_action_relations a m)
  obtain ⟨i, hi⟩ : ∃ i, e *ᵥ R.z i = R.z i := by_contra fun d => by
    have k : ∀ b, e *ᵥ b ∈ cons_bit 𝔱 := fun b => by
      rw [← sub_add_cancel b (∑ j, R.π j *ᵥ b), mulVec_add, mulVec_sum]
      refine add_mem (all_transform_zero_implies_in_T R fun a m => by rw [← h.special_perm_commutes_with_product s (h_action_relations a m), commutator_x, (R.span_covers_top a m).1 _ (R.dec b).1, mulVec_zero])
        (sum_mem fun j _ => ?_)
      obtain ⟨r, k⟩ := smul_zero_is_zero R j b
      rw [← k, mulVec_smul, (int_weight_to_lie j).resolve_left fun k => d ⟨j, k⟩, smul_zero]
      exact zero_mem _
    obtain ⟨a, a1, a0⟩ := h.ex
    exact a0 (h.bracket_orthogonal_fixed_implies_zero s a1 fun b m => (R.span_covers_top _ (m ▸ k b)).1 _ (a1 ▸ k a))
  have eval_shifted : ∀ τ : ℂ ≃+* ℂ, e *ᵥ τ ∘ R.z i = τ ∘ R.z i → e.map τ = e := fun τ k => by_contra fun d => (R.existence_of_commuting_projection i).1 (by
    rw [← hi, col_mulVec_multiplicative, mulVec_mulVec, h.multidim_character_sum s (h.map τ fun τ _ => span_closed_under_sigma τ) (Ne.symm d), zero_mulVec, ← col_mulVec_multiplicative, hi] at k
    exact funext fun j => (map_eq_zero τ).1 (congrFun k j).symm)
  have h_tuple_in_set : μ ∈ cons_bit 𝔱 := hμ ▸ w_scalar_closed _ (span_closed_under_sigma σ (Submodule.smul_mem _ _ (maps_into tr.tor.1.2.2)))
  have comp_range_restrict_eq : ε *ᵥ μ = μ := by rw [hμ, mulVec_mulVec, h_radius_3]
  refine ⟨⟨fun a m => max_bound_bounded_arithmetic_instances_3_2 fun j => by rw [← mulVec_mulVec, ← mulVec_mulVec]; exact (h.special_perm_commutes_with_product s (h_action_relations a m) _).symm,
    fun i j hi d d' => ?_, le_trans (by omega) fin24_to_fin4_integer_table⟩, fun a b => have := scaling_factor_existence.pt.2.2.1; analytic_matrix_implicit_function.fixed_by_all_equiv_implies_in_field fun τ component_x => congrFun₂ (eval_shifted τ (by
      rwa [show τ ∘ R.z i = R.z i from funext fun j => component_x _ ((scaling_factor_existence.pr i).2.2.2.1 j)])) a b, eval_shifted starRingAut ?_, ε, μ, ?_⟩
  · by_cases m : commutator_x D.L (R.z i) (R.z j) ∈ cons_bit 𝔱
    · refine by_contra fun z => d' (R.inj _ _ fun a k => ?_)
      have := (R.span_covers_top a k).1 _ m
      rw [commutator_x, twisted_discriminant, ((R.span_covers_top a k).2 i).1, ((R.span_covers_top a k).2 j).1, ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec, mulVec_smul, ← add_smul, smul_eq_zero] at this
      rw [((R.span_covers_top a k).2 i).2, eq_neg_iff_add_eq_zero, add_comm]
      exact this.resolve_right fun o => z (by rw [o, mulVec_zero])
    · exact sl _ _ _ (by rw [← hi, mulVec_mulVec, h_eps_prop_2]) (fun a k => ⟨⟨_, Module.End.mem_eigenspace_iff.2 ((R.span_covers_top a k).2 i).1⟩, _,
        Module.End.mem_eigenspace_iff.2 ((R.span_covers_top a k).2 j).1⟩) (z_j_not_in_T R i) rfl m
  · obtain ⟨r, k⟩ := smul_zero_is_zero R (R.star_pair_index i) (starRingAut ∘ R.z i)
    rw [← (scaling_factor_existence.pr i).2.2.2.2.1, show (R.π i).map star *ᵥ _ = _ from (col_mulVec_multiplicative starRingAut _ _).symm, (R.existence_of_commuting_projection i).2.1] at k
    rw [← k, mulVec_smul, (int_weight_to_lie _).resolve_right fun o => (R.existence_of_commuting_projection i).1 ?_]
    have := h.multiplicative_action_instance s (h_action_relations _ (R.co i).1) hi
    rw [show e *ᵥ ad D.L ℂ _ *ᵥ _ = _ from h.special_perm_commutes_with_product s (s.sub _ (hi ▸ h.le _)) _, o, commutator_x, commutator_x, commutator_x, mulVec_zero, ad_zero_simultaneous_diagonalization_lie, zero_mulVec,
      ((R.span_covers_top _ (R.co i).1).2 i).1, a_le_t_minus_invR_times_J_t_eq_one] at this
    exact (smul_eq_zero.1 this).resolve_left two_ne_zero
  suffices ∃ (w : GL (Fin D.n) ℂ) (q' : ℕ), q' ≤ _ ∧ μ - e *ᵥ μ ∈ cons_bit (complex_analytic_bound D U t) ∧ w ∈ G D.L ℂ ∧ (∀ b, e *ᵥ b = b → w.1 *ᵥ b = b) ∧
      (∀ a ∈ cons_bit 𝔱, w.1 *ᵥ a = a) ∧ 0 < q' ∧ is_integer_matrix_shimura_heights_and_zariski_topology q' w.1 ∧ is_integer_matrix_shimura_heights_and_zariski_topology q' w⁻¹.1 ∧ (∀ σ : ℂ ≃+* ℂ, e.map σ = e → w.1.map σ = w.1) ∧
      (∀ k ∈ G D.L ℂ, k ∈ monotone_sub {e} → (∀ a ∈ cons_bit (complex_analytic_bound D U t), k ∈ of_lb_and a) → w.1 * k.1 = k.1 * w.1) ∧
      ∀ v, w.1 *ᵥ v = v → ε *ᵥ v = v → ∀ b, e *ᵥ b = b → e *ᵥ commutator_x D.L v b = commutator_x D.L v b by
    obtain ⟨w, q', a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A, iterate_ack_four_le_ack_six, a7, iterated_ackermann_bound_galois_descent_iterated_bounds, a_9_le_g_r, h_ackermann_bound_2, a_pow_le_a_pow⟩ := this
    refine ⟨w, q', a1, ⟨h_radius_3, h_eps_prop_2, h_t_decomposition, fun ω m => ?_⟩, ⟨h_tuple_in_set, comp_range_restrict_eq, cube_eq_self_implies_witness ?_, fun z => ?_, a2, h_le_3⟩, a3,
      max_bound_bounded_arithmetic_instances_3_2 fun j => (mulVec_mulVec _ _ _).symm.trans (a_le_t_minus_invR_times_J_with_Q _ (h.exp_decay_factor _)), fun a m => ⟨ackermann_bound_by_A a m, ?_⟩, iterate_ack_four_le_ack_six, a7, iterated_ackermann_bound_galois_descent_iterated_bounds, a_9_le_g_r, fun k g =>
        ⟨fun p p' => bottom_iff_le_closure.2 fun _ m => m ▸ h_ackermann_bound_2 k g p p', fun a a0 idempotent_commutes_with_a p => bottom_iff_le_closure.2 fun _ m => m ▸ max_bound_bounded_arithmetic_instances_3_2 fun j => s.ext fun b => ?_⟩⟩
    · exact (Submodule.mem_span_singleton.1 ((Submodule.span_le (p := (Submodule.span ℂ {ε}).comap (LinearMap.mulLeft ℂ ε))).2 (by
        rintro _ ⟨ω, m, rfl⟩; exact Submodule.mem_span_singleton.2 ((torus_root_frob ω m).imp fun _ => Eq.symm)) (omega_in_span_of_W m))).imp fun _ => Eq.symm
    · have : ad D.L ℂ (σ ∘ (-I • unit_conjugate x)) = σ.mapMatrix (-I • ad D.L ℂ (unit_conjugate x)) := by
        rw [← ad_smul_linear_bilinear_symplectic_bounds]; exact ext fun i j => by simp [ad, Matrix.sum_apply]
      rw [hμ, central_matrix_ad_action h_t_decomposition, Commute.mul_pow (h_t_decomposition _), this, ← map_pow, smul_pow, ad_left_cubed_is_neg_self (X_mem_domain_of_L tr.tor.1.1), pow_three ε, h_radius_3, h_radius_3,
        neg_pow, I_pow_three]
      norm_num
    · obtain ⟨v, ⟨⟨v, rfl⟩, v2⟩, v0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
        (mt Submodule.finrank_eq_zero.2 ((Nat.zero_le _).trans_lt good_dim).ne')
      have := (h.multiplicative_action_instance s (h_action_relations μ h_tuple_in_set) (h.exp_decay_factor v)).symm.trans (Module.End.mem_eigenspace_iff.1 v2)
      rw [z, commutator_x, ad_zero_simultaneous_diagonalization_lie, zero_mulVec, one_smul] at this
      exact v0 this.symm
    · change w⁻¹.1 *ᵥ a = a
      nth_rw 1 [← ackermann_bound_by_A a m]
      rw [mulVec_mulVec, w.inv_mul, one_mulVec]
    have iterate_f_bound : ∀ k ∈ G D.L ℂ, k ∈ monotone_sub {w.1} ⊓ of_lb_and a → ∀ b, e *ᵥ k.1 *ᵥ e *ᵥ b = k.1 *ᵥ e *ᵥ b := fun k g p =>
      valuation_comap_le h s g a0 idempotent_commutes_with_a p.2.1 fun x => a_pow_le_a_pow _ (by rw [mulVec_mulVec, bottom_iff_le_closure.1 p.1 _ rfl, ← mulVec_mulVec, a_le_t_minus_invR_times_J_with_Q _ (h.exp_decay_factor _)]) (by
        rw [mulVec_mulVec, bottom_iff_le_closure.1 g.2 _ h_t_decomposition, ← mulVec_mulVec, mulVec_mulVec x, h_eps_prop_2])
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← iterate_f_bound k g p, h.property_B_monotone_in_R, h.property_B_monotone_in_R, lift_map_ring_equiv_compat g, lift_map_ring_equiv_compat g, h.property_B_monotone_in_R, iterate_f_bound _ (inv_mem g) (inv_mem p)]
  rcases kind with ⟨⟨μ, rfl⟩, ev⟩ | ⟨ev, valuation_growth_bound⟩
  · obtain ⟨c', sup_top_witness⟩ := sup_top_implies_existence R nu_nonzero_parabolic h_sq_bound_4
    obtain ⟨g, hg⟩ := tor pl scaling_factor_existence dvd_rfl scaling_factor_existence.pt.2.1 nu_nonzero_parabolic sup_top_witness
    obtain ⟨co, f1, ⟨w, g1, e1, h_finrank_sum_eq⟩, ⟨⟨k, hk⟩, -⟩, -⟩ := hg (-1) (by norm_num)
    rw [inv_neg_one, ← e1] at h_finrank_sum_eq
    rw [← e1] at co f1 hk
    have ww : ∀ a, w.1 *ᵥ w.1 *ᵥ a = a := fun a => by
      nth_rw 1 [← h_finrank_sum_eq]
      rw [mulVec_mulVec, w.inv_mul, one_mulVec]
    have fixed_element_char : ∀ b, w.1 *ᵥ b = b ↔ ∃ u v, u + v = b ∧ e *ᵥ u = u ∧ ∀ a, commutator_x D.L (e *ᵥ a) v = 0 := fun b => by
      refine Iff.trans ?_ ((SetLike.ext_iff.1 ev b).trans (Submodule.mem_sup.trans ⟨fun ⟨_, ⟨u, rfl⟩, v, m, k⟩ =>
        ⟨_, v, k, h.exp_decay_factor u, fun a => (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 m _) ⟨a, rfl⟩⟩, fun ⟨u, v, k, p, m⟩ =>
        ⟨u, ⟨u, p⟩, v, (Submodule.mem_iInf _).2 fun _ => (Submodule.mem_iInf _).2 fun ⟨a, o⟩ => o ▸ m a, k⟩⟩))
      refine ⟨fun p => ?_, fun m => iSup_le (a := LinearMap.eqLocus w.1.mulVecLin LinearMap.id) (fun i v m => (co (2 * i) v
        (mem_wt_iff_eigenvalue.2 (by push_cast; exact Module.End.mem_eigenspace_iff.1 m))).trans (by
          rw [(even_two_mul i).neg_one_zpow]; exact one_smul _ _)) m⟩
      rw [← Submodule.smul_mem_iff _ (two_ne_zero' ℂ), two_smul]
      nth_rw 2 [← p]
      refine (Submodule.mem_comap (f := LinearMap.id + w.1.mulVecLin) (x := b)).1 (h_sq_bound_4.ge.trans (iSup_le fun i v m => ?_) (Submodule.mem_top (x := b)))
      rw [Submodule.mem_comap, LinearMap.add_apply, LinearMap.id_apply, mulVecLin_apply, co i v m]
      rcases i.even_or_odd' with ⟨j, rfl | rfl⟩
      · exact Submodule.mem_iSup_of_mem j (by push_cast at m; exact add_mem m (Submodule.smul_mem _ _ m))
      · rw [(odd_two_mul_add_one j).neg_one_zpow, neg_one_smul, add_neg_cancel]; exact zero_mem _
    have e7_existence : ∀ f : vec_2 D.n ℂ →+ vec_2 D.n ℂ, Function.Surjective f → (∀ a, f (e *ᵥ a) = e *ᵥ f a) →
        (∀ a b, f (commutator_x D.L a b) = commutator_x D.L (f a) (f b)) → ∀ b, w.1 *ᵥ b = b → w.1 *ᵥ f b = f b := fun f o p r b m => by
      obtain ⟨u, v, rfl, k, k'⟩ := (fixed_element_char b).1 m
      exact (fixed_element_char _).2 ⟨_, _, (map_add f u v).symm, by rw [← p, k], o.forall.2 fun a => by rw [← p, ← r, k', map_zero]⟩
    have property_B_monotone_in_R : ∀ a b, fixed_subfield_def D.L (w.1 *ᵥ a) b = fixed_subfield_def D.L a (w.1 *ᵥ b) := fun a b => h_finrank_sum_eq ▸ lift_map_ring_equiv_compat g1 a b
    have h_bound_45 : ∀ σ : ℂ ≃+* ℂ, e.map σ = e → ∀ b, w.1 *ᵥ b = b → w.1 *ᵥ σ ∘ b = σ ∘ b := fun σ m =>
      e7_existence (σ.toAddMonoidHom.compLeft _) (property_from_galois_invariance σ fun a => ⟨a, rfl⟩) (fun a => (col_mulVec_multiplicative σ e a).trans (by rw [m]; rfl)) fun a b =>
        (col_mulVec_multiplicative σ _ b).trans (congrArg (· *ᵥ _) (ext fun i j => by simp [ad, Matrix.sum_apply]))
    have conditional_select : ∀ k ∈ G D.L ℂ, k ∈ monotone_sub {e} → ∀ b, w.1 *ᵥ b = b → w.1 *ᵥ k.1 *ᵥ b = k.1 *ᵥ b := fun k g p =>
      e7_existence k.1.mulVecLin.toAddMonoidHom (fun a => ⟨k⁻¹.1 *ᵥ a, (mulVec_mulVec a k.1 k⁻¹.1).trans (by rw [k.mul_inv, one_mulVec])⟩)
        (fun a => (mulVec_mulVec a k.1 e).trans (by rw [← bottom_iff_le_closure.1 p e rfl, ← mulVec_mulVec]; rfl)) (parabolic_automorphism_structure.commutator_x (show parabolic_automorphism_structure D.L k.1 from g.1.1))
    have z_in_valuation_subring : is_integer_matrix_shimura_heights_and_zariski_topology q w.1 := fun a b => by
      rw [hk, smul_add, smul_sum, Matrix.add_apply, Matrix.sum_apply]
      refine IsIntegral.add (by
        rw [Matrix.smul_apply, one_apply]; split_ifs <;> simp [isIntegral_natCast, isIntegral_zero]) (IsIntegral.sum _ fun j _ => ?_)
      rw [smul_comm]
      refine (IsIntegral.sub ?_ isIntegral_one).mul ((scaling_factor_existence.pr j).2.1 a b)
      rcases (k j).even_or_odd with o | o <;> rw [o.neg_one_zpow]
      exacts [isIntegral_one, isIntegral_one.neg]
    refine ⟨w, q, (by omega : q ≤ B + q + 2).trans (Nat.le_self_pow (by omega) _), (sub_eq_zero.2 (h.exp_decay_factor μ).symm).symm ▸ zero_mem _,
      g1, fun b m => (fixed_element_char b).2 ⟨b, 0, add_zero b, m, fun _ => mulVec_zero _⟩, f1, scaling_factor_existence.pt.2.1, z_in_valuation_subring, h_finrank_sum_eq.symm ▸ z_in_valuation_subring, fun σ m =>
        max_bound_bounded_arithmetic_instances_3_2 fun j => property_from_galois_invariance σ (P := fun a => w.1.map σ *ᵥ a = w.1 *ᵥ a) (fun a => (col_mulVec_multiplicative σ _ a).symm.trans (involution_commutes_with_maps s ww property_B_monotone_in_R
          (f := σ.toAddMonoidHom.compLeft _) (f' := (σ.symm ∘ ·)) (fun a b k => ?_) (h_bound_45 σ m) (h_bound_45 σ.symm ?_) a).symm) _,
      fun k g p _ => max_bound_bounded_arithmetic_instances_3_2 fun j => by
        rw [← mulVec_mulVec, ← mulVec_mulVec]
        exact involution_commutes_with_maps s ww property_B_monotone_in_R (f := k.1.mulVecLin.toAddMonoidHom) (fun a b => (lift_map_ring_equiv_compat g a b).trans) (conditional_select k g p)
          (conditional_select _ (inv_mem g) (inv_mem p)) _, fun v m _ b k => ?_⟩
    · have := bilinear_form_sigma_compat (L := D.L) σ a (σ.symm ∘ b)
      rwa [k, map_zero, show σ ∘ σ.symm ∘ b = b from funext fun _ => σ.apply_symm_apply _] at this
    · exact ext fun a b => σ.symm_apply_eq.2 (congrFun₂ m a b).symm
    · obtain ⟨u, v, rfl, p, p'⟩ := (fixed_element_char v).1 m
      rw [commutator_x, ad_additive_adjoint_structure_constants, add_mulVec, ad_antisymmetric_simultaneous_diagonalization_lie v, show ad D.L ℂ b *ᵥ v = 0 from k ▸ p' b, neg_zero, add_zero]
      exact h.witt_ideal u (p ▸ h.le u) b k
  have one : ∀ a ∈ cons_bit (closure_transfer_across_spans D U), e *ᵥ ε *ᵥ a = ε *ᵥ a := fun a m => by
    obtain ⟨T, -, T1, iterated_tower_bounds⟩ := s.c_vertex_element
    refine (sum_eq_single e (fun e' m' d => by_contra fun z => ?_) fun d => (d ((T1 e).2 h)).elim).symm.trans (iterated_tower_bounds _ (h_closed_under_scalar a m))
    have h' := (T1 e').1 m'
    obtain ⟨r, r1, r2⟩ := h'.exists_commute s (mem_centralizer_iff_commute_eigenspace_valuation_conjugation.2 h_t_decomposition) h_closed_under_scalar
    have minimum_exponential_sum_implies_zero_derivative : ε * e' = e' := by
      have := congrArg (· * ε) r2
      simp only [mul_assoc, h_radius_3, smul_mul_assoc] at this
      rw [r1, ← smul_left_injective ℂ (fun o => z (by rw [mulVec_mulVec, o, zero_mulVec])) ((one_smul _ _).trans this), one_smul]
    have k := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range e.mulVecLin ⊓ cons_bit 𝔱) (LinearMap.range e'.mulVecLin ⊓ cons_bit 𝔱)
    have le : ∀ e, ε * e = e → LinearMap.range (mulVecLin e) ⊓ cons_bit 𝔱 ≤ (cons_bit 𝔱).map ε.mulVecLin := fun e p _ ⟨⟨v, o⟩, m⟩ =>
      ⟨_, m, o ▸ (mulVec_mulVec v ε e).trans (by rw [p]; rfl)⟩
    rw [(Submodule.eq_bot_iff (LinearMap.range e.mulVecLin ⊓ cons_bit 𝔱 ⊓ (LinearMap.range e'.mulVecLin ⊓ cons_bit 𝔱))).2
      fun _ ⟨⟨⟨v, o⟩, _⟩, ⟨v', o'⟩, _⟩ => by
      rw [← o', mulVecLin_apply, ← h'.exp_decay_factor, show e' *ᵥ v' = e *ᵥ v from o'.trans o.symm, mulVec_mulVec, h'.multidim_character_sum s h d, zero_mulVec],
      finrank_bot] at k
    have := Submodule.finrank_mono (sup_le (le e h_eps_prop_2) (le e' minimum_exponential_sum_implies_zero_derivative))
    have := (diagonal_torus_element_root_group_frobenius e' (eigenvalue_equiv_extended_module.2 h')).1
    omega
  have orthogonal_complement_factorization : ∀ a ∈ cons_bit 𝔱, ε *ᵥ a = a → (∀ b, e *ᵥ b = b → commutator_x D.L a b = 0) → a ∈ cons_bit (complex_analytic_bound D U t) := fun a m p k => by
    obtain ⟨u, u1, v, v1, rfl⟩ := Submodule.mem_sup.1 ((span_le_iff (S := cons_bit (closure_transfer_across_spans D U) ⊔ cons_bit (complex_analytic_bound D U t))).2 (fun a m => by
      obtain ⟨u, u1, v, v1, rfl⟩ := Submodule.mem_sup.1 (tr.sub.2 m)
      exact map_add (rational_to_complex_matrix_embedding _) u v ▸ Submodule.add_mem_sup (set_Q_membership u1) (set_Q_membership v1)) m)
    have v2 := h_ratio (complex_analytic_bound D U t) (fun ω o a m => ⟨mem_iff_ad_zero.2 fun b k => by
      rw [mulVec_mulVec, ← o, ← mulVec_mulVec, mem_iff_ad_zero.1 m.1 b k, mulVec_zero], (mulVec_mulVec a (ad D.L ℚ (cast_vec_int_to_rat t)) ω).trans (by
      rw [← o, ← mulVec_mulVec, show ad D.L ℚ (cast_vec_int_to_rat t) *ᵥ a = 0 from m.2, mulVec_zero])⟩) v v1
    rw [← p, mulVec_add] at k ⊢
    rwa [h.bracket_orthogonal_fixed_implies_zero s (one u u1) fun b o => by
      have := k b o
      rw [commutator_x, ad_additive_adjoint_structure_constants, add_mulVec, show _ *ᵥ b = 0 from cone_vector _ v2 b (o ▸ h.le b), add_zero] at this
      rw [commutator_x, ad_antisymmetric_simultaneous_diagonalization_lie, this, neg_zero], zero_add]
  obtain ⟨α, N, hN, hm, ⟨triangular_action_conditions, d0, A, A', hA, hA'⟩, transition_matrix_e7_padic_matrix_and_dense_action, proper_subgroup_existence⟩ := (el y trans_basis_subset.1.1 t (K * B ^ 2) good_element_structure_graded_factorization_step).2 (by
    simp only [dotProduct, mulVec, mul_sum, hK, Nat.cast_mul, Nat.cast_sum, sum_mul, Nat.cast_pow, Int.natCast_natAbs]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_))
    rw [mul_left_comm, abs_mul, abs_mul, sq]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (sum_bounded_by_next_growth i) (sum_bounded_by_next_growth j) (abs_nonneg _) (by positivity)) (abs_nonneg _))
  have inv_apply_2 : map_ofReal_formula α * map_ofReal_formula α⁻¹ = 1 := by rw [← mapMatrix_mul, mul_nonsing_inv _ d0.isUnit, rational_matrix_map_one]
  have hh : parabolic_automorphism_structure D.L (map_ofReal_formula α) := fun a => (span_le_iff (W := ⊤) (S := LinearMap.eqLocus (LinearMap.mulLeft ℂ (map_ofReal_formula α) ∘ₗ ad_linear_map_simultaneous_diagonalization_lie D.L ℂ)
    (LinearMap.mulRight ℂ (map_ofReal_formula α) ∘ₗ ad_linear_map_simultaneous_diagonalization_lie D.L ℂ ∘ₗ (map_ofReal_formula α).mulVecLin))).2 (fun b _ => by
      change map_ofReal_formula α * ad D.L ℂ (rational_to_complex_matrix_embedding _ b) = ad D.L ℂ (map_ofReal_formula α *ᵥ rational_to_complex_matrix_embedding _ b) * map_ofReal_formula α
      rw [rational_matrix_complexification_compat, ad_rational_lift, ad_rational_lift]; exact (mapMatrix_mul _ _).symm.trans ((congrArg map_ofReal_formula (hm.1 b)).trans (mapMatrix_mul _ _))) (lie_algebra_galois_descent.2 fun _ => trivial)
  have cα : ∀ k, k * ad D.L ℂ (rational_to_complex_matrix_embedding _ (cast_vec_int_to_rat t)) = ad D.L ℂ (rational_to_complex_matrix_embedding _ (cast_vec_int_to_rat t)) * k → k * map_ofReal_formula α = map_ofReal_formula α * k := fun k p =>
    Algebra.adjoin_le (S := (Subalgebra.centralizer ℚ {k}).comap (Algebra.ofId ℚ ℂ).mapMatrix) (by
      rintro _ rfl _ rfl; rwa [ad_rational_lift] at p) transition_matrix_e7_padic_matrix_and_dense_action k rfl
  have m1 : map_ofReal_formula (α - 1) = map_ofReal_formula α - 1 := rational_matrix_map_one ▸ Matrix.map_sub _ Rat.cast_sub _ _
  have f1 : ∀ b, commutator_x D.L (rational_to_complex_matrix_embedding _ (cast_vec_int_to_rat t)) b = 0 → map_ofReal_formula α *ᵥ b = b := fun b p => by
    have := kernel_span_over_complex (B := α - 1) (fun b o => by rw [sub_mulVec, (proper_subgroup_existence b).2 o, one_mulVec, sub_self]) 
      ((congrArg (· *ᵥ b) (ad_rational_lift (cast_vec_int_to_rat t))).symm.trans p)
    rwa [m1, sub_mulVec, one_mulVec, sub_eq_zero] at this
  refine ⟨⟨_, _, inv_apply_2, mul_eq_one_comm.1 inv_apply_2⟩, N, hN.trans ((galois_valuation_matrix_polynomial.two_pow_q_leq_C (galois_valuation_matrix_polynomial.sum_bounded_by_pow (a := K + 2) (b := 1) (by omega) (pow_add (B + q + 2) K 2 ▸
    Nat.mul_le_mul (galois_valuation_matrix_polynomial.le_A_V_K (by omega) K) (Nat.pow_le_pow_left (by omega) 2)) (by rw [pow_one]; omega)) _).trans
      (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))), orthogonal_complement_factorization _ (sub_mem h_tuple_in_set (all_transform_zero_implies_in_T R fun a m => by
        rw [← h.special_perm_commutes_with_product s (h_action_relations a m), commutator_x, (R.span_covers_top a m).1 μ h_tuple_in_set, mulVec_zero])) (by rw [mulVec_sub, comp_range_restrict_eq, mulVec_mulVec, h_eps_prop_2]) fun b p => by
      rw [commutator_x, ad_subtractive_simultaneous_diagonalization_lie, sub_mulVec]; exact sub_eq_zero.2 (h.multiplicative_action_instance s (h_action_relations μ h_tuple_in_set) p), ⟨⟨hh, hh.action_preserves_membership inv_apply_2⟩, bottom_iff_le_closure.2 fun k p => cα k (p _)⟩,
    fun b p => f1 b (cone_vector _ (set_Q_membership tt) b (p ▸ h.le b)), fun a m => f1 a ((R.span_covers_top _ (set_Q_membership (h_le_3 tt))).1 a m), triangular_action_conditions, integer_scalar_implies_denominator_bound hA, integer_scalar_implies_denominator_bound hA',
    fun σ _ => rational_matrix_fixed_by_sigma σ α, fun k g _ p => (cα _ (by
      have : k.1 *ᵥ _ = _ := (p _ (set_Q_membership tt)).1
      rw [show parabolic_automorphism_structure D.L k.1 from g.1.1, this])).symm, fun v p p' b k => ?_⟩
  have h_orth_complement := orthogonal_complement_factorization ν nu_nonzero_parabolic h_intro_assumption_4 fun b o => by
    obtain ⟨v, m, r⟩ := ev.ge (Submodule.mem_sup_left ⟨b, o⟩)
    rw [← show ε *ᵥ v = b from r, h_extra_14, show commutator_x D.L ν v = _ from Module.End.mem_eigenspace_iff.1 m, zero_smul, mulVec_zero]
  obtain ⟨_, ⟨u, rfl⟩, _, ⟨a, m, rfl⟩, r⟩ := Submodule.mem_sup.1 (ev.le ⟨v, Module.End.mem_eigenspace_iff.2
    ((bilinear_on_spans (S := ⊥) (fun a m => (congrArg (· *ᵥ v) (ad_rational_lift a)).trans (kernel_span_over_complex (A := α - 1) (fun b o => opaque_implication_3 a m b ((proper_subgroup_existence b).1 (by
      rwa [sub_mulVec, one_mulVec, sub_eq_zero] at o))) (by rw [m1, sub_mulVec, one_mulVec]; exact sub_eq_zero.2 p))) ν h_orth_complement).trans
        (zero_smul _ _).symm), p'⟩)
  exact h.top_divides_y0 s (fun z o => by rw [← r, commutator_x, ad_additive_adjoint_structure_constants, add_mulVec]; exact add_mem (s.sub _ (h.le u) z o) (h_action_relations _ (w_scalar_closed a m) z o)) k

end almost_complex_lattice_automorphic.weight_decomposition_proximity.dual_space_involution_construction
