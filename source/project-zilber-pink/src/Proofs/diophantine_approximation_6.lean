import Proofs.siegel_parabolic_covering_3
import Proofs.lifting_condition_fixed_pt

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.siegel_parabolic_covering
open Matrix Complex matrix_quadratic_form_bounds MvPolynomial good_triples_height.siegel_parabolic_covering
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem opaque_diophantine_approximation_result (f_i_nonzero : height_machine_full_bundle) (m1 : seminorm_axioms) (double_poly_map : symplectic_embedding_axioms) (ad_J_is_idempotent_cubed : orbit_decomposition_axioms) (galois_division_valuation : complex_conjugation_axioms) (transfer_integral_closure : orbit_stabilizer_axioms) (galois_analytic_div : symplectic_action_axioms_theta_series_lie_algebra) (pu : rational_pullback_bounds_axioms) (tr : transfer_principle_theta_series_lie_algebra)
    (bound_iterated : germ_valuation_axioms) (hb : measurable_bounded_measurable_bounded_integrability) (monomial_to_poly : theta_series_lie_algebra.m_property) (weighted_matrix_sum : transcendence_rank_stratification_properties) (main_bounded_result : main_conjecture_unfolded) {g r M N : ℕ} {c : ℝ} {𝒯 : Finset (Finset (separating_model_data g M))}
    (G : good_function_structure_probabilistic_independence_bounds g M c 𝒯) (triangular_action_conditions : 0 < N) (dvd_map : N ∣ M) (D : cell_lifting_data g r M ⊥)
    (sp : F.Spec (extended_siegel_domain g r) D.θ D.is_toric_image_set D.closure_transfer_across_spans D.bound_predicate (ex (1 / (2 * M ^ 2)))) {Γ : Subgroup (multiplicative_submultiplicative (g + r))}
    (h1 : ∀ γ ∈ Γ, fixes_low_vectors γ) (hN : ∀ γ : multiplicative_submultiplicative (g + r), fixes_low_vectors γ → (∀ i j, (N : ℤ) ∣ (γ.1 - 1) i j) → γ ∈ Γ) :
    F.ring_like_structure_on_relation (extended_siegel_domain g r) D.theta_specialization = F.ring_like_structure_on_relation (extended_siegel_domain g r) (F.theta_specialization (co M)) ∧ lifting_condition_growth_bounds_and_lifting (extended_siegel_domain g r) (extended_siegel_domain g r) (co M) (scaled_matrix (N : ℚ)⁻¹)
      D.is_toric_image_set (forms_eq_reference Γ) (is_congruent_subgroup_image Γ) (gamma_equivalence Γ) {Y | ∃ 𝔥 T, good_sequence_properties 𝔥 T ∧ Y = shifted_set 𝔥 T} := by
  have H : derivation_basis_structure := ⟨f_i_nonzero.gram_det_bounds, f_i_nonzero.diff_order_2, m1, double_poly_map, ad_J_is_idempotent_cubed, galois_division_valuation⟩
  have hΓ : is_arithmetically_defined Γ := ⟨h1, N, triangular_action_conditions, hN⟩
  have hM : 0 < M := G.compatible_structure_canonical_family.1
  have s0 := D.symm
  have graded_alg_hom_iterated := hb g r M c 𝒯 G
  obtain ⟨⟨hl_bound, md'⟩, -⟩ := monomial_to_poly g r M c 𝒯 G
  have n : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 triangular_action_conditions.ne'
  have i_two_ge_one := graded_scaling_inverse (g := g) (r := r) (inv_mul_cancel₀ n)
  have inv_gamma_mul_eq_one := graded_scaling_inverse (g := g) (r := r) (mul_inv_cancel₀ n)
  have submatrix_2 := fun t T (h : T ∈ extended_siegel_domain g r) => (H.scaling_preserves_structure_properties t h).1
  have u0 : ∀ 𝔥 : Lie (g + r), pair_well_formed g ⊥ ≤ 𝔥 := fun 𝔥 => LieSubalgebra.lieSpan_le.2 (by
    rintro _ ⟨S, h, rfl⟩
    rw [(Submodule.mem_bot ℚ).1 h]; simp)
  have e_map_i_idempotent : F.ring_like_structure_on_relation (extended_siegel_domain g r) D.theta_specialization = F.ring_like_structure_on_relation (extended_siegel_domain g r) (F.theta_specialization (co M)) := (funext fun W => propext (by
    have := ((weighted_matrix_sum g r M c 𝒯 G ⊥ D).2.1 ⊤).2.1 W
    rw [Subfield.coe_top] at this
    refine this.trans (and_iff_left_of_imp fun cl T t => ?_)
    rw [(((transfer_integral_closure g r).2.2 T (v_subset_x cl t)).2.2.2.2.2 ⊥ s0).2.2.2]
    rintro _ ⟨S, h, rfl⟩
    obtain rfl : S = 0 := by simpa [extend_scalars_submodule_theta_series_lie_algebra] using h
    simpa [corner_pair] using t))
  obtain ⟨-, e2, -⟩ := dimension_invariance_under_equal_closure e_map_i_idempotent D.is_toric_image_set
  have p_lifts_to_ring : ∀ δ ∈ star_preserves_lie_bracket g r M, ∃ γ ∈ Γ, ∀ T ∈ extended_siegel_domain g r, scaled_matrix (N : ℚ)⁻¹ (multiplicative_action_instance γ.1 T) = multiplicative_action_instance δ.1 (scaled_matrix (N : ℚ)⁻¹ T) := by
    have k : ∀ δ : multiplicative_submultiplicative (g + r), fixes_low_vectors δ → approx_mod_integer (2 * M) (submatrix_top_left_sum_type δ.1) 1 →
        ∃ γ ∈ Γ, ∀ T ∈ extended_siegel_domain g r, scaled_matrix (N : ℚ)⁻¹ (multiplicative_action_instance γ.1 T) = multiplicative_action_instance δ.1 (scaled_matrix (N : ℚ)⁻¹ T) := fun δ p h => by
      obtain ⟨γ₀, b, κ, d⟩ := H.c_vertex_element p
      obtain ⟨γ, e, k⟩ := H.lift N d
      exact ⟨γ, hN γ e.h_fixes_low_vectors (k (poly_q.rel_dvd_of_dvd (dvd_map.mul_left 2) (H.top_left_block_equals_original d ▸ h))), fun T t => H.opaque_ext_implies_bound triangular_action_conditions d e t⟩
    intro δ hδ
    rcases (graded_alg_hom_iterated.gamma_component_divisibility δ hδ).1 with h | ⟨rfl, h⟩
    · exact k δ ((graded_alg_hom_iterated.mem δ).1 hδ).1 h
    · let m : multiplicative_submultiplicative (g + 0) := ⟨-1, SymplecticGroup.neg_mem (Submonoid.one_mem _)⟩
      obtain ⟨γ, x, y⟩ := k (m * δ) (fun j => j.elim0) fun i j => by
        have e : (submatrix_top_left_sum_type (m * δ).1 - 1) i j = -(submatrix_top_left_sum_type δ.1 - -1) i j := by
          simp [m, submatrix_top_left_sum_type]; ring
        rw [e]; exact (h i j).neg_right
      refine ⟨γ, x, fun T t => ?_⟩
      rw [y T t, H.bounded_mul_F (fun j => j.elim0) (fun j => j.elim0) (submatrix_2 _ T t), action_via_norm m.1,
        show omega_is_good m.1 = -1 by rw [← poly_q.ring_hom_one_matrix_quadratic_form_bounds_2, ← poly_q.norm_neg_lie_ideal_classification_and_cocycle]]
      exact ((H.choice_q_H_pi_bound _).2.2.1 _).2
  have proper_subgroup_existence : ∃ S : Set (multiplicative_submultiplicative (g + r)), S.Finite ∧ ∀ γ ∈ Γ, ∃ γ' ∈ S, γ' ∈ Γ ∧
      γ'⁻¹ * γ ∈ span_implies H fun T => co M (scaled_matrix (N : ℚ)⁻¹ T) := by
    obtain ⟨S, element_of_S_j, ad_scaling_real_extended⟩ := finite_transversal (g := g) (r := r) (N * N) (Nat.mul_pos triangular_action_conditions triangular_action_conditions) fixes_low_vectors
    obtain ⟨S', rp'⟩ := graded_alg_hom_iterated.fin
    have : ∀ δ : multiplicative_submultiplicative (g + r), ∃ γ : multiplicative_submultiplicative (g + r), fixes_low_vectors δ → fixes_low_vectors γ ∧
        ∀ T ∈ extended_siegel_domain g r, scaled_matrix (N : ℚ)⁻¹ (multiplicative_action_instance γ.1 T) = multiplicative_action_instance δ.1 (scaled_matrix (N : ℚ)⁻¹ T) := fun δ => by
      by_cases p : fixes_low_vectors δ
      · obtain ⟨γ₀, b, κ, d⟩ := H.c_vertex_element p
        obtain ⟨γ, e, -⟩ := H.lift N d
        exact ⟨γ, fun _ => ⟨e.h_fixes_low_vectors, fun T t => H.opaque_ext_implies_bound triangular_action_conditions d e t⟩⟩
      · exact ⟨1, fun q => absurd q p⟩
    choose u hu using this
    refine finite_coset_selection (element_of_S_j.image2 (fun a b => a * u b) S'.finite_toSet) fun γ m => ?_
    obtain ⟨γ', a, b, d, -⟩ := ad_scaling_real_extended γ (hΓ.1 γ m)
    have perm_cond_apply := fixes_low_vectors.mul (fixes_low_vectors.action_preserves_membership b) (hΓ.1 γ m)
    obtain ⟨δ, p, k⟩ := H.drop triangular_action_conditions perm_cond_apply d
    obtain ⟨δ', x, y, w⟩ := (rp' δ p).2
    refine ⟨_, Set.mem_image2_of_mem a x, ?_⟩
    rw [_root_.mul_inv_rev, mul_assoc]
    refine ⟨fixes_low_vectors.mul (fixes_low_vectors.action_preserves_membership (hu δ' y).1) perm_cond_apply, fun T t => ?_⟩
    have t1 := H.action_preserves_parabolic (fixes_low_vectors.action_preserves_membership (hu δ' y).1) (H.action_preserves_parabolic perm_cond_apply t)
    have := (hu δ' y).2 _ t1
    rw [(H.action_inverse_id (hu δ' y).1 (H.action_preserves_parabolic perm_cond_apply t)).1, k T t] at this
    have q := ((graded_alg_hom_iterated.mem _).1 w).2 _ (submatrix_2 (N : ℚ)⁻¹ T t)
    rwa [H.bounded_mul_F p (fixes_low_vectors.action_preserves_membership y) (submatrix_2 _ T t), this, (H.action_inverse_id y (submatrix_2 _ _ t1)).2, ← H.bounded_mul_F perm_cond_apply (fixes_low_vectors.action_preserves_membership (hu δ' y).1) t] at q
  obtain ⟨e, e0, holds_quadratic_form_packing_bounds⟩ := wt H f_i_nonzero.power_existence_subgroups G.compatible_structure_canonical_family (θ := fun T => co M (scaled_matrix (N : ℚ)⁻¹ T)) fun T t x => by
    rw [co_none_eq bound_iterated (submatrix_2 _ T t), (H.scaling_preserves_structure_properties _ t).2.1]
  have s1 : ∀ S', D.is_toric_image_set S' ↔ ∃ Y ∈ {Y | ∃ 𝔥 T, good_sequence_properties 𝔥 T ∧ Y = shifted_set 𝔥 T}, S' = up (extended_siegel_domain g r) (co M) (scaled_matrix (N : ℚ)⁻¹) Y := by
    intro S'
    constructor
    · rintro ⟨𝔥, T, a, -, rfl⟩
      obtain ⟨witness_lie, x, y⟩ := scaling_preserves_lie_structure H transfer_integral_closure pu N a
      refine ⟨_, ⟨witness_lie, _, x, rfl⟩, ?_⟩
      rw [up_image_equals_image_set H graded_alg_hom_iterated fun T t => submatrix_2 _ T t.1, ← y, Set.image_image]
      simp only [i_two_ge_one, Set.image_id']
    · rintro ⟨_, ⟨𝔥, T, a, rfl⟩, rfl⟩
      obtain ⟨witness_lie, x, y⟩ := scaling_preserves_lie_structure H transfer_integral_closure pu (N : ℚ)⁻¹ a
      exact ⟨witness_lie, _, x, u0 _, by rw [up_image_equals_image_set H graded_alg_hom_iterated fun T t => submatrix_2 _ T t.1, y]⟩
  obtain ⟨τ, hτ⟩ := (f_i_nonzero.complexification_tensor_lift g).2.2.2
  obtain ⟨𝔭, -, hp⟩ := (transfer_integral_closure g r).2.1
  obtain ⟨p1, p2, two_pow_le_ack_three⟩ := hp _ (H.lift_zero_mem hτ 0 isSymm_zero)
  refine ⟨e_map_i_idempotent, lifting_condition_main f_i_nonzero.height_bound_implies_2 f_i_nonzero.valuation_bounds_3 tr (a := fun γ : multiplicative_submultiplicative (g + r) => multiplicative_action_instance γ.1) (Γ := Γ) (σ := scaled_matrix (N : ℚ)⁻¹) (R := gamma_equivalence Γ)
    (f_i_nonzero.dimension_equals_height _ _ _ _ _ md').1 (e2 (f_i_nonzero.gaussian_sum_period_domain_2 _ _ _ _ _ _ _ _ _ D.model sp).1) md'.ne
    (submatrix_2 _) ((s1 _).2 ⟨_, ⟨𝔭, _, p1, p2.symm⟩, rfl⟩)
    (fun T t => ⟨poly_q.gl_rep_one H.choice_q_H_pi_bound T, fun γ a => ⟨H.action_preserves_parabolic (hΓ.1 γ a) t, fun δ b => H.bounded_mul_F (hΓ.1 γ a) (hΓ.1 δ b) t⟩⟩)
    (fun _ _ _ => Iff.rfl) (fun γ a W h => scaled_preimage_closure_membership H bound_iterated graded_alg_hom_iterated hM dvd_map (hΓ.1 γ a) h)
    (proper_subgroup_existence.imp fun S h => ⟨h.1, fun γ a => (h.2 γ a).imp fun _ b => ⟨b.1, b.2.1, b.2.2.2⟩⟩) (fun p a q b h => ?_) ?_ ?_
    {Y | ∃ 𝔥 T, good_sequence_properties 𝔥 T ∧ Y = shifted_set 𝔥 T} ?_ (fun S => ⟨?_, ?_⟩) fun S' _ => s1 S'⟩
  · obtain ⟨δ, x, y⟩ := graded_alg_hom_iterated.sep _ (submatrix_2 _ p a) _ (submatrix_2 _ q b) h
    obtain ⟨γ, u, w⟩ := p_lifts_to_ring δ x
    exact ⟨γ, u, by rw [← inv_gamma_mul_eq_one q, y, ← w p a, inv_gamma_mul_eq_one]⟩
  · rintro _ ⟨k, s, f, hf, rfl⟩
    have inv_apply_2 : structure_involution_properties Γ k (∑ μ ∈ s, f μ) := fun γ a T t => by
      simp only [Finset.sum_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun μ m => (hf μ m).inv γ a T t
    refine ⟨?_, fun γ a T t h => by rw [inv_apply_2 γ a T t, h, mul_zero]⟩
    have w := pow_preserves_growth_class full_space_dense (d := 0) (linear_map_preserves_growth_class (Q := Set.univ) (LinearMap.funLeft ℂ ℂ (scaled_matrix N))
      (fun μ _ f h => (h.scaled_matrix H N).shifted_set trivial)
      (Submodule.sum_mem _ fun μ m => (subgroup_property_doubling H G hΓ (hf μ m)).shifted_set trivial)) e
    generalize ∑ μ ∈ s, f μ = F at inv_apply_2 w
    have := teichmuller_downward (σ := scaled_matrix (N : ℚ)⁻¹) (submatrix_2 _) (zero_locus_finite_siegel_parabolic_covering bound_iterated main_bounded_result G graded_alg_hom_iterated w fun T t T' t' s hs => by
      obtain ⟨δ, x, rfl⟩ := graded_alg_hom_iterated.sep T t T' t' ⟨s, fun z => md'.ne T' t' (by rw [hs, z, zero_smul]), hs⟩
      obtain ⟨γ, u, y⟩ := p_lifts_to_ring δ x
      have one_le_y_x := y _ (submatrix_2 N T t)
      rw [i_two_ge_one] at one_le_y_x
      have := holds_quadratic_form_packing_bounds γ (hΓ.1 γ u) (fun T t => by rw [y T t]; exact ((graded_alg_hom_iterated.mem δ).1 x).2 _ (submatrix_2 _ T t)) _ (submatrix_2 N T t) s
        (by rw [one_le_y_x, i_two_ge_one, hs])
      change F _ ^ e = _ * F _ ^ e
      rw [← one_le_y_x, inv_gamma_mul_eq_one, inv_apply_2 γ u _ (submatrix_2 N T t), mul_pow, ← pow_mul, mul_comm k, pow_mul, ← this, ← pow_mul]
      congr 2; ring)
    convert this using 1
    refine Set.ext fun T => and_congr_right fun t => ?_
    simp [submatrix_2 _ T t, inv_gamma_mul_eq_one, e0.ne']
  · rintro _ ⟨k, P, hP, -, rfl⟩
    have w := pow_preserves_growth_class nonneg_trace_set_dense (d := 0) (homogeneous_eval_preserves_growth_class nonneg_trace_set_dense (d := 0) (x := fun T => co M (scaled_matrix (N : ℚ)⁻¹ T))
      (fun x => ((co_is_approximation H bound_iterated G graded_alg_hom_iterated x).scaled_matrix H _).shifted_set (scaled_gram_matrix_nonneg_trace _ _)) hP) (2 * e)
    rw [mul_one, mul_assoc] at w
    obtain ⟨j, F, a, b, d⟩ := norm_exp_lam_k H G.compatible_structure_canonical_family hΓ.1 proper_subgroup_existence nonneg_trace_set_dense (d := 0) w fun γ m T t => by
      obtain ⟨s, -, hs⟩ : valid_params_probabilistic_independence_bounds (co M (scaled_matrix (N : ℚ)⁻¹ T)) (co M (scaled_matrix (N : ℚ)⁻¹ (multiplicative_action_instance γ.1 T))) := m.2 T t
      have := poly_q.aeval_homogeneous_scaling_rank_dimension_growth hP (RingHom.id ℂ) s (co M (scaled_matrix (N : ℚ)⁻¹ T))
      change eval _ P ^ _ = _ * eval _ P ^ _
      rw [pow_mul _ e, ← holds_quadratic_form_packing_bounds γ m.1 m.2 T t s hs, hs, ← pow_mul, mul_comm _ k, pow_mul s, ← mul_pow]
      exact congrArg (· ^ _) this
    obtain ⟨s, u, x, rfl⟩ := split H hΓ.1 a (fun μ h => h.1) b
    exact ⟨_, ⟨_, s, u, fun μ m => (x μ m).2.1.four_point_cayley_matrix H f_i_nonzero.quad_norm_bound G.compatible_structure_canonical_family (x μ m).1 (x μ m).2.2, rfl⟩,
      fun T t => (d T t).trans (by simp [e0.ne'])⟩
  · rintro _ ⟨𝔥, T, a, rfl⟩
    exact ⟨fun _ h => h.1, fun γ m => let ⟨witness_lie, x, y⟩ := domain_equiv_map_iff H f_i_nonzero.equivariance_axiom galois_analytic_div (hΓ.1 γ m) a; ⟨witness_lie, _, x, y⟩⟩
  · rintro ⟨𝔥, ⟨T, t⟩, rfl⟩
    obtain ⟨-, -, x, -, y, -⟩ := (transfer_integral_closure g r).2.2 T t.1
    obtain ⟨witness_lie, a, b⟩ := y 𝔥 t
    exact ⟨_, ⟨witness_lie, T, a, rfl⟩, by rw [(x witness_lie a).2, b]⟩
  · rintro ⟨_, ⟨𝔥, T, a, rfl⟩, rfl⟩
    have := (((transfer_integral_closure g r).2.2 T a.1).2.2.1 𝔥 a).2
    exact ⟨𝔥, ⟨T, this ▸ ⟨a.1, by rw [sub_self]; exact zero_mem _⟩⟩, by rw [this]⟩

end theta_series_lie_algebra.siegel_parabolic_covering
