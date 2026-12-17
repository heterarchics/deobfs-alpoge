import Proofs.abelian_variety_heights_2
import Proofs.padic_height_bounds_2
set_option autoImplicit false

noncomputable section
namespace theta_abelian_variety_heights.P
open CategoryTheory AlgebraicGeometry galois_stabilizer_arithmetic group_action_lifting.T ring_automorphism_lifting.K vanishing_ideal_cone_geometry generic_point_structure lattice_reindexing_linear_maps lattice_reindexing_linear_maps.finite_cover_structure Matrix Module Additive NumberField
open bounded_height_framework_2.gaussian_theta_transformations (proper_integral_group_scheme)

theorem bad_set_complement.holds_operator_norm_indicator_properties {K : intermediate_field_Q_abelian_variety_classification} {A : proper_integral_group_scheme K} (g : stabilizer_of_intermediate_field K) (P : theta_abelian_variety_heights.ratio_in_submodule A) : g • up A P = up A P := axiom_bundle.valuation_ring_structure.ext (by
  show Spec.map (CommRingCat.ofHom (g.1 : Q →+* Q)) ≫ Spec.map (CommRingCat.ofHom (algebraMap K Q)) ≫ (toMul P).left =
    Spec.map (CommRingCat.ofHom (algebraMap K Q)) ≫ (toMul P).left
  rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, axiom_bundle.galois_aut_compatible])

theorem option_condition (growack_function_properties_holds : theta_abelian_variety_heights.growack_function_properties) (hk : theta_abelian_variety_heights.tensor_extension_with_matrix_compatibility) (main_theorem_galois_action_invariance : theta_abelian_variety_heights.galois_action_invariance) (independence_preservation_under_ring_equivalence : theta_abelian_variety_heights.independence_preservation_under_equiv) (matrix_factorization_consequence : theta_abelian_variety_heights.transcendence_basis_extension_main) (main_result_3_2 : theta_abelian_variety_heights.good_height_property) (eigenvector_derivation : theta_abelian_variety_heights.morphism_compatibility_theta_abelian_variety_heights) (ind : theta_abelian_variety_heights.class_induction_statement) (pushforward_lattice_stability_instance : theta_abelian_variety_heights.pushforward_lattice_stability) (gen : theta_abelian_variety_heights.property_extension)
    (base_iteration_existence_corollary : theta_abelian_variety_heights.base_iteration_existence) (rat : theta_abelian_variety_heights.homomorphism_height_bound) : theta_abelian_variety_heights.sum_log_norm_bound_theta_abelian_variety_heights := by
  intro K _ A m c s hA t H t0 ge derivation_ideal_power
  obtain ⟨⟨L, hL⟩, T, _, x, τ, ρ, pt⟩ := matrix_factorization_consequence _ s.e s.W s.κ s.ε s.θ s.ex_mem_degree_sum
  have ex_mem_degree_sum := base_iteration_existence_corollary K A m c s T x τ ρ pt hA
  obtain ⟨ψ, e1, -, phi_preserves_sum_condition, -⟩ := eigenvector_derivation K A m c s
  obtain ⟨F, hF⟩ := ind K A m c s T x τ ρ pt
  obtain ⟨choice_I2_lower_bound, choice_alpha_exponential_bound, -, choice_K_times_bound_choice_cardinality_bounds_2, -⟩ := hF (ψ 4) (e1 4).1
  obtain ⟨c1, c2, matrix_divisibility_implies_subspace_preservation, -⟩ := (main_result_3_2 K A m c).2.2 s.y s.emb.main_result_3_2
  obtain ⟨N, theta_nonvanishing_bound, s_eq_lam, hN⟩ := main_theorem_galois_action_invariance _ T _ s.k _ _ x _ τ ex_mem_degree_sum K (main_structure_unitary_approximation_setup A) (fun γ => DistribMulAction.toAddEquiv (main_structure_unitary_approximation_setup A) (implies_4 le_rfl γ)) (F (ψ 4))
    (up A '' {P | c.callahan_height P ≤ t}) (17 * t) H (choice_K_times_bound_choice_cardinality_bounds_2 phi_preserves_sum_condition) (mul_nonneg (by norm_num) t0) derivation_ideal_power (by
      rintro _ ⟨P, hP, rfl⟩
      obtain ⟨r1, r2⟩ := rat K A m c s T x τ ρ pt (ψ 4) (e1 4).1 _ 1 choice_I2_lower_bound (e1 4).2 P
      have hP' : c.callahan_height P ≤ t := hP
      rw [Nat.cast_one] at r2
      exact ⟨fun γ => bad_set_complement.holds_operator_norm_indicator_properties _ P, r1, r2.trans (by linarith)⟩)
  obtain ⟨S, s1, s2⟩ := bad_set_complement.projected_sym_set K N theta_nonvanishing_bound
  refine ⟨S, fun w hw γ hγ ⟨p, hp, e, h1, h2⟩ n P hn hP => ?_, ?_⟩
  · obtain ⟨v, v1, v2, v3⟩ := bad_set_complement.index_to_variable e
    have nd : ∀ n : ℕ, (n : 𝓞 K) ∉ w.asIdeal → ¬ p ∣ n := fun n a d => a ((h1 _).2 (by simpa using (v3 n).1 d))
    obtain ⟨σ, hσ⟩ : ∃ σ : Q ≃ₐ[K] Q, σ = AlgEquiv.ofRingEquiv (f := γ.toRingEquiv) hγ := ⟨_, rfl⟩
    have key : ∀ P' ∈ AddSubgroup.closure {P' | ∃ (f : has_injective_code A) (b : main_structure_unitary_approximation_setup A) (n' : ℕ), IsMonHom f ∧ b ∈ epsilon_closure s.y (AddSubgroup.closure (up A '' {P | c.callahan_height P ≤ t})) ∧
        ¬ p ∣ n' ∧ n' • b = 0 ∧ P' = push f b}, implies_4 le_rfl σ • P' = P' := fun P' h => by
      induction h using AddSubgroup.closure_induction with
      | mem _ h =>
        obtain ⟨f, b, n', f1, box_power, box_scalar_multiple, card_le_two_pow_threshold, rfl⟩ := h
        have complex_expression_le_bound : implies_4 le_rfl σ • b = b := hN v v1 ((v3 N).2 (nd N (s1 w hw))) σ n' b (fun z a => by rw [v2] at a ⊢; rw [hσ]; exact h2 z a) ((v3 n').2 box_scalar_multiple) card_le_two_pow_threshold
          (((independence_preservation_under_ring_equivalence (main_structure_unitary_approximation_setup A) _ _ s.y (x ∘ F (ψ 4)) σ.toRingEquiv (DistribMulAction.toAddEquiv (main_structure_unitary_approximation_setup A) (implies_4 le_rfl σ)) (fun a => ⟨c1 a, (ex_mem_degree_sum.ext L hL).ne _⟩) c2 choice_alpha_exponential_bound
            (matrix_divisibility_implies_subspace_preservation (implies_4 le_rfl σ))).1 _).2 box_power)
        rw [← (pushforward_lattice_stability_instance K A m c s f f1).2.1, complex_expression_le_bound]
      | zero => exact smul_zero _
      | add _ _ _ _ a b => rw [smul_add, a, b]
      | neg _ _ a => rw [smul_neg, a]
    have := key P (gen K A m c s _ ge p n hp.out (nd n hn) P hP)
    rw [hσ] at this
    exact this
  · exact bad_set_complement.le_of_le_default _ _ _ _ _ finrank_pos s.fd.2 (growack_function_properties_holds.1 1 5 _ _ (by decide) (lt_ack_right 5 A.dim).le) (le_trans (le_add_left (by decide)) (growack_function_properties_holds.2.1 5 _))
      ((growack_function_properties_holds.2.2.1 5 _ _ le_rfl).trans ((growack_function_properties_holds.2.2.2.2.1 _ (by decide) _ (ack_pos 5 A.dim)).trans (bad_set_complement.ack_lower_bound_double_g A.dim))) H t _ _
      ((hk _ Unit _ 0).1.trans (derivation_ideal_power 0 Fin.elim0)) t0 s_eq_lam s2

end theta_abelian_variety_heights.P
