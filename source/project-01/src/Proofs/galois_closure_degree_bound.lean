import Proofs.modular_symbol_congruence

namespace matrix_quadratic_forms_2

open ring_automorphism_lifting.K galois_stabilizer_arithmetic axiom_bundle group_action_lifting.T vanishing_ideal_cone_geometry generic_point_structure lattice_reindexing_linear_maps lattice_reindexing_linear_maps.finite_cover_structure Matrix Module

open Polynomial IntermediateField in
private theorem galois_closure_degree_bound_matrix_quadratic_forms_2 (F : field_structure_def) [NumberField F] :
    ∃ (L : field_structure_def) (_ : NumberField L) (_ : IsGalois ℚ L), F ≤ L ∧ finrank ℚ L ≤ (finrank ℚ F).factorial := by
  classical
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ F
  have int : IsIntegral ℚ α := .of_finite ℚ α
  have sep := (minpoly.irreducible int).separable
  have := adjoin_rootSet_isSplittingField (IsAlgClosed.splits ((minpoly ℚ α).map (algebraMap ℚ algebraic_closure_Q_galois_stabilizer_arithmetic)))
  have := IsSplittingField.finiteDimensional (adjoin ℚ ((minpoly ℚ α).rootSet algebraic_closure_Q_galois_stabilizer_arithmetic)) (minpoly ℚ α)
  have : Fact ((minpoly ℚ α).map (algebraMap ℚ algebraic_closure_Q_galois_stabilizer_arithmetic)).Splits := ⟨IsAlgClosed.splits _⟩
  refine ⟨adjoin ℚ ((minpoly ℚ α).rootSet algebraic_closure_Q_galois_stabilizer_arithmetic), {}, .of_separable_splitting_field sep, ?_, ?_⟩
  · refine (lift_top ℚ F).ge.trans ?_
    rw [← hα, lift_adjoin_simple, adjoin_simple_le_iff]
    exact subset_adjoin _ _ ((mem_rootSet_of_ne (minpoly.ne_zero int)).2 (minpoly.aeval_algHom _ F.val α))
  · rw [(IsSplittingField.algEquiv _ (minpoly ℚ α)).toLinearEquiv.finrank_eq, ← Polynomial.Gal.card_of_separable sep]
    refine (Nat.card_le_card_of_injective _ (Polynomial.Gal.galActionHom_injective _ algebraic_closure_Q_galois_stabilizer_arithmetic)).trans ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, card_rootSet_eq_natDegree sep this.1]
    exact Nat.factorial_le (minpoly.natDegree_le α)

variable {K : field_structure_def} [NumberField K] {A : proper_integral_group_object_galois_stabilizer_arithmetic K} {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {g k N : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}
  {j : V (Fin g) →+ low_rank_decomposition_circuit_complexity_encoding_3 A e}

theorem galois_closure_modular_function_field (t : periodicity_data_structure A Ω j) (k₀ : k ≠ 0) (exponent : ∀ l, j (k • lattice_span l) = 0) (N₀ : N ≠ 0) (z_sub_x_ne_zero : 8 ∣ N) :
    ∃ (L : field_structure_def) (_ : NumberField L) (_ : IsGalois ℚ L), K ≤ L ∧
      finrank ℚ L ≤ (((4 * N ^ 2 * k) ^ (2 * g)).factorial * finrank ℚ K * 16).factorial ∧
      ∀ (σ : RingAut ℂ) (hσ : ∀ z ∈ K, σ (e z) = e z), (∀ z ∈ L, σ (e z) = e z) → ∀ a a', IsRat a →
        conjugate_clm A hσ (j a) = j a' → ∃ t : ℂ, σ ∘ evaluation_2 N Ω ((N : ℝ) • a) = t • evaluation_2 N Ω ((N : ℝ) • a') := by
  have s := t.sg
  obtain ⟨ε, hε⟩ := lattice_reindexing_linear_maps.K.exists_rational_lift_of_complex_ex e
  obtain ⟨_, _, X, π, sc_iterate_predicate, rfl, hπ⟩ := existence_of_number_field_model t hε
  have T₀ : 4 * N ^ 2 * k ≠ 0 := by positivity
  have fin := lie_adjugation_intertwining.nsmul_hom_kernel_is_finite vanishing_ideal_cone_geometry.summand_weight A T₀
  obtain ⟨L₁, _, le₁, neg_log_V1_weight, spec_map_compat⟩ := discriminant_bound_number_field.torsion_extension_criterion
    (DistribMulAction.toAddMonoidEnd (stabilizer_of_intermediate_field K) (axiom_bundle.main_structure_unitary_approximation_setup A)) fin (vanishing_ideal_cone_geometry.summand_weight _ A _ T₀).2.le (lie_adjugation_intertwining.finite_set_fixed_point_via_finset fin)
  obtain ⟨L₂, _, le₂, root, neg_log_V2_weight, -⟩ := discriminant_bound_number_field.root_of_unity_extension (K := L₁) (ζ := ε (1 / 8)) (N := 16) (by decide)
    (e.injective (by rw [map_pow, hε, map_one, ← zpow_natCast, ← ex_mul_pow,
      approximation_hypotheses_valuation_definitions.ex_periodic_mod_two (t := 0) 1 (by push_cast; ring), approximation_hypotheses_valuation_definitions.ex_zero]))
  obtain ⟨L, _, _, h_le_scaled, h_torsion_bound_3⟩ := galois_closure_degree_bound_matrix_quadratic_forms_2 L₂
  rw [t.dim] at neg_log_V1_weight
  refine ⟨L, ‹_›, ‹_›, le₁.trans (le₂.trans h_le_scaled), h_torsion_bound_3.trans (Nat.factorial_le
    (neg_log_V2_weight.trans (Nat.mul_le_mul_right _ neg_log_V1_weight))), fun σ hσ hL a a' r p => ?_⟩
  obtain ⟨γ, hγ⟩ := ring_aut_extends_to_group_action e hσ
  replace hL (z) (m : z ∈ L₂) : γ.1 z = z := e.injective ((hγ z).symm.trans (hL z (h_le_scaled m)))
  have inj := axiom_bundle.map_injective_for_fields A (i := algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic) e rfl
  have act (Q : axiom_bundle.main_structure_unitary_approximation_setup A) : conjugate_clm A hσ (axiom_bundle.valuation_ring_structure.map A e rfl Q) = axiom_bundle.valuation_ring_structure.map A e rfl (γ • Q) :=
    (lie_algebra_slice_axioms_bundle.module_map_composition_commutes rfl _ _ (ring_aut_fixes_composite_map hσ) Q).trans (lie_algebra_slice_axioms_bundle.module_map_composition_commutes (RingHom.ext fun z => (hγ z).symm) _ _ _ Q).symm
  have fix {n : ℕ} (d : n ∣ 4 * N ^ 2 * k) (Q : axiom_bundle.main_structure_unitary_approximation_setup A) (h : n • Q = 0) : γ • Q = Q :=
    (spec_map_compat γ).1 (fun z m => hL z (le₂ m)) Q (d.elim fun c q => by rw [q, mul_nsmul, h, nsmul_zero])
  have zero (a) (h : a ∈ vanishing_ideal_cone_geometry.growth_condition_transcendence_degree_bounds_6 _) : π (k • a) = 0 := inj ((mem_lattice_iff_exists_index.1 (lattice_membership_iff_rational_lattice.2 h)).elim fun l q => by
    rw [map_nsmul, map_nsmul, hπ, q, ← map_nsmul, exponent, map_zero])
  obtain ⟨c, θ, ex_mem_degree_sum, law⟩ := (sc_iterate_predicate.unit_is_type_fn k₀ zero).ad_equiv_t_scalar_action
  obtain ⟨a, rfl⟩ := integral_lattice_valuation.rational_element_has_preimage_integral_lattice_valuation r
  obtain ⟨n, n₀, q⟩ := integral_lattice_valuation.norm_le_one_clears_denominator a
  obtain ⟨U, ⟨-, u₁⟩, sum_problem_instance_parameters⟩ := law γ (sc_iterate_predicate.torus_section k₀ zero (hL _ root) (fix (Nat.mul_dvd_mul_right
    ((z_sub_x_ne_zero.trans (dvd_pow_self N two_ne_zero)).mul_left 4) k))) (4 * N ^ 2 * n) (by positivity)
  replace sum_problem_instance_parameters : ∀ a, (4 * N ^ 2 * n) • a ∈ vanishing_ideal_cone_geometry.growth_condition_transcendence_degree_bounds_6 _ → γ • π a = π (U a) := fun a h => sum_problem_instance_parameters a h ()
  have left_mult_conjugation := X.to_algebra_object.left_mult_conjugation 2 le_rfl
  have up {m n : ℕ} {a : pair_of_rational_vectors (Fin g)} (d : m ∣ n) (h : m • a ∈ vanishing_ideal_cone_geometry.growth_condition_transcendence_degree_bounds_6 _) : n • a ∈ vanishing_ideal_cone_geometry.growth_condition_transcendence_degree_bounds_6 _ :=
    d.elim fun c q => by rw [q, mul_nsmul]; exact nsmul_mem h c
  have one (a) (h : (4 * N ^ 2) • a ∈ vanishing_ideal_cone_geometry.growth_condition_transcendence_degree_bounds_6 _) : U a - a ∈ vanishing_ideal_cone_geometry.growth_condition_transcendence_degree_bounds_6 _ := sc_iterate_predicate.ker.1 (by
    rw [AddMonoidHom.mem_ker, map_sub, ← sum_problem_instance_parameters a (up (dvd_mul_right _ _) h),
      fix dvd_rfl _ (by rw [← map_nsmul, mul_nsmul, zero _ h]), sub_self])
  have c₀ : c ≠ 0 := (nonvanishing_bilinear_form ex_mem_degree_sum 0).elim fun _ => left_ne_zero_of_mul
  have val (m a b) : to_int_finsupp m X.Ω (replace_form a) b = c * e (theta_term_vanishing_ideal_cone_geometry m ε θ a b) := by
    rw [← polarization_lattice_membership.evaluation_identity_theta_term, vanishing_ideal_cone_geometry.theta_term_vanishing_ideal_cone_geometry, vanishing_ideal_cone_geometry.theta_term_vanishing_ideal_cone_geometry, map_mul, ex_mem_degree_sum.ex, ex_mem_degree_sum.coefficient_true_branch, mul_left_comm]
  replace q := up (dvd_mul_left n (4 * N ^ 2)) q
  have key (b) : σ (to_int_finsupp N X.Ω (replace_form a) b) = σ c / c * to_int_finsupp N X.Ω (replace_form (U a)) b := by
    obtain ⟨y, y₁, y₂, y₃⟩ := linear_map_decomposition_sigma_decomposition_and_lattice left_mult_conjugation N₀ (fun x h => one x (up ⟨2, by ring⟩ h)) (integer_valued_sequences.smul_representative_mem N₀ b)
    have field_hom_surjective_on_algebraic := up (n := 4 * N ^ 2 * n) ⟨4 * N * n, by ring⟩ (integer_valued_sequences.smul_representative_mem N₀ b)
    have hermitian_bilinear_form_pure : (4 * N ^ 2 * n) • N • a ∈ vanishing_ideal_cone_geometry.growth_condition_transcendence_degree_bounds_6 _ := by rw [smul_comm]; exact nsmul_mem q N
    have perm_cond_apply := (linear_form_preservation s one_ne_zero).affine_transform (N • U a + project_to_tail b) y y₁
    beta_reduce at perm_cond_apply
    rw [ex_mem_degree_sum.coefficient_true_branch, ex_mem_degree_sum.coefficient_true_branch, mul_left_comm, mul_right_inj' c₀, ← hε, ← map_mul, e.injective.eq_iff] at perm_cond_apply
    rw [val, val, map_mul, hγ, div_mul_eq_mul_div, mul_div_assoc, mul_div_cancel_left₀ _ c₀, theta_term_vanishing_ideal_cone_geometry, theta_term_vanishing_ideal_cone_geometry, map_mul γ.1,
      (u₁ _ field_hom_surjective_on_algebraic).2 _ hermitian_bilinear_form_pure, (u₁ _ (by rw [smul_add]; exact add_mem hermitian_bilinear_form_pure field_hom_surjective_on_algebraic)).1, map_add, map_nsmul, y₂, ← add_assoc, perm_cond_apply,
      ← mul_assoc, ← left_mult_conjugation.add, ← mul_one (ε (cross_term_matrix (project_to_tail b) _)), ← y₃, ← left_mult_conjugation.add]
    congr 4
    simp only [cross_term_matrix, Prod.fst_add, Prod.snd_add, add_dotProduct, dotProduct_comm (N • U a).1,
      dotProduct_comm (N • U a).2]
    ring
  obtain ⟨l, hl⟩ := mem_lattice_iff_exists_index.1 (t.ker.1 (show j (replace_form (U a) - a') = 0 by
    rw [map_sub, ← p, ← hπ, ← hπ, act, sum_problem_instance_parameters a q, sub_self]))
  rw [sub_eq_iff_eq_add'.1 hl, s.gaussian_even_power_shift (even_iff_two_dvd.2 (.trans (by decide) z_sub_x_ne_zero))] at key
  refine ⟨σ c / c * ex (N ^ 2 * sym a' (lattice_span l)), funext fun b => ?_⟩
  rw [Function.comp_apply, Pi.smul_apply, theta_shift_identity_matrix_quadratic_forms_2 s, theta_shift_identity_matrix_quadratic_forms_2 s, smul_eq_mul, mul_assoc]
  exact key b

end matrix_quadratic_forms_2
