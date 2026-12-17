import Proofs.theta_abelian_heights_2
import Proofs.posdef_quadratic_lift
import Proofs.trace_conjugation_lemma
import Proofs.symplectic_lattice_geometry
import Proofs.integer_matrix_projection
set_option autoImplicit false

open complex_torus_lattice in
theorem theta_abelian_variety_heights.P.integer_matrix_projection_and_gram_structure.bounded_projection_existence (numeral_result : order_bound_under_map) (G_is_well_defined : dual_lattice_covering_bound) (proj_comp_distrib : invariant_diagonal_intersection) (num : complex_torus_lattice.ackermann_growth_bounds_3) {h R : ℕ} {k : matrix_quadratic_form_bounds.matrix_bound_from_data.field_structure_def} {W : matrix_quadratic_form_bounds.valuation_ring_structure h}
    (sc : Sc h R) (fd : FiniteDimensional ℚ k) (fiber_over_set : complex_torus_lattice.Over k W) : ∃ N ≤ complex_torus_lattice.power_sum_product_bound 99 R (Module.finrank ℚ k),
      complex_torus_lattice.Proj (complex_torus_lattice.Hom (.orthogonal_rep_trivial (-matrix_quadratic_form_bounds.cast_to_complex W)) (.orthogonal_rep_trivial (-matrix_quadratic_form_bounds.cast_to_complex W)) ⊥) N := by
  obtain ⟨γ, 𝔥, red, adm, sum_is_type_fn⟩ := numeral_result h R k W sc fd fiber_over_set
  obtain ⟨sigma_tendsto_at_top, sc⟩ := sc
  obtain ⟨-, -, hR⟩ := sc h le_rfl
  have o : integer_matrix_cocycle ℝ (1 : matrix_quadratic_form_bounds.real_matrix h ℤ) * -matrix_quadratic_form_bounds.cast_to_complex W = -matrix_quadratic_form_bounds.cast_to_complex W * integer_matrix_cocycle ℝ (1 : matrix_quadratic_form_bounds.real_matrix h ℤ) := by
    rw [complex_torus_lattice.P.integer_to_real_matrix_mapping.matrix_to_real_identity, Matrix.one_mul, Matrix.mul_one]
  obtain ⟨N, hN, pr, -⟩ := (proj_comp_distrib (matrix_quadratic_form_bounds.fin_g_coproduct h) h R _ _ (-matrix_quadratic_form_bounds.cast_to_complex W) sigma_tendsto_at_top hR
    ((proj_comp_distrib (matrix_quadratic_form_bounds.fin_g_coproduct h) h R 0 W _ sigma_tendsto_at_top hR ⟨1, 1, Matrix.mul_one 1, o, o⟩ fiber_over_set.1).1 γ) red.1).2 ⟨red, G_is_well_defined h R _ _ 𝔥 sigma_tendsto_at_top hR adm sum_is_type_fn⟩
  exact ⟨N, hN.trans (num.1 4 17 99 R _ _ sigma_tendsto_at_top (by omega) (by omega) (num.1 9 16 17 R _ _ sigma_tendsto_at_top (by omega) (by omega) le_rfl)), pr⟩

open theta_abelian_variety_heights.P.lattice_symplectic_injectivity theta_abelian_variety_heights.P.integer_matrix_projection_and_gram_structure Matrix Module in
theorem theta_abelian_variety_heights.P.transfer_ideal_transfer (main_implication_5 : theta_abelian_variety_heights.galois_equivariance_property_theta_abelian_variety_heights) (numeral_result : complex_torus_lattice.order_bound_under_map) (G_is_well_defined : complex_torus_lattice.dual_lattice_covering_bound) (proj_comp_distrib : complex_torus_lattice.invariant_diagonal_intersection) (adj : complex_torus_lattice.list_extension_degree_bound) (nm : complex_torus_lattice.ackermann_growth_bounds_3) : theta_abelian_variety_heights.uniform_bounded_torsion_property := by
  intro h e W c ε θ ex_mem_degree_sum k fd lv U hU
  have s : W ∈ matrix_quadratic_form_bounds.symm_implies h := ex_mem_degree_sum.sg
  have d0 : 0 < finrank ℚ k := finrank_pos
  obtain ⟨N, hN, pr⟩ : ∃ N ≤ (2 * finrank ℚ k) ^ ack 7 h, complex_torus_lattice.Proj (complex_torus_lattice.Hom (.orthogonal_rep_trivial (-matrix_quadratic_form_bounds.cast_to_complex W)) (.orthogonal_rep_trivial (-matrix_quadratic_form_bounds.cast_to_complex W)) ⊥) N := by
    rcases h with _ | n
    · exact ⟨1, Nat.one_le_pow _ _ (by omega), one_pos, fun x => ⟨0, zero_mem _, fun w _ => Fintype.sum_empty _⟩⟩
    obtain ⟨R, sc, hb⟩ := nm.2.2 n
    have q := (k.equivMap e.toRatAlgHom).toLinearEquiv
    have le : n + 1 ≤ 32 * (n + 1) ^ 2 := (Nat.le_self_pow two_ne_zero _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos 31))
    obtain ⟨N, hN, pr⟩ := bounded_projection_existence numeral_result G_is_well_defined proj_comp_distrib nm (R := R) ⟨sc.1, fun h' l => sc.2 h' (l.trans le)⟩ q.finiteDimensional
      (lift_to_over_mk ex_mem_degree_sum k fun s N n0 => (lv s N n0).imp fun U u =>
        ⟨u.1, fun a ha => (main_implication_5 _ e W c ε θ ex_mem_degree_sum k lv).2 s N U a n0 u.1 u.2.1 ha⟩)
    rw [← q.finrank_eq] at hN
    exact ⟨N, hN.trans ((hb _ d0).trans (le_of_le_default 5 n _ (Nat.le_add_right 3 2) d0)), pr⟩
  generalize (2 * finrank ℚ k) ^ ack 7 h = X at hN ⊢
  obtain ⟨om, ho⟩ : ∃ om : (matrix_quadratic_form_bounds.fin_g_coproduct h → ℝ) →ₗ[ℝ] (Fin h → ℂ), ∀ v, om v = matrix_quadratic_form_bounds.tau_matrix W *ᵥ fun i => (v i : ℂ) :=
    ⟨(matrix_quadratic_form_bounds.tau_matrix W).mulVecLin.restrictScalars ℝ ∘ₗ Complex.ofRealCLM.toLinearMap.compLeft _, fun _ => rfl⟩
  have inj : Function.Injective om := fun a b q => matrix_injective_on_positive_cone s ((ho a).symm.trans (q.trans (ho b)))
  have term_inv := complex_torus_lattice.P.full_hypotheses.cont_diff_at_fderiv_phi_symm s
  obtain ⟨y, measurable_option_wrap, H⟩ := complex_linear_map_factorization (complex_torus_lattice.P.integer_to_real_matrix_mapping.lattice_equiv_commutes_with_real_matrix (.orthogonal_rep_trivial (-matrix_quadratic_form_bounds.cast_to_complex W))) term_inv.2.1.1 term_inv.2.1.2 pr.2 (adj Unit _ _ 1 _ ⊥ term_inv).2 om
    ⟨inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [finrank_pi_fintype, mul_two])).1 inj⟩
    (fun v => by
      rw [ho, ho, theta_abelian_variety_heights.P.lattice_symplectic_injectivity.bounded_of_le, mulVec_mulVec, ← smul_mulVec]
      exact congrArg (· *ᵥ _) (complex_torus_lattice.P.polarization_and_intertwining_lift.mul_toC_eq_negI_smul s)) U (by
      rintro _ ⟨a, ha, rfl⟩
      obtain ⟨l, rfl⟩ := group_action_lifting.T.polarization_lattice_membership.mem_implies_exists_l.1 ha
      refine ⟨Sum.elim l.2 (-l.1), ((ho _).trans (matrix_action_on_split_vector W _).symm).trans (congrArg _ ?_)⟩
      ext <;> simp [approximation_from_matrix_structure_homogeneous_approximation_4, ring_automorphism_lifting.K.lattice_span]) hU
  have hb := (complex_torus_lattice.P.integer_to_real_matrix_mapping.lattice_equiv_commutes_with_real_matrix _ _).1 measurable_option_wrap
  obtain ⟨M, hM⟩ := commuting_matrix_complex_lift (complex_torus_lattice.P.polarization_and_intertwining_lift.mul_toC_eq_negI_smul s) (matrix_injective_on_positive_cone s) matrix_inverse_identity_lattice_symplectic_injectivity hb
  have pd := ((matrix_quadratic_form_bounds.period_domain_axiom_holds_matrix_quadratic_form_bounds _).1 W s).2.2.1
  have sum_is_type_fn := bounded_cover_monotone s hb hM fun x => (product_upper_set pd (quadratic_form_identity_with_commutation s hb) x).trans (mul_le_mul_of_nonneg_right (Nat.le_ceil _)
    (by simpa using pd.posSemidef.dotProduct_mulVec_nonneg x))
  exact ⟨N, _, matrix_to_nested_list y, M, pr.1, hN, ⟨M, sum_is_type_fn⟩, preserves_lattice y, sum_is_type_fn.1, H (M *ᵥ ·) fun v => by rw [ho, ho]; exact hM v⟩
