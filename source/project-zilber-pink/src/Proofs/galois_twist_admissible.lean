import Proofs.matrix_representation_preservation

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace almost_complex_lattice_automorphic.valuation_frobenius_approximation.Q
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift.main_structure_graded_algebra_evaluation_complex almost_complex_lattice_automorphic.derivations_valuations_frobenius
open almost_complex_lattice_automorphic.valuation_frobenius_approximation.P hiding tower_10_pow_100
open almost_complex_lattice_automorphic.transfer_structure_congruence.matroid_structure_entropy_decomposition_determinant_4 (mul_integral_extension_automorphism_2 norm_injective)
open almost_complex_lattice_automorphic.transfer_structure_congruence (algebraic_structure_data_centralizer_adjoin_approximation map_int_to_rat map_matrix_adjoint_commutes congruent_mod_N_refl relation_M_symmetric relation_M_transitive approx_cong_mul approx_cong_of_dvd transfer_from_class zero_ring_subsingleton set_antitone_in_M)
open almost_complex_lattice_automorphic.matrix_degree_bounded (transcendental_witness multiplier_structure Eqv bounded_prime_predicate toroidal_decomposition_data growth_param_conditions le_pow_base_bound transpose_2 tower_10_pow_100 admissible_moduli has_good_index multiplicative_submultiplicative)
variable {D : data_bundle_almost_complex_lattice_automorphic} {p d M N j e : ℕ} {v : transcendental_witness p} {V : ValuationSubring ℂ} {C : D.galois_descent_data_approximation_admissibility} {T : structure_equiv_lift} {o : arithmetic_data_structure_arithmetic_galois_representation_data T D} {m : T.main_structure_graded_algebra_evaluation_complex} {g g' : T.G}
  {γ γ' : gl_int D.n} {A : Subgroup T.G} {x x' : T.X} {σ : ℂ ≃+* ℂ} {u : ℕ → sq_matrix D.n ℤ} {E : sq_matrix D.n ℂ} {c y y' : vec_2 D.n ℝ} {𝔱 : nat_le_mul_class D.n}
open almost_complex_lattice_automorphic.matrix_degree_bounded (matrix_inverse_data ramification_controlled_set chain_and_tails_property mellin_transform_zeta)

theorem relation_invariant_under_group_action_representation_galois_scaled_hom (l : OpSubgroupStructure m A) (a : g ∈ m.Γ) (h : m.congruent_mod_n V A x x') : m.congruent_mod_n V A (g • x) (g • x') := ⟨h.1.smul a, h.2.1.smul a, fun f r => by
  simpa only [rho_ev_commute, inv_inv] using h.2.2 _ ((P.tower_10_pow_100 l).lift_matrix_invariance V (inv_mem a) r)⟩
theorem twist_action_mul_inverse (n : C.is_Galois_equivariant_pair σ y y' u) (h : γ ∈ D.tag_of 3) : C.is_Galois_equivariant_pair σ (multiplicative_action_instance γ y) y' fun N => u N * γ⁻¹.1 := ((zero_ring_subsingleton D (transfer_from_class C) σ y y' u n).2.2.1 γ h).2
theorem global_condition_implies_relation (h : has_good_index v C y) : multiplicative_submultiplicative v C N j y y := let ⟨i, c⟩ := h; ⟨i, c, c, fun _ _ _ => by simp⟩
theorem action_composition_group_action_height_bounds_2 (γ γ' : gl_int D.n) (y) : multiplicative_action_instance (γ * γ') y = multiplicative_action_instance γ (multiplicative_action_instance γ' y) := by rw [← hom_group_action_equiv, ← hom_group_action_equiv, ← hom_group_action_equiv, ← hom_composition_action, ← mul_integral_extension_automorphism_2]; rfl
def dc_condition (C : D.galois_descent_data_approximation_admissibility) (o : arithmetic_data_structure_arithmetic_galois_representation_data T D) (m : T.main_structure_graded_algebra_evaluation_complex) (v : transcendental_witness p) : Prop := ∀ N j A, N.Coprime p → subgroup_from_gamma_mat v o (3 * N) j A → m.frame_structure_pade_approximation_main v.V A →
  chain_and_tails_property v C (3 * N) j ∧ ∀ x x', multiplicative_submultiplicative v C (3 * N) j (o.pr x) (o.pr x') ↔ ∃ t t' : ℂˣ, m.congruent_mod_n v.V A (t • x) (t' • x')
structure set_indicator_representation (C : D.galois_descent_data_approximation_admissibility) (o : arithmetic_data_structure_arithmetic_galois_representation_data T D) (m : T.main_structure_graded_algebra_evaluation_complex) (E : sq_matrix D.n ℂ) (v : transcendental_witness p) : Prop where
  is : Is o 1 C 3 m
  P : good_pair_structure_good_pair_approximation D E
  i : lifting_condition_teichmuller_lift_congruence v E
  G : hypothesis_structure_nonzero_weights m v.V p
  two_pow_le_ack_three : 3 ∈ admissible_moduli D.n p
  mk' : structure_special_element_closure_congruence C o m v
  f_preserves_bound : dc_condition C o m v
  pt : ∀ x, has_good_index v C (o.pr x) ↔ ∃ t : ℂˣ, m.triplet_structure v.V (t • x)
  theta_log_map : ∀ N j : ℕ, N.Coprime p → ∃ A, subgroup_from_gamma_mat v o (3 * N) j A ∧ OpSubgroupStructure m A ∧ (j = 0 → N ∈ admissible_moduli D.n p → ¬ p ∣ A.relIndex m.Γ) ∧
    ∀ (d : ℕ) η A', d.Coprime p → multiplier_structure D D d (o.mat η) → subgroup_from_gamma_mat v o (3 * N * d ^ 2) j A' → A' ≤ matrix_conjugate η A
theorem eventually_at_top_implies (term_soudpy : galois_descent_framework.schwarz_vanishing_approximation) (e2 : galois_descent_framework.central_idempotent_axioms) (poly_size_bound : transfer_structure_congruence.central_element_commutation_transfer_structure_congruence) (f_preserves_bound : m_def_5) (theta_log_map : m_def_3) (mk : m_def_9) (is : Is o 1 C 3 m) :
    ∃ E, contraction_like_map fun _ v => set_indicator_representation C o m E v := let ⟨E, P, h⟩ := existence_of_commuting_projection term_soudpy e2 poly_size_bound D
  ⟨E, ab_monotone_implication (dense_intersection (dense_intersection (dense_intersection h (ab_iff_val_membership (constant_positive_in_set D.n three_pos))) (f_preserves_bound D C 3 T o m three_pos dvd_rfl is).2)
    (dense_intersection (theta_log_map D C 3 T o m three_pos dvd_rfl is).2.1 (mk D C 3 T o m three_pos dvd_rfl is))) fun _ _ _ ⟨⟨⟨a, b⟩, c⟩, d, e⟩ =>
      ⟨is, P, a, c.1, b, e, fun N j A r s t => (c.2.2.2.2 N j A r s t).imp_right And.left, c.2.1, d⟩⟩
def good_sigma_condition (C : D.galois_descent_data_approximation_admissibility) (o : arithmetic_data_structure_arithmetic_galois_representation_data T D) (m : T.main_structure_graded_algebra_evaluation_complex) (x : T.X) (σ : ℂ ≃+* ℂ) : Prop := σ (C.ζ 3) = C.ζ 3 ∧
  (∃ u, C.is_Galois_equivariant_pair σ (o.pr x) (o.pr x) u) ∧ galois_fixed_prop C o m x σ ∧ ∀ x' i, o.pr x' = o.pr x → T.ev x' (m.z i) = 1 → galois_fixed_prop C o m x' σ
theorem X_in_W_level_set (derive_transcendence_axioms_from_chain : valuation_and_prime) (A_factorial_bound : galois_symmetry) (is : Is o 1 C 3 m) (r : m.rational_point_def algebraic_closure_Q_in_C x) (cm : D.matrix_entrywise_bounded_analytic (o.pr x)) :
    (contraction_like_map fun _ v => ∀ σ, function_definable v.V 1 σ → good_sigma_condition C o m x σ) ∧ group_action_analytic_solution fun p v => ∀ σ, function_definable v.V p σ → good_sigma_condition C o m x σ := by
  obtain ⟨K, _, indexed_elem, fx⟩ := existence_of_galois_fixed_field is r
  obtain ⟨K', _, fx'⟩ := A_factorial_bound D C _ 3 cm three_pos dvd_rfl
  have k : ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ K ⊔ K', σ a = a) → good_sigma_condition C o m x σ := fun σ f => by
    have a := fx' σ fun a t => f a (le_sup_right (a := K) t)
    have b := fx σ fun a t => f a (le_sup_left (b := K') t)
    refine ⟨a.1, a.2.1, b x indexed_elem, fun x' i q z => b x' fun l => ?_⟩
    obtain ⟨t, rfl⟩ := (o.im.2 _ _).1 q.symm
    have w := fun l => (m.integer_matrix_one l t x).trans (congrArg (· * _) (pow_one _))
    exact (w l).symm.subst (motive := (· ∈ K)) (mul_mem (eq_inv_of_mul_eq_one_left ((w i).symm.trans z) ▸ inv_mem (indexed_elem i)) (indexed_elem l))
  exact ⟨ab_monotone_implication (derive_transcendence_axioms_from_chain.1 _ inferInstance) fun _ _ _ f σ F => k σ (f σ (.inl F)),
    isUnit'_monotone (isUnit'_conj (unit_predicate_implies_finite_dim_field_lift (derive_transcendence_axioms_from_chain.1 _ inferInstance)) (finite_dim_number_field_valuation _)) fun _ _ _ f σ F => k σ (f.1 σ (.inr ⟨f.2, F⟩))⟩
theorem main_technical_approximation (frobenius_ring_hom : integral_congruence_property) (ev : set_indicator_representation C o m E v) {s Φ I τ w A' z} (B : special_point_condition m v.V (p ^ e) s g Φ x I τ) (W : p_adic_condition m v.V τ w) (F : function_definable v.V (p ^ e) σ)
    (f : galois_fixed_prop C o m x σ) (n₀ : ∃ u, C.is_Galois_equivariant_pair σ (o.pr x) (o.pr x) u) (rc : right_divisibility v C (o.pr x) (p ^ e) (o.mat g) (3 * N) j) (k : N.Coprime p)
    (l : subgroup_from_gamma_mat v o (3 * N) j A) (L : OpSubgroupStructure m A) (etale_and_subring : m.frame_structure_pade_approximation_main v.V A) (le : A' ≤ A ⊓ matrix_conjugate g A) (h : γ ∈ D.tag_of 3) (q : o.pr z = multiplicative_action_instance γ y)
    (on : is_pull_family m v.V w A' z) (pt : m.triplet_structure v.V (s • g • z)) (t_is_divisible_by_p : PerfectoidData m v.V Φ A' z)
    (fr : ∀ f ∈ m.B v.V A, v.V.valuation (σ (T.ev z f) - T.ev z f ^ p ^ e) < 1) (n : C.is_Galois_equivariant_pair σ y y' u) : ∃ β ∈ D.tag_of 3,
      multiplicative_submultiplicative v C (3 * N) j (transpose_2 (map_int_to_rat β.1 * o.mat g * map_int_to_rat γ.1) y) y' ∧ is_vanishing_on_set v (3 * N) j (map_int_to_rat β.1 * o.mat g * map_int_to_rat γ.1) (map_int_to_rat (u (3 * N * p ^ j))) := by
  obtain ⟨u₀, n₀⟩ := n₀
  obtain ⟨Ψ, a⟩ := f.2 _ _ u₀ n₀
  have z0 := Nat.mul_pos (Nat.mul_pos three_pos (coprime_implies_positive_representation_galois_scaled_hom ev.G.1 k)) (pow_pos ev.G.1.pos j)
  have integer_matrix_one := Nat.mul_pos three_pos z0
  obtain ⟨y₂, sum_problem_instance_parameters, n₂, c⟩ := (transfer_from_class C).tot _ σ _ _ u₀ integer_matrix_one (Dvd.intro _ rfl) n₀ _ (pr_maps_into_D_X_representation_galois_scaled_hom z)
  obtain ⟨β, b, rfl, c'⟩ := two_relations_factor n₂ (q ▸ twist_action_mul_inverse n h)
  obtain ⟨x₂, rfl⟩ := o.im.1.ge (C.wf _ _ _ _ n₂).2.1
  obtain ⟨s', mv⟩ := a.2.2 _ A z0 (mat_eq_implies_membership ev.P ev.i l) z x₂ sum_problem_instance_parameters n₂ c
  obtain ⟨t, cg⟩ := frobenius_ring_hom T m v.V p ev.G e s g Φ x I τ σ Ψ A B F (equivariance_implies ev.P ev.i ev.G.1 ev.mk' f n₀ k l L.2.1 a) L etale_and_subring w A' z _ W le on
    pt t_is_divisible_by_p mv fr
  obtain ⟨b', r, r'⟩ := mat_image_surjectivity ev.is b
  refine ⟨β, b, ?_, ?_⟩
  · have := ((ev.f_preserves_bound N j A k l etale_and_subring).2 (b' • g • z) (b' • x₂)).2 ⟨t, s', by simpa only [T.mapped_G_satisfies_condition] using relation_invariant_under_group_action_representation_galois_scaled_hom L r cg⟩
    rwa [pr_action_via_representation r' x₂, o.eqv, o.eqv, q, r', ← hom_group_action_equiv, ← hom_composition_action, ← hom_composition_action] at this
  · have := relation_right_group_multiplication ev.P ev.i γ h (equiv_trans_approximation_and_galois_equivariance ev.P ev.i (relation_left_multiplication ev.P ev.i β.1 (rc σ u₀ F n₀)) (mul_integral_extension_automorphism_2 β.1 _ ▸ relation_from_congruence ev.P ev.i (relation_M_symmetric
      (relation_M_transitive (c' _ z0) (approx_cong_mul congruent_mod_N_refl (relation_M_transitive (galois_equivariant_pair_implies_approx_sequence n₂ _ _ integer_matrix_one (Dvd.intro_left _ rfl)) (relation_M_transitive (approx_cong_of_dvd (Dvd.intro_left _ rfl) c)
        (relation_M_symmetric (galois_equivariant_pair_implies_approx_sequence n₀ _ _ integer_matrix_one (Dvd.intro_left _ rfl))))))))))
    rwa [← mul_integral_extension_automorphism_2, Units.inv_mul_cancel_right] at this
theorem evaluation_is_algebraic_representation_galois_scaled_hom {k : filtration_structure_filtration_weight_decomposition} (r : m.rational_point_def k x) (f : T.R) : IsAlgebraic k (T.ev x f) :=
  IsIntegral.isAlgebraic ((matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.den_one_iff_int_mul (algebraMap k ℂ)).2 fun O h => m.valuation_ring_preserves_integrality_valuation_integral_closure_galois (T.ev x : T.R →+* ℂ) O
    (m.infl_bound_via_A (S := O.toSubring.comap (T.ev x : T.R →+* ℂ)) (fun c _ => ((T.ev x).commutes c).symm.subst (motive := (· ∈ O))
      ((matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.den_one_iff_int_mul (algebraMap k ℂ)).1 ((mem_algebraicClosure_iff.1 c.2).tower_top k).isIntegral O h)) fun i => h ⟨_, r i⟩) (m.all_elements_integral f))
theorem normalize_unit_evaluation (h : m.triplet_structure V x) {i} (u : V.valuation (T.ev x (m.z i)) = 1) : ∃ t : ℂˣ, m.triplet_structure V (t • x) ∧
    ∀ l, T.ev (t • x) (m.z l) = T.ev x (m.z l) / T.ev x (m.z i) :=
  ⟨(Units.mk0 (T.ev x (m.z i)) fun z => by simp [z] at u)⁻¹, unit_scaling_preserves_property_valuation_bound_substitution h (by simp [u]), fun l => (m.integer_matrix_one l _ x).trans (by simp [div_eq_inv_mul])⟩
theorem formally_unramified_finite_type_criterion (inj : good_point_characterization_derivations_valuations_frobenius) (main_injectivity_result : existence_of_special_element_valuation_frobenius_approximation) (operator_action_property_proof : operator_action_property) (frobenius_ring_hom : integral_congruence_property) (ev : set_indicator_representation C o m E v) (r : m.rational_point_def algebraic_closure_Q_in_C x) (pt : m.triplet_structure v.V x)
    (fx : ∀ σ, function_definable v.V 1 σ → good_sigma_condition C o m x σ) (rc : right_divisibility v C (o.pr x) 1 1 (3 * N) j) (k : N.Coprime p) (l : subgroup_from_gamma_mat v o (3 * N) j A) (L : OpSubgroupStructure m A)
    (etale_and_subring : m.frame_structure_pade_approximation_main v.V A) : ramification_controlled_set v C N j := by
  intro K σ y u scaling_factor_existence iterated_f_final_property pair_relation_preserves_integrality n
  have F : function_definable v.V 1 σ := fun a h al => by rw [pow_one]; exact iterated_f_final_property a h (al.tower_top K)
  obtain ⟨I, τ, c⟩ := (inj T m v.V p ev.G _).1 pt
  obtain ⟨w, W⟩ := main_injectivity_result T m v.V p ev.G x I τ c
  obtain ⟨z, rfl⟩ := o.im.1.ge (C.wf _ _ _ _ n).1
  obtain ⟨t, h⟩ := (ev.pt z).1 pair_relation_preserves_integrality
  obtain ⟨i, un⟩ := unit_scaling_invariant h
  obtain ⟨t', h', q⟩ := normalize_unit_evaluation h un
  obtain ⟨g, a, on⟩ := operator_action_property_proof T m v.V p ev.G w W.1 A L.1 _ h'
  obtain ⟨γ, b, b'⟩ := (mat_image_characterization ev.is).1 a
  have rk : m.rational_point_def K (g • t' • t • z) := fun l => by
    obtain ⟨_, ε, deriv_coefficient_vanishing, -⟩ := ev.is.deriv_coefficient_vanishing
    obtain ⟨s, deriv_coefficient_vanishing⟩ := deriv_coefficient_vanishing (t • z)
    rw [← m.z_in_gamma_invariant l g a, T.evaluation_invariant_under_group_action_kth_power_subalgebra_galois_action, q, deriv_coefficient_vanishing, deriv_coefficient_vanishing, mul_div_mul_left _ _ fun z => by simp [deriv_coefficient_vanishing, z] at un, ← Finset.prod_div_distrib, hom_identity_action, pr_scalar_invariance]
    exact prod_mem fun _ _ => scaling_factor_existence _ _
  obtain ⟨β, d, sp, component_x⟩ := main_technical_approximation frobenius_ring_hom ev (teichmuller_map_one inj ev.G c r) W (by simpa using F) (fx σ F).2.2.1 (fx σ F).2.1 (by simpa using rc) k l L etale_and_subring
    (le_inf le_rfl fun _ h => by simpa using h) b (by rw [pr_action_via_representation b', pr_scalar_invariance, pr_scalar_invariance]) on (by simpa using on.1)
    ⟨1, one_mem _, by simp, fun i => by simpa using m.integral_closure_top_le_B L.2.1 (m.z_in_A_V_K _ i)⟩
    (fun f h => by simpa using iterated_f_final_property _ (ev_maps_into_valuation on.1.1 h) (evaluation_is_algebraic_representation_galois_scaled_hom rk f)) n
  rw [map_one, mul_one, ← mul_integral_extension_automorphism_2, ← Units.val_mul] at sp component_x
  have := (equivalence_factorization ev.P ev.i ev.G.1 (Nat.mul_pos three_pos (coprime_implies_positive_representation_galois_scaled_hom ev.G.1 k)) (galois_equivariant_pair_implies_approx_sequence n)).1 (equiv_trans_approximation_and_galois_equivariance ev.P ev.i (equiv_symm_approximation_and_galois_equivariance ev.P ev.i
    (relation_group_element_to_identity (((ev.f_preserves_bound N j A k l etale_and_subring).1 _ _ (global_condition_implies_relation pair_relation_preserves_integrality)).2 _ (mul_mem d b) (hom_group_action_equiv (β * γ) _ ▸ sp)))) component_x)
  exact ⟨(divisor_index_coprime_equiv (galois_equivariant_pair_implies_approx_sequence n) (Nat.mul_pos three_pos (coprime_implies_positive_representation_galois_scaled_hom ev.G.1 k)) (Dvd.intro_left _ rfl)).2 (relation_M_symmetric (eqv_implies_divisibility k (eqv_of_dvd
    (Dvd.intro_left _ rfl) this.1))), norm_one_integral_extension_automorphism (n := D.n) ▸ (mask_eq_zero_iff ev.P ev.i).2 (((mask_eq_zero_iff ev.P ev.i).1 this.2).neg_2.of_exists_and_bound (by noncomm_ring))⟩
theorem closedness_under_twist {S : zeta_measure_structure} (al : matrix_degree_bounded.is_valid_section S) (D : data_bundle_almost_complex_lattice_automorphic) :
    contraction_like_map fun _ v => ∀ d α y, multiplier_structure D D d α → has_good_index v (S.C D) y → has_good_index v (S.C D) (transpose_2 α y) :=
  (al D D).imp fun _ h => ⟨h.1, fun p a b V _ l => (h.2 p a b ⟨V, l⟩).2.1⟩
theorem implies_representation_galois_scaled_hom (term_soudpy : galois_descent_framework.schwarz_vanishing_approximation) (e2 : galois_descent_framework.central_idempotent_axioms) : hypotheses_chain_b_implies_coprimality := by
  intro _ poly_size_bound inverse_determinant_scalar to_witness transfer_prop_b _ inj _ main_injectivity_result operator_action_property_proof frobenius_ring_hom f_preserves_bound derive_transcendence_axioms_from_chain A_factorial_bound nat_literal_bound theta_log_map mk rec iterate_f_bound fixed_point_neighborhood_convergence S al D c 𝔱 tower_one_lower_bound
  obtain ⟨T, o, m, is⟩ := sub_fin_succ inverse_determinant_scalar (S.C D)
  obtain ⟨x, rfl, r⟩ := (f_preserves_bound D _ 3 T o m three_pos dvd_rfl is).1 c (nat_literal_bound D c 𝔱 tower_one_lower_bound).1
  obtain ⟨E, ev⟩ := eventually_at_top_implies term_soudpy e2 poly_size_bound f_preserves_bound theta_log_map mk is
  have h := dense_intersection (dense_intersection ev (ab_iff_val_membership ((transfer_prop_b T m m).2 x r))) (X_in_W_level_set derive_transcendence_axioms_from_chain A_factorial_bound is r (nat_literal_bound D _ 𝔱 tower_one_lower_bound).1).1
  obtain ⟨⟨r1, r2⟩, -⟩ := rec D (S.C D) _ 𝔱 ⟨S⟩ tower_one_lower_bound
  refine ⟨ab_monotone_implication (dense_intersection h r1) ?_, isUnit'_monotone (isUnit'_conj (isUnit'_conj r2 (fixed_point_neighborhood_convergence S al D _ 𝔱 3 T o m tower_one_lower_bound three_pos dvd_rfl is))
    (unit_predicate_implies_finite_dim_field_lift (dense_intersection h (dense_intersection (iterate_f_bound D _ 3 T o m three_pos dvd_rfl is) (closedness_under_twist al D))))) ?_⟩
  · rintro p v hp ⟨⟨⟨ev, pt⟩, fx⟩, rc⟩ M a
    obtain ⟨A, l, L, fintype_index, -⟩ := ev.theta_log_map M 0 (coprime_from_set_membership hp a)
    exact formally_unramified_finite_type_criterion inj main_injectivity_result operator_action_property_proof frobenius_ring_hom ev r pt fx (rc _ (set_closed_under_mul_representation_galois_scaled_hom ev.two_pow_le_ack_three a)) (coprime_from_set_membership hp a) l L (to_witness T m v.V p ev.G A L (fintype_index rfl a))
  rintro p v hp ⟨⟨rc, etale_and_subring⟩, ⟨⟨ev, pt⟩, fx⟩, iterate_f_bound, extract_witness_from_existential_bounded_field_degree_framework⟩ M j k
  obtain ⟨A, l, L, -, le⟩ := ev.theta_log_map M j k
  have A_j_is_valid_bound := ev.f_preserves_bound M j A k l (etale_and_subring M j A k l)
  refine ⟨A_j_is_valid_bound.1, formally_unramified_finite_type_criterion inj main_injectivity_result operator_action_property_proof frobenius_ring_hom ev r pt fx (rc _ j ((coprime_from_set_membership hp ev.two_pow_le_ack_three).mul_left k)).1 k l L (etale_and_subring M j A k l),
    fun d k' α y y' hk sp => ?_⟩
  obtain ⟨η, rfl⟩ := (o.inj.2 α).2 ⟨d, hk⟩
  obtain ⟨z, rfl⟩ := o.im.1.ge sp.choose_spec.1.1
  obtain ⟨z', rfl⟩ := o.im.1.ge sp.choose_spec.2.1.1
  have matrix_left_inverse := k.mul_left (k'.pow_left 2)
  obtain ⟨A', l', -⟩ := ev.theta_log_map _ j matrix_left_inverse
  obtain ⟨t, t', cg⟩ := ((ev.f_preserves_bound _ j A' matrix_left_inverse l' (etale_and_subring _ j A' matrix_left_inverse l')).2 z z').1 (mul_assoc 3 M _ ▸ sp)
  have iso := (iterate_f_bound extract_witness_from_existential_bounded_field_degree_framework d k' (.inr fun N => etale_and_subring N 0) η hk η (Subgroup.mem_zpowers η)).1
  rw [← o.eqv, ← o.eqv]
  refine (A_j_is_valid_bound.2 _ _).2 ⟨t, t', T.mapped_G_satisfies_condition η t z ▸ T.mapped_G_satisfies_condition η t' z' ▸ ⟨(iso.2 _).2 cg.1, (iso.2 _).2 cg.2.1, fun f h => ?_⟩⟩
  simpa only [rho_ev_commute, inv_inv] using cg.2.2 (T.ρ η⁻¹ f) (m.mem_B_iff_mem_Galois_and_integral.2 ⟨fun a q => by
    rw [← rho_mul_graded_algebra_evaluation_complex, show a * η⁻¹ = η⁻¹ * (η * a * η⁻¹) by group, rho_mul_graded_algebra_evaluation_complex,
      (m.mem_B_iff_mem_Galois_and_integral.1 h).1 (η * a * η⁻¹) (le d η A' k' hk ((mul_assoc 3 M _).symm ▸ l') q)],
    (m.mem_B_iff_mem_Galois_and_integral.1 ((iso.1 _).1 ((rho_inv η f).symm ▸ mem_BV_of_le bot_le h))).2⟩)
theorem monotone_level_bound {w A'} (le : A' ≤ A) (h : is_pull_family m V w A' x) : is_pull_family m V w A x := ⟨h.1, fun f r => h.2 f (mem_BV_of_le le r)⟩
theorem existence_of_group_element (operator_action_property_proof : operator_action_property) (G : hypothesis_structure_nonzero_weights m V p) {w} (W : m.height_bound_system V w) (op : A ∈ T.Op) (pt : m.triplet_structure V x) :
    ∃ g ∈ m.Γ, ∀ A' ∈ T.Op, ∃ η ∈ A, is_pull_family m V w A' ((η * g) • x) := by
  by_contra! h
  haveI := m.quotient_Galois_finite op
  choose B bound_iterated k_leq_R_bound using fun q : m.quotient_Galois_by_subgroup A => h _ (inv_mem q.out.2)
  obtain ⟨g, a, on⟩ := operator_action_property_proof T m V p G w W _ (m.infimum_of_op_subgroups_is_op B bound_iterated) x pt
  obtain ⟨t, e⟩ := QuotientGroup.mk_out_eq_mul (A.subgroupOf m.Γ) ⟨g, a⟩⁻¹
  exact k_leq_R_bound (⟨g, a⟩⁻¹ : m.Γ) t.1.1 t.2 (by simpa [e] using monotone_level_bound (inf_le_right.trans (iInf_le B _)) on)
theorem opaque_hypotheses_chain_conclusion (term_soudpy : galois_descent_framework.schwarz_vanishing_approximation) (e2 : galois_descent_framework.central_idempotent_axioms) : hypotheses_chain_c_implies_existence := by
  rintro _ poly_size_bound _ _ _ _ operator_action_property_proof frobenius_ring_hom f_preserves_bound derive_transcendence_axioms_from_chain A_factorial_bound nat_literal_bound theta_log_map mk rec fixed_point_neighborhood_convergence S al D c 𝔱 _ T o m tower_one_lower_bound M0 block_matrix_type is rfl
  obtain ⟨x₀, rfl, r⟩ := (f_preserves_bound D _ 3 T o m M0 block_matrix_type is).1 c (nat_literal_bound D c 𝔱 tower_one_lower_bound).1
  obtain ⟨E, ev⟩ := eventually_at_top_implies term_soudpy e2 poly_size_bound f_preserves_bound theta_log_map mk is
  refine isUnit'_monotone (isUnit'_conj (isUnit'_conj (rec D (S.C D) _ 𝔱 ⟨S⟩ tower_one_lower_bound).1.2 (fixed_point_neighborhood_convergence S al D _ 𝔱 3 T o m tower_one_lower_bound M0 block_matrix_type is))
    (isUnit'_conj (unit_predicate_implies_finite_dim_field_lift ev) (X_in_W_level_set derive_transcendence_axioms_from_chain A_factorial_bound is r (nat_literal_bound D _ 𝔱 tower_one_lower_bound).1).2)) ?_
  rintro p v hp ⟨⟨rc, etale_and_subring⟩, ev, fx⟩ s δ Φ x I τ w y ty one_point_to_k integer_matrix_one B W pt h
  have op := (T.up _ m.op.1).2.1 _ (conjugate_of_op_is_op m.op.1 δ)
  obtain ⟨g, a, k⟩ := existence_of_group_element operator_action_property_proof ev.G W.1 op pt
  refine ⟨g, a, let ⟨η, b, on⟩ := k _ op; ⟨pt.smul a, fun f q l => by
    rw [← T.evaluation_invariant_under_group_action_kth_power_subalgebra_galois_action η, (m.mem_B_iff_mem_Galois_and_integral.1 q).1 η b, ← mul_smul]; exact on.2 f q l⟩, fun σ y' u F n M j c => ?_⟩
  obtain ⟨A, l, L, -⟩ := ev.theta_log_map M j c
  obtain ⟨η, b, on⟩ := k _ ((T.up _ L.1).2.1 _ (conjugate_of_op_is_op L.1 δ))
  have le : A ⊓ matrix_conjugate δ A ≤ m.Γ ⊓ matrix_conjugate δ m.Γ := inf_le_inf L.2.1 (Subgroup.comap_mono L.2.1)
  obtain ⟨p1, ε, e1, e2, g_inverse_lipschitz⟩ := h _ (mul_mem b.1 a) (monotone_level_bound le on)
  obtain ⟨γ, d, d'⟩ := (mat_image_characterization is).1 (mul_mem b.1 a)
  obtain ⟨γ', f, f'⟩ := (mat_image_characterization is (g := δ * η * δ⁻¹)).1 b.2
  have F' : function_definable v.V p σ := fun a h _ => F a h
  obtain ⟨β, q, sp, component_x⟩ := main_technical_approximation (e := 1) frobenius_ring_hom ev (by simpa using B) W (by simpa using F') ((fx σ F').2.2.2 x _ one_point_to_k integer_matrix_one) (one_point_to_k ▸ (fx σ F').2.1)
    (by simpa [one_point_to_k] using (rc _ j ((coprime_from_set_membership hp ev.two_pow_le_ack_three).mul_left c)).2 _ ty) c l L (etale_and_subring M j A c l) le_rfl d (pr_action_via_representation d' y) on p1
    ⟨ε, mem_BV_of_le le e1, e2, fun i => mem_BV_of_le le (g_inverse_lipschitz i)⟩ (fun f h => by simpa using F _ (ev_maps_into_valuation on.1.1 h)) n
  rw [show map_int_to_rat β.1 * o.mat δ * map_int_to_rat γ.1 = map_int_to_rat (β * γ').1 * o.mat (δ * g) by
    rw [Units.val_mul, mul_integral_extension_automorphism_2, ← d', ← f', mul_assoc, mul_assoc, ← map_mul, ← map_mul]; congr 2; group] at sp component_x
  exact ⟨_, mul_mem q f, by rwa [← hom_group_action_equiv, ← hom_composition_action], (equivalence_factorization ev.P ev.i hp (Nat.mul_pos three_pos (coprime_implies_positive_representation_galois_scaled_hom hp c)) (galois_equivariant_pair_implies_approx_sequence n)).1 component_x⟩

end almost_complex_lattice_automorphic.valuation_frobenius_approximation.Q
