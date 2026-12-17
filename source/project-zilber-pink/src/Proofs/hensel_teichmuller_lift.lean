import Proofs.hensel_lift_main
import Proofs.bounded_field_degree_2
import Proofs.eigenvalue_torsion_height
import Proofs.hensel_lift_transcendence
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [fast_growing_bounds_algebraic.bounded_field_degree_framework.sc_extended_class]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.transfer_data_structure_lie_adjugation_intertwining.data_structure_height_bounds_and_theta_series_approximation
open Matrix almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2 almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.modulus_exponent_shifted almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.K Filter Topology
open almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.A hiding power_bounds
open matrix_degree_bounded (multiplier_structure transpose_2 le_pow_base_bound)
open MvPolynomial (eval aeval)
theorem hensel_teichmuller_lift_main_result (ty : hensel_lift_step2) (nat : hensel_lift_step1) (fb : teichmuller_lift_step2) (property_N : algebraic_group_decomposition.integral_lattice_basis_property) (leaf_2 : loc_global_hypotheses) (red : filtration_structure_module_map_teichmuller_2.equivalence_relation_and_approximation) (gamma_existence_2 : self_referential_property) (fd : F.axiom_finite_centers_finite) (le_H_plus_one_times_pi : F.gram_matrix_determinant)
    (rk : good_tuple_structure_polynomial_representation_and_determinant_solvers.neighborhood_growth_bound) : main_hypothesis_bundle_field_extension_approximation := by
  intro grp rat coherence_axiom_holds gl_int_to_matrix_R from_conditions_q_submodule_and_formal_series main_result_with_three_hypotheses_q_submodule_and_formal_series _ analytic_eval_hom pos line bal lipschitz_polynomial_coincidence_result lie_algebra_propagation_instance D C g s
  obtain ⟨c1, c0, h1⟩ := hensel_lift_consequence_under_seven_hypotheses ty nat gl_int_to_matrix_R fb property_N leaf_2 red D C g s
  obtain ⟨c2, -, h2⟩ := grp D C g s
  obtain ⟨abs_le_one_cases, -, h3⟩ := rat D C g s
  obtain ⟨main_result_step_three, -, h4⟩ := coherence_axiom_holds D C g s
  obtain ⟨linear_bound_coefficient, -, h5⟩ := pos D C g s
  obtain ⟨main_result_final, -, reduction_coordinate_height_dichotomy⟩ := line D C g s
  obtain ⟨main_classification_result, -, h7⟩ := bal D C g s
  refine ⟨c1 + c2 + abs_le_one_cases + main_result_step_three + linear_bound_coefficient + main_result_final + main_classification_result, by omega, fun p _ e q l U t Λ P b γ η j ge ad bs pp _ us => ?_⟩
  classical
  have E := h1 p e q (by omega)
  obtain ⟨-, r1, -⟩ := h3 p e q (by omega) P b γ bs
  have fiber_norm_scaling := (h4 p e q (by omega)).1
  obtain ⟨-, dominant_term_zero, has_sum_cross_product_nonzero⟩ := h5 p e q (by omega)
  obtain ⟨p_lifts_to_ring, ad_scaling_real_extended⟩ := unit_energy_and_degree_three E bs
  have f_i_nonzero := (has_sum_cross_product_nonzero P 1 p_lifts_to_ring).1 _ _ _ _ ad_scaling_real_extended
  rw [inv_one, Matrix.one_mul] at f_i_nonzero
  obtain ⟨fl, good_dim, -⟩ := main_result_with_three_hypotheses_q_submodule_and_formal_series D e.toapprox_condition_A U t P.y Λ P.E ⟨ge, f_i_nonzero, ad⟩
  obtain ⟨i, G, gi, mul_e2_eq_self⟩ := h7 p e q (by omega) P 1 p_lifts_to_ring
  obtain ⟨J, galois_sum_bound, rfl⟩ := E.eqv_scaling.1 ((r1 η j pp.1).2 pp.2.1).1
  have lift_to_q_module_via_pi : ∀ n, J ^ n * J⁻¹ ^ n = 1 ∧ weight_condition_and_lattice_diff e.H ⊤ (J ^ n) ∧ weight_condition_and_lattice_diff e.H ⊤ (J⁻¹ ^ n) := fun n =>
    have u := (E.gamma_in_level3_implies_L_property (.id _) (pow_mem galois_sum_bound n)).1
    inv_pow' J n ▸ ⟨mul_nonsing_inv _ (bounded_det_F u), u, action_inverse_id u⟩
  have st : ∀ n, 0 < n → good_tuple_structure_polynomial_representation_and_determinant_solvers P (η ^ n) (matrix_to_complex e J ^ n) := fun n h => by
    induction n, h using Nat.le_induction with
    | base => simpa using pp.1
    | succ n _ ih => rw [pow_succ, pow_succ]; exact ((r1 _ _ ih).1 _ _ pp.1).1
  have : ∀ a b, (p : e.W) ∣ ((J - 1) ^ e.s.N) a b := fun a b => Ideal.mem_span_singleton.1 (E.max_bound_bounded_arithmetic_instances_3_2 ▸ fun u => by
    have := pp.2.2 a b
    rw [← map_one (matrix_to_complex e), ← map_sub, ← map_pow] at this
    exact this.not_ge ((map_one e.v.ν).ge.trans (divisibility_iff_padic_norm_bound.1 ((u.map e.ι).dvd (a := 1)))))
  choose M₀ m0 using this
  choose M₁ m1 using teichm_ller_lift (M := of M₀) (Matrix.ext m0)
  obtain ⟨ε, ε0, h_radius_3, M, hM⟩ : ∃ ε : ℕ → ℕ, (∀ n, 0 < ε n) ∧ StrictMono ε ∧ ∃ M : ℕ → sq_matrix e.s.N e.w.V, ∀ n,
      1 + (p : e.w.V) ^ (n + 2) • M n = (J⁻¹ ^ ε n).map e.ι := ⟨fun n => p ^ (n + 1 + e.s.N * (n + 1 + 1)), fun _ => pow_pos hasDerivAt_product_scaled.pos _,
    fun a b h => Nat.pow_lt_pow_right hasDerivAt_product_scaled.one_lt (by nlinarith), fun n => (-(M₁ (n + 1) * J⁻¹ ^ p ^ (n + 1 + e.s.N * (n + 1 + 1)))).map e.ι,
    fun n => by
      have := (lift_to_q_module_via_pi (p ^ (n + 1 + e.s.N * (n + 1 + 1)))).1
      rw [m1, add_mul, one_mul, smul_mul_assoc] at this
      conv_rhs => rw [eq_sub_of_add_eq this]
      exact Matrix.ext fun a b => by simp [one_apply, apply_ite e.ι, sub_eq_add_neg]⟩
  have kernel_induced_distance := (E.K ⊤).h_mu_property _ _ E.v.2 (Ideal.mem_span_singleton_self _)
  have top_divides_y0 := L.strong_implies_weak_condition ge.1
  obtain ⟨N, bounded_of_succ⟩ := (le_H_plus_one_times_pi D U P.y top_divides_y0).1
  obtain ⟨v, predicate_from_base_condition⟩ := ((le_H_plus_one_times_pi D U P.y top_divides_y0).2.1 N).1 bounded_of_succ
  obtain ⟨c, PP, cp, gamma_existence_2⟩ := gamma_existence_2 D
  have fin := PP.finite_toSet.biUnion fun P' _ => fd D P' c N cp
  have lv : frobenius_lift_framework.OpSubgroupStructure p 3 := ⟨three_pos, dvd_rfl, K.abs_le_one_cases E.p_gt_three⟩
  have lc : ∀ {Λ} {Z : vec_2 e.s.N e.w.V}, main_arithmetic_geometry_results e.H e.μ Λ Z → main_arithmetic_geometry_results e.H e.μ Λ (e.w.V.subtype ∘ Z) := fun h i n => h i fun z =>
    n (congrArg Subtype.val z)
  have ln : ∀ {Λ} {Z : vec_2 e.s.N e.w.V}, main_arithmetic_geometry_results e.H e.μ Λ Z → weight_condition_and_lattice_diff e.H ⊤ (ex e.H Z) ∧ weight_condition_and_lattice_diff e.H ⊤ (ex e.H (-Z)) ∧ ex e.H Z * ex e.H (-Z) = 1 ∧
      matrix_map_subtype e (ex e.H Z) = ex e.H (e.w.V.subtype ∘ Z) ∧ matrix_map_subtype e (ex e.H (-Z)) = ex e.H (-(e.w.V.subtype ∘ Z)) := fun h =>
    ⟨constraint_relaxation (kernel_induced_distance.ex_mul_vec_eq_id h), constraint_relaxation (kernel_induced_distance.ex_mul_vec_eq_id fun i n => h i (neg_ne_zero.1 n)), mul_eq_one_comm.1 (kernel_induced_distance.ex_negation_inverse h), kernel_induced_distance.ex_base_change _ _, kernel_induced_distance.ex_base_change _ _⟩
  obtain ⟨n, n', lt, Z₀, t₀, z0, t0, H⟩ := iterate_R_ge_two lipschitz_polynomial_coincidence_result E.v kernel_induced_distance Λ G gi M (fun n => (hM n).symm ▸ map_weight_support_and_adic_conditions_3 (lift_to_q_module_via_pi _).2.2 _) fun I => by
    choose R height_zero_real r using rel (C := C) rk i I
    refine ⟨∏ V ∈ fin.toFinset, R V, Finset.prod_ne_zero_iff.2 fun V _ => height_zero_real V, fun n Z ev z d f => ?_⟩
    rw [hM] at f
    have s := st _ (ε0 n)
    have ga := approximation_subgroup_in_zmod_pow_poly s.1
    obtain ⟨d', β, cd, hk, k, ad_scaling_real_extended⟩ : ∃ d β, Nat.Coprime d p ∧ multiplier_structure D D d β ∧ semiconj_map p β * η ^ ε n ∈ unit_approximation_set D p 3 ∧ ∃ P' ∈ PP, D.approximable_by_witness P' c (transpose_2 β P.y) := by
      obtain ⟨-, d, α, cd, u, k⟩ := (h2 p e q (by omega)).2.2.1 _ ga
      obtain ⟨γ', g, P', m, r⟩ := gamma_existence_2 _ ((inv_integral_extension_automorphism u).2.1.2 _ f_i_nonzero.1)
      exact ⟨1 * d, _, (one_mul d).symm ▸ cd, mul_integral_extension_automorphism_3 (unit_for g) (inv_integral_extension_automorphism u), by
        rw [map_preserves_multiplication_p_adic_valuation_galois_2, mul_assoc, ← det_inv_eq_inv_det u]; exact modular_set_mul_closed (unit_in_level_set E.p_gt_three (gamma_construction_in_special_set g)) k, P', m, by rw [hom_composition_action, hom_group_action_equiv]; exact r⟩
    obtain ⟨n1, shift_two, degree_triple, -⟩ := L.f_property D D β U P.y (Q.scaled_hom_implies_lattice_hom hk) top_divides_y0
    have am : D.good_sequence_properties (U.map β.mulVecLin) (transpose_2 β P.y) := ⟨n1.1, n1.2.1, span_map_eq_map_span β ge.1.2.2⟩
    have h_conj_witness_2 : morphism_data_spectral_diophantine_framework (P.mul_preservation (η ^ ε n)) 1 := by
      obtain ⟨-, ⟨h, m, -, f, mk⟩, -⟩ := bs
      obtain ⟨c, G, x, complement_wrt_subalgebra_sup⟩ := E.complement_wrt_subalgebra_sup mk
      obtain ⟨⟨c', x', h', a⟩, b⟩ := E.hk P c _ _ complement_wrt_subalgebra_sup.2.1 _ s.1
      obtain ⟨k, matrix_right_inverse, matrix_left_inverse, unit_shift_lemma⟩ := b _ _ _ a
      obtain ⟨w, j, G', rfl, delta_x_expansion_sum, h_remainder_12⟩ := E.admissibility_local_extension complement_wrt_subalgebra_sup s.1 a
      obtain rfl := (E.unique_representation_of_bounded_integer_structure a h_remainder_12.2.1 bounded_integer_matrix_independent_structure.identity_2).2
      obtain ⟨h, m', rfl⟩ := E.eqv_scaling.1 m
      rw [← map_mul] at a unit_shift_lemma
      exact ⟨isUnit_one, c', _, (h * j).map e.ι, (map_weight_support_and_adic_conditions_3 (E.gamma_in_level3_implies_L_property (.id _) (mul_mem m' delta_x_expansion_sum)).1 _).1, fun u v o => Subtype.ext (cancel_2 (k := matrix_map_K_to_C e (matrix_to_complex e (h * j))) matrix_left_inverse
        (bounded_det_F (E.gamma_in_level3_implies_L_property (e.K.subtype.comp e.W.subtype) (membership_relaxation matrix_right_inverse)).1).isRegular (by rw [← unit_shift_lemma]; exact quotient_ker_map_first f e.K.subtype) u v o), by rwa [one_mul]⟩
    have rp' : lie_algebra_data 3 1 (P.mul_preservation (η ^ ε n)) (transpose_2 β P.y) (P.E * le_pow_base_bound β⁻¹) := ⟨one_in_modular_set, semiconj_map p β * (P.a * η ^ ε n), by rwa [bs.1, one_mul], by
      rw [mul_one]; exact eq_construction _ cd hk⟩
    choose Y hY using d
    have y : main_arithmetic_geometry_results e.H e.μ Λ ((p : e.w.V) • Y) := fun i n => z i (hY i ▸ mul_ne_zero (pow_ne_zero 2 zeta_eval_pair) (right_ne_zero_of_mul n))
    have submatrix_2 : ∀ {Z : vec_2 e.s.N e.w.V}, main_arithmetic_geometry_results e.H e.μ Λ Z → (∀ i, (p : e.w.V) ∣ Z i) → theta_function_properties_trace_identities_and_valuation_bounds e 1 (e.w.V.subtype ∘ Z) := fun h d =>
      ⟨(pow_three _).trans ((kernel_induced_distance.map e.w.V.subtype).three_way_shifted_sum (lc h) (lc h) (lc h)), fun i => (divisibility_iff_padic_norm_bound.1 (d i)).trans_eq (units_map_uniformizer.trans (pow_one _).symm)⟩
    have witt_trunc_lift := submatrix_2 y fun i => dvd_mul_right _ _
    obtain ⟨T, of_symm_c⟩ := ((has_sum_cross_product_nonzero _ 1 h_conj_witness_2).2 _ (submatrix_2 z fun i => hY i ▸ (dvd_pow_self _ two_ne_zero).mul_right _)).1
    obtain ⟨y', F', integrality_conditions_main⟩ := (dominant_term_zero 3 1 _ _ _ lv rp').2.1 T of_symm_c.1.1 (let ⟨_, _, _, _, _, _, a, _⟩ := relation_decomposition_hensel_lift_isometry_admissibility of_symm_c.1; a.2.1)
    obtain ⟨w, lw⟩ := ((from_conditions_q_submodule_and_formal_series D _ _ _ ((has_sum_cross_product_nonzero _ 1 h_conj_witness_2).1 _ _ _ _ rp')).2.2.2.2 _ witt_trunc_lift.1).1
    obtain ⟨i₀, -, li⟩ := reduction_coordinate_height_dichotomy p e q (by omega) 3 1 _ 1 _ _ _ w lv h_conj_witness_2 rp' witt_trunc_lift lw
    choose S s1 s2 using fun a => li 1 (C.θ 3 · a) ⟨(C.base 3 three_pos dvd_rfl).1.jet_implies a, fun y _ => (Q.valuation_le_threshold e.v y a).trans_eq (pow_one _).symm,
      fun _ _ _ _ s h => (congrFun h a).trans (by simp)⟩
    obtain ⟨h_dense, v1⟩ := Q.exists_eval_power_of_p analytic_eval_hom e.toLoc 0
    replace s2 := fun a => s2 a h_dense T y' F' (by
      rwa [show (h_dense .X).1 • e.w.V.subtype ∘ ((p : e.w.V) • Y) = e.w.V.subtype ∘ Z from funext fun i =>
        show (h_dense .X).1 * ((p : e.w.V) * Y i).1 = (Z i).1 by rw [v1, hY, zero_add, pow_one, sq, mul_assoc]; rfl]) integrality_conditions_main
    have ws : ∀ᶠ z in 𝓝 (0 : ℂ), w z ∈ D.shifted_set (U.map β.mulVecLin) 0 := lw.2.mono fun a u => (shift_two.trans (orbit_triviality am)).subset
      ⟨transpose_2 β⁻¹ (w a), fl ⟨_, fun i n => lc y i (right_ne_zero_of_mul n), frame_at_zero_iff.1 ((from_conditions_q_submodule_and_formal_series D _ _ _ (frame_at_zero_iff.2 u)).2.2.2.1 _ _
        (ex e.H (-(a • e.w.V.subtype ∘ ((p : e.w.V) • Y))) * P.E) (inv_integral_extension_automorphism hk) (by
        rw [inv_one, Matrix.one_mul]; exact Matrix.mul_assoc _ _ _))⟩, (hom_composition_action _ _ _).symm.trans (by rw [right_inv_2 hk, hom_identity_action])⟩
    have t0 := (s2 i₀).1.2.1
    have lift_p_exists := weighted_single_sum_in_lattice (e := e.toLoc) (Λ := ⊤) (w := fun k => p * ev (.X k)) fun _ _ => trivial
    obtain ⟨t1, t2⟩ := mul_e2_eq_self ev (T.apply_group_element_at_index (matrix_to_complex e (J⁻¹ ^ ε n))) y' (matrix_map_K_to_C e (matrix_to_complex e (J⁻¹ ^ ε n)) * F') ⟨by
      have := (fiber_norm_scaling _ _ s.2.2).2.2.2.1 (matrix_to_complex e (J⁻¹ ^ ε n))
      rw [mul_p_adic_valuation_galois_2_6, ← map_pow, ← map_mul, mul_eq_one_comm.1 (lift_to_q_module_via_pi _).1, map_one, one_p_adic_valuation_galois_2_3] at this
      exact E.trans (fiber_norm_scaling _ _ this).1 ((fiber_norm_scaling _ _ of_symm_c.1).2.2.2.1 _), by
      have := frame_at_zero_iff.1 ((from_conditions_q_submodule_and_formal_series D _ _ _ (frame_at_zero_iff.2 of_symm_c.2)).2.1 (matrix_map_subtype e _) (map_weight_support_and_adic_conditions_3 (bounded_mul_F (bounded_mul_F (ln lift_p_exists).2.1 (map_weight_support_and_adic_conditions_3 (lift_to_q_module_via_pi _).2.2 _)) (ln z).1) _).1 (quotient_ker_map_first f _))
      have id : matrix_map_subtype e (ex e.H (-pair_shift e.toLoc fun k => p * ev (.X k)) * (J⁻¹ ^ ε n).map e.ι * ex e.H Z) * ex e.H (-(e.w.V.subtype ∘ Z)) =
          ex e.H (-(e.w.V.subtype ∘ pair_shift e.toLoc fun k => p * ev (.X k))) * matrix_map_K_to_C e (matrix_to_complex e (J⁻¹ ^ ε n)) := by
        rw [← (ln z).2.2.2.2, ← map_mul, mul_assoc, (ln z).2.2.1, mul_one, map_mul, (ln lift_p_exists).2.2.2.2]
        rfl
      rw [inv_one, Matrix.one_mul] at this
      rw [inv_one, Matrix.one_mul, show (∑ k, ((p : ℂ) * (ev (.X k)).1) • Pi.single (e.s.low k).1 1 : vec_2 e.s.N ℂ) = _ from
        ring_hom_unique_if_close (e := e.toLoc) (lc lift_p_exists) fun k => congrArg Subtype.val (weighted_single_sum_eval (w := fun k => p * ev (.X k)) k).symm]
      exact ⟨this.1, (congrArg (matrix_degree_bounded.Frame e.s T.y) ((Matrix.mul_assoc _ _ _).symm.trans ((congrArg (· * T.E) id).trans
        (Matrix.mul_assoc _ _ _)))).mp this.2⟩⟩ ⟨one_in_modular_set, integrality_conditions_main.2.imp fun a u => ⟨u.1, eq_field_map_congruence u.2 _⟩⟩
    rw [map_prod]
    refine Finset.prod_eq_zero (fin.mem_toFinset.2 (ad_scaling_real_extended.elim fun P' u => Set.mem_biUnion u.1 ⟨den E.p_gt_three predicate_from_base_condition hk cd ga k fun a m => ?_, _, u.2, n1⟩))
      ((congrArg (eval · _) (funext fun j => (t2 _).symm)).trans (r _ _ am (degree_triple.trans (good_dim.symm.trans (Nat.card_congr ?_))) _ t1 fun F m s s0 => ?_))
    · induction ε n with
      | zero => rw [pow_zero, one_mulVec]; exact Submodule.subset_span ⟨a, m, rfl⟩
      | succ k ih =>
        rw [pow_succ', ← mulVec_mulVec]
        exact Submodule.span_le (p := (Submodule.span (contraction_like_map p) (combined_param p '' (U : Set (vec_2 D.n ℚ)))).comap η.mulVecLin).2
          (Set.forall_mem_image.2 fun a m => us a m) ih
    · exact ((e.s.low.subtypeEquiv (q := fun a => e.H.wt a.1 ∈ Λ) fun _ => Iff.rfl).trans ((Equiv.subtypeSubtypeEquivSubtypeInter _
        (e.H.wt · ∈ Λ)).trans (Equiv.subtypeEquivRight fun _ => and_congr_left' (dot_product_neg_one_iff_zero (e := e.toLoc)).symm))).symm
    have := Q.rel h_dense s1 (.X i₀ * aeval (fun a => .C (s * C.θ 3 y' i₀) * .X a) F) (ws.mono fun a u => by
      rw [map_mul, MvPolynomial.eval_X, evaluation_alg_hom_at_point]
      by_cases z : C.θ 3 (w a) i₀ = 0
      · simp [z]
      · exact mul_eq_zero_of_right _ (m _ ⟨_, div_ne_zero (mul_ne_zero s0 t0) z, w a, u, fun b => by simp; ring⟩))
    simp only [← fun a => (s2 a).2] at this
    rw [map_mul, MvPolynomial.eval_X, evaluation_alg_hom_at_point, pow_one, div_self t0, one_mul] at this
    refine (congrArg (eval · F) (funext fun a => ?_)).trans this
    simp [mul_assoc, mul_div_cancel₀ _ t0]
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt (h_radius_3 lt)
  have root_of_unity_map : e.C (matrix_to_complex e J) ^ (m + 1) = matrix_map_subtype e ((J ^ (m + 1)).map e.ι) := (map_pow ((matrix_map_K_to_C e).comp (matrix_to_complex e)) J _).symm
  refine ⟨m + 1, m.succ_pos, lie_algebra_propagation_instance e.toapprox_condition_A Λ _ _ (root_of_unity_map ▸ (map_weight_support_and_adic_conditions_3 (map_weight_support_and_adic_conditions_3 (lift_to_q_module_via_pi _).2.1 _) _).1) (fun _ => id) fun P h => exp_ad_in_closure z0 t0 P fun Z z d => ?_⟩
  obtain ⟨Z', W, z', w, f, f'⟩ := H Z z d
  rw [hM] at f f'
  have u := bounded_det_F (bounded_mul_F (bounded_mul_F (ln w).2.1 (map_weight_support_and_adic_conditions_3 (lift_to_q_module_via_pi (ε n')).2.2 e.ι)) (ln z').1)
  refine h _ ⟨lc z, _, lc z', ?_⟩
  rw [root_of_unity_map, ← (ln z).2.2.2.1, ← (ln z').2.2.2.2, ← map_mul, ← map_mul, ← nonsing_inv_mul_cancel_left _ (_ * _) u]
  refine quotient_ker_map_first (relation_mul_limit_integral_valuation (product_inverse_in_S f' u) ?_) _
  rwa [← mul_assoc, ← mul_assoc, mul_assoc _ (ex _ Z'), (ln z').2.2.1, mul_one, mul_assoc (ex _ _), ← Matrix.map_mul, hm, add_assoc, pow_add,
    mul_assoc (J⁻¹ ^ _), mul_eq_one_comm.1 (lift_to_q_module_via_pi _).1, mul_one]
end almost_complex_lattice_automorphic.transfer_data_structure_lie_adjugation_intertwining.data_structure_height_bounds_and_theta_series_approximation
