import Proofs.coefficient_state_sequence
import Proofs.integrality_symplectic_height
import Proofs.determinant_eval_invariance
import Proofs.integer_rational_matrix

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace fast_growing_bounds_algebraic.transcendence_flatness_framework.approximation
open Matrix MvPolynomial almost_complex_lattice_automorphic almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic fast_growing_bounds_algebraic.K
open almost_complex_lattice_automorphic.H (map_submodule_by_linear)
open almost_complex_lattice_automorphic.transcendence_flatness_framework (coefficient_true_branch le_pow_base_bound diophantine_approx_class)
open almost_complex_lattice_automorphic.transcendence_flatness_framework.P (eval_product_decomposition eval_equiv_construction twist_trivial_on_invariant eval_preserves_domain eval_nonvanishing componentwise_preserves_property power_preserves_property_diagonalization_polynomial_relations)
open almost_complex_lattice_automorphic.Z.OpSubgroupStructure (matrix_Z_def galois_image_membership lift_to_set_member unit_in_set_implies_coprime group_element_gives_hom unit_mul_closed inv_unit_closed det_unit_of rat_matrix_smul_mem_integer_subring)
open almost_complex_lattice_automorphic.transfer_structure_congruence.Ab (divisibility_preserves_modular_property)
open fast_growing_bounds_algebraic.irreducible_triple_structure (contraction_like_map main_structure_valuation_subgroup_factorization data_structure_height_bounds_and_theta_series_approximation Val transcendence_period_bounds eval_le_constant_bound iterate_monotone_in_steps ackermann_level_ordering contracted_sum_monotone_in_ring elem_pred_monotone rho_fixes_matrix_kappa)
variable {D : data_bundle_almost_complex_lattice_automorphic} {α : sq_matrix D.n ℚ} {q k n r M Z : ℕ} {f : vec_2 D.n ℝ → ℂ} {θ g : vec_2 D.n ℝ → Fin r → ℂ} {y : vec_2 D.n ℝ} {F : ℕ → ℕ} {S : zeta_measure_structure}
  (lv : almost_complex_lattice_automorphic.F.theta_abelian_variety_heights) (it : good_tuple_structure_polynomial_representation_and_determinant_solvers.zilber_pink_proof) (cn : matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property) (sl : transfer_structure_congruence.SL)

theorem max_bound_bounded_arithmetic_instances_3_2 {κ : Type} [Fintype κ] (i₀ : κ) (x : κ → ℂ) : ∃ i, ‖x‖ ≤ ‖x i‖ :=
  have : Nonempty κ := ⟨i₀⟩
  (Finite.exists_max fun i => ‖x i‖).imp fun _ h => (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 h
theorem irrationality_coe_rat_to_real {z : ℚ} (h : vanishing_ideal_cone_geometry Z z) : vanishing_ideal_cone_geometry Z (z : ℝ) := h.imp fun P u => ⟨u.1, u.2.1, u.2.2.1,
  (Polynomial.aeval_algHom_apply (Rat.castHom ℝ).toIntAlgHom z P).trans (by rw [u.2.2.2, map_zero])⟩
def d_dx2 (θ g : vec_2 D.n ℝ → Fin r → ℂ) (n : ℕ) (x : vec_2 D.n ℝ) (p : Fin r × Fin r) : ℂ := θ x p.1 ^ n * g x p.2
theorem theta_g_product_in_set (B : growth_param_conditions Z) (l : n ≤ Z) (a : contraction_like_map Z (θ y)) (b : contraction_like_map Z (g y)) : contraction_like_map (A 2 Z) (d_dx2 θ g n y) := by
  obtain ⟨a0, s, s0, a⟩ := a
  obtain ⟨index_three, t, t0, b⟩ := b
  obtain ⟨i, u⟩ := Function.ne_iff.1 a0
  obtain ⟨j, v⟩ := Function.ne_iff.1 index_three
  refine ⟨Function.ne_iff.2 ⟨(i, j), mul_ne_zero (pow_ne_zero n u) v⟩, s ^ n * t, mul_ne_zero (pow_ne_zero n s0) t0, fun p => ?_⟩
  rw [d_dx2, mul_mul_mul_comm, ← mul_pow]
  exact abs_bound B (cauchy_approximation B (j := 0) (a p.1) l) (fast_growing_bounds_algebraic.transcendence_flatness_framework.coefficient_zero_on_inr (b p.2))
theorem theta_g_product_span_bound (W : good_tuple_structure_polynomial_representation_and_determinant_solvers.p_adic_condition D 3 θ k) {c : ℝ} (h : ∀ y ∈ D.X, ∃ j, ‖θ y‖ ≤ |c| * ‖g y j‖) : data_structure_height_bounds_and_theta_series_approximation D ((n + 1) * k) (d_dx2 θ g n) := by
  refine ⟨Nat.mul_pos n.succ_pos W.1, fun j f m => ?_⟩
  rw [mul_comm _ k, mul_assoc] at m
  obtain ⟨P, p, e⟩ := (W.2 _ f).1 m
  obtain ⟨C, b⟩ := irreducible_triple_structure.trivial_iteration_bounds.hb p
  refine ⟨|C| * |c| ^ j, fun y u => ?_⟩
  obtain ⟨l, v⟩ := h y u
  obtain ⟨i, w⟩ := max_bound_bounded_arithmetic_instances_3_2 l (θ y)
  have t : ‖θ y‖ ^ (n + 1) ≤ |c| * ‖d_dx2 θ g n y‖ := by
    have := norm_le_pi_norm (d_dx2 θ g n y) (i, l)
    rw [d_dx2, norm_mul, norm_pow] at this
    rw [pow_succ]
    exact (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) w n) v (norm_nonneg _) (by positivity)).trans
      ((mul_left_comm _ _ _).trans_le (mul_le_mul_of_nonneg_left this (abs_nonneg c)))
  rw [e y u, mul_assoc, ← mul_pow]
  refine (b _).trans (mul_le_mul (le_abs_self C) ?_ (by positivity) (abs_nonneg C))
  rw [pow_mul]
  exact pow_le_pow_left₀ (by positivity) t j
theorem main_approximation_step (le_H_plus_one_times_pi : almost_complex_lattice_automorphic.F.gram_matrix_determinant) (action_preserves_subspace_and_rank : almost_complex_lattice_automorphic.F.axiom_equivariance) (field_special_element_in_closure : almost_complex_lattice_automorphic.F.special_element_in_closure) (z : growth_param_conditions Z) (n : D.n ≤ Z) (h : D.matroid_isomorphism D α) (s : neighborhood_structure Z α) (c : main_structure_valuation_subgroup_factorization D Z y) :
    main_structure_valuation_subgroup_factorization D (A 1 Z) (map_submodule_by_linear D α y) := by
  obtain ⟨-, -, a, b, -⟩ := action_preserves_subspace_and_rank D D _ _ y h (L.strong_implies_weak_condition (le_H_plus_one_times_pi D ⊤ y ⟨c.1.1, fun _ _ _ _ => trivial, fun _ _ => L.mem_real_span_top⟩).2.2.2.2.1)
  exact ⟨((field_special_element_in_closure D).2.1 _ (eval_preserves_domain h c.1.1)).2 ((congrArg (D.product_height · _) b).trans (a.trans (((field_special_element_in_closure D).2.1 y c.1.1).1 c.1))),
    irreducible_triple_structure.trivial_iteration_bounds.map_submodule_by_linear z n (fun x => irrationality_coe_rat_to_real (s x.1 x.2.1)) c.2⟩
theorem co (G : fast_growing_structure F) (nm : uniform_filtration_lift_structure F S) (sd : bounded_integral_element_bounded_integrality D Z) (l : OpSubgroupStructure M Z) (c : main_structure_valuation_subgroup_factorization D Z y) : complex_invariance (F (F Z)) (theta_span_condition_cyclotomic_field_height_bounds D ((S.C D).θ M)) := by
  have z : map_to_real_x (0 : sq_matrix D.n ℚ) = 0 := Matrix.map_zero _ Rat.cast_zero
  have d := nm.to_onnf_abbrev D D 0 y M M Z sd sd l l (fun _ _ => tower_exp_and_integral_bounds.zero_bounded_tower_exp_and_integral_bounds (l.1.trans_le l.2.2)) c.2
    ⟨fun x => by simp, ⟨by rw [z, Matrix.mul_zero], c.1.2⟩, fun x _ => by rw [z, zero_mulVec, zero_add]; exact c.1.1⟩
  simp only [z, zero_mulVec, zero_add] at d
  have r := (nm.nm D M Z sd l).r
  have B : growth_param_conditions (F Z) := sd.1.trans (eval_le_constant_bound G Z)
  generalize (S.C D).θ M = θ at *
  have := holds_free_lattice_evaluation.K_satisfies_bounded_equivalence_instance.sc_from_ack_two B
  have : sc_reaches_class (sc_from_ack_two B) ((S.C D).r M) 0 := ⟨r⟩
  have := (class_bounded_equivalence.of_exists_and_bound (s := sc_from_ack_two B) d).comp
  have e : complex_invariance (A 9 (F Z)) fun x : Fin ((S.C D).r M) → ℂ => ∃ a, pair_in_scaled_fiber_product D.X θ (fun _ => θ y) (x, a) := bounded_equivalence_monotone (sc_from_ack_two B) 9
  have e' : (fun x : Fin ((S.C D).r M) → ℂ => ∃ a, pair_in_scaled_fiber_product D.X θ (fun _ => θ y) (x, a)) = theta_span_condition_cyclotomic_field_height_bounds D θ := _root_.funext fun x => propext
    ⟨fun ⟨_, u, m, s, _, a, _, b⟩ => ⟨u, m, s, a, congrArg Prod.fst b⟩,
      fun ⟨u, m, s, a, b⟩ => ⟨_, u, m, s, 1, a, one_ne_zero, Prod.ext b rfl⟩⟩
  rw [e'] at e
  exact rho_fixes_matrix_kappa e (G.le _)

include lv it in
theorem extract_witness_from_existential_bounded_field_degree_framework {𝒯} (B : D.Base 3 θ 𝒯) (W : good_tuple_structure_polynomial_representation_and_determinant_solvers.p_adic_condition D 3 θ k) (p : 0 < M) (m : D.symplectic_change_of_basis M k f) : ∃ c : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ c * ‖θ y‖ := by
  have L := matrix_determinant_diophantine_approximation.J.compatible_structure_canonical_family (D := D) lv p
  obtain ⟨P, o, e⟩ := it D 3 _ θ 𝒯 (by decide) dvd_rfl B k 1 _ f m.1 W ⟨L.1, ⟨L.2.1.ne'⟩⟩ fun γ i y u => by
    rw [mul_one]; exact m.2 γ i.1 y u
  refine (irreducible_triple_structure.trivial_iteration_bounds.bool_flag_fin4 o 1).imp fun c h y u => ?_
  have ρ := norm_pos_iff.2 (B.model.ne y u)
  have := h _ (by rw [norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ ρ.ne']) _ (e (‖θ y‖ : ℂ)⁻¹ y u)
  rwa [pow_one, norm_mul, norm_inv, Complex.norm_real, norm_norm, inv_mul_le_iff₀' ρ] at this
include cn sl
theorem scaled_function_span (h : D.matroid_isomorphism D α) (a : q • α ∈ matrix_Z_def D.n) (a' : q • α⁻¹ ∈ matrix_Z_def D.n) (m : D.symplectic_change_of_basis 3 k f) : D.symplectic_change_of_basis (3 * q ^ 2) k (almost_complex_lattice_automorphic.transcendence_flatness_framework.e_is_idempotent α k f) := by
  obtain ⟨M, -, s⟩ := (sl D α h).1 3 three_pos
  refine ⟨(s k f m).1, fun γ i y u => ?_⟩
  obtain ⟨S, s, e⟩ := galois_image_membership h a a' dvd_rfl (unit_in_set_implies_coprime i)
  obtain ⟨δ, d, e'⟩ := lift_to_set_member (unit_mul_closed (unit_mul_closed h (group_element_gives_hom i)) (inv_unit_closed h)) s e
  have e1 := eval_product_decomposition cn (α := α) (k := k) (f := f) (group_element_gives_hom i) u
  have e2 := eval_product_decomposition cn (α := int_vec_to_rat δ) (k := k) (f := f) h u
  rw [eval_equiv_construction] at e1 e2
  rw [e', mul_assoc, nonsing_inv_mul _ (det_unit_of h), mul_one, e1] at e2
  have g_inverse_lipschitz : almost_complex_lattice_automorphic.transcendence_flatness_framework.e_is_idempotent α k (matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D δ k f) y = almost_complex_lattice_automorphic.transcendence_flatness_framework.e_is_idempotent α k f y := congrArg (· / _) (twist_trivial_on_invariant cn m d (eval_preserves_domain h u))
  exact ((div_eq_iff (pow_ne_zero k (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.vector_x cn (group_action_analytic_solution.polynomial_data_structure.membership_implies_condition i) u).1)).1 (e2.trans g_inverse_lipschitz)).trans (mul_comm _ _)
include lv it
theorem low {𝒯} (B : D.Base 3 θ 𝒯) (W : good_tuple_structure_polynomial_representation_and_determinant_solvers.p_adic_condition D 3 θ k) (h : D.matroid_isomorphism D α) :
    ∃ c : ℝ, ∀ y ∈ D.X, ∃ j, ‖θ y‖ ≤ |c| * ‖almost_complex_lattice_automorphic.transcendence_flatness_framework.e_is_idempotent α k (θ · j) y‖ := by
  obtain ⟨M, p, s⟩ := (sl D _ (inv_unit_closed h)).1 3 three_pos
  choose c hc using fun i => extract_witness_from_existential_bounded_field_degree_framework lv it (f := almost_complex_lattice_automorphic.transcendence_flatness_framework.e_is_idempotent α⁻¹ k (θ · i)) B W p (s k _ (componentwise_preserves_property W i))
  obtain ⟨C, l⟩ := Finite.exists_le c
  refine ⟨C, fun y u => ?_⟩
  obtain ⟨i₀, -⟩ := Function.ne_iff.1 (B.model.ne y u)
  obtain ⟨i, a⟩ := max_bound_bounded_arithmetic_instances_3_2 i₀ (θ y)
  obtain ⟨j, b⟩ := max_bound_bounded_arithmetic_instances_3_2 i₀ (θ (map_submodule_by_linear D α y))
  have e := eval_product_decomposition cn (α := α⁻¹) (k := k) (f := (θ · i)) h u
  rw [nonsing_inv_mul _ (det_unit_of h), ← show int_vec_to_rat (1 : gl_int D.n) = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one, eval_equiv_construction,
    twist_trivial_on_invariant cn (componentwise_preserves_property W i) (one_mem _) u] at e
  refine ⟨j, a.trans ((congrArg norm e).trans_le ?_)⟩
  change ‖almost_complex_lattice_automorphic.transcendence_flatness_framework.e_is_idempotent α⁻¹ k (θ · i) (map_submodule_by_linear D α y) / D.twisted_determinant (le_pow_base_bound α) y ^ k‖ ≤ |C| * ‖θ (map_submodule_by_linear D α y) j / D.twisted_determinant (le_pow_base_bound α) y ^ k‖
  rw [norm_div, norm_div, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right ((hc i _ (eval_preserves_domain h u)).trans (mul_le_mul ((l i).trans (le_abs_self C)) b (norm_nonneg _) (abs_nonneg C)))
    (norm_nonneg _)

variable (ho : good_tuple_structure_polynomial_representation_and_determinant_solvers.automorphic_function_algebra) (le_H_plus_one_times_pi : almost_complex_lattice_automorphic.F.gram_matrix_determinant) (action_preserves_subspace_and_rank : almost_complex_lattice_automorphic.F.axiom_equivariance) (field_special_element_in_closure : almost_complex_lattice_automorphic.F.special_element_in_closure) (matrix_entry_bound_conjTranspose : group_action_analytic_solution.domain_topology_conditions) (G : fast_growing_structure F) (nm : uniform_filtration_lift_structure F S)
include ho le_H_plus_one_times_pi action_preserves_subspace_and_rank field_special_element_in_closure G nm
theorem one_point_to_pair_snd (to_rat_alg_hom : approximation_data_main.valuation_pair_statement F) (va : approximation_data_main.main_axiom_system F S) {B Y : ℕ} (sd : bounded_integral_element_bounded_integrality D B) (W : good_tuple_structure_polynomial_representation_and_determinant_solvers.p_adic_condition D 3 ((S.C D).θ 3) k) (matrix_right_inverse : k ≤ B) (r1 : (S.C D).r 3 ≤ B)
    (c : main_structure_valuation_subgroup_factorization D B y) (l : q ≤ B) (p : 0 < q) (d : diophantine_approx_class D q α) (s : neighborhood_structure B α) (box_nat : F^[30] B ≤ Y) : theta_moment_conditions (S.C D) k Y y α := by
  have u := eval_le_constant_bound G
  have up : ∀ j ≤ 30, F^[j] B ≤ Y := fun j e => (iterate_monotone_in_steps G e B).trans box_nat
  have : sc_reaches_class (iterated_ack_right_bound sd.1) q 0 := ⟨l⟩
  have iterated_schwartz_lemma_alg_closed : OpSubgroupStructure (3 * q ^ 2) (F B) := ⟨by positivity, dvd_mul_right _ _, irreducible_triple_structure.trivial_iteration_bounds.tree_edge G (ackermann_bound_index_leq_A1 sd.1 _)⟩
  have m_divisible_by_three : OpSubgroupStructure 3 B := ⟨by decide, dvd_rfl, le_trans (by decide) sd.1⟩
  have f1 := fun i => scaled_function_span cn sl d.1.1 (rat_matrix_smul_mem_integer_subring d.1.2) (rat_matrix_smul_mem_integer_subring d.2.1.2) (componentwise_preserves_property W i)
  generalize 3 * q ^ 2 = M at iterated_schwartz_lemma_alg_closed f1
  have s1 := contracted_sum_monotone_in_ring sd (u B)
  have N := nm.nm D M _ s1 iterated_schwartz_lemma_alg_closed
  obtain ⟨k', matrix_left_inverse, bs⟩ := N.bs
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero bs.2.1.ne'
  have k_leq_R_bound := (u B).trans (u _)
  have card_le_two_pow_T := k_leq_R_bound.trans (u _)
  have etale_lifting : growth_param_conditions (F (F B)) := le_trans sd.1 k_leq_R_bound
  have : sc_reaches_class (iterated_ack_right_bound etale_lifting) n 0 := ⟨n.le_succ.trans matrix_left_inverse⟩
  have : sc_reaches_class (iterated_ack_right_bound etale_lifting) k 0 := ⟨matrix_right_inverse.trans k_leq_R_bound⟩
  have : sc_reaches_class (iterated_ack_right_bound etale_lifting) ((S.C D).r M) 0 := ⟨N.r⟩
  have : sc_reaches_class (iterated_ack_right_bound etale_lifting) ((S.C D).r 3) 0 := ⟨r1.trans k_leq_R_bound⟩
  have sz : n + 1 + (S.C D).r M + k + (S.C D).r 3 * (S.C D).r 3 ≤ F (F (F B)) := irreducible_triple_structure.trivial_iteration_bounds.tree_edge G (ackermann_bound_index_leq_A1 etale_lifting _)
  have l_fixes_vector_c : F ≤ F^[3] := fun x => iterate_monotone_in_steps G (j := 1) (k := 3) (by decide) x
  have unit_divisor : Val F D (F B) ((S.C D).θ M) := va D M _ s1 iterated_schwartz_lemma_alg_closed
  have v3 : Val F D B ((S.C D).θ 3) := va D 3 B sd m_divisible_by_three
  have f_i_nonzero := fun i => divisibility_preserves_modular_property lv iterated_schwartz_lemma_alg_closed.2.1 (componentwise_preserves_property W i)
  have T : ∀ g : _ → Fin _ → ℂ, (∀ j, D.symplectic_change_of_basis M k (g · j)) → (∃ c : ℝ, ∀ y ∈ D.X, ∃ j, ‖(S.C D).θ 3 y‖ ≤ |c| * ‖g y j‖) →
      (∀ Z ≥ B, ∀ x, main_structure_valuation_subgroup_factorization D Z x → contraction_like_map (F (F Z)) (g x)) → ∀ i, transcendence_period_bounds D (vanishing_ideal_cone_geometry Y) k ((S.C D).θ M) fun x j => d_dx2 ((S.C D).θ 3) g n x (i, j) := by
    rintro g fg ⟨c, hc⟩ common_zero_exists_for_analytic_family i
    obtain ⟨t, P, t0, h⟩ := irreducible_triple_structure.trivial_iteration_bounds.g_implies_property lv (fun D M a b => ⟨_, _, _, ((S.C D).base M a b).1⟩) it ho (irreducible_triple_structure.iterate_positive_growth G (j := 3) (by decide)) D B
      (irreducible_triple_structure.good_bound_structure_approximation_hypotheses_valuation_definitions.mono l_fixes_vector_c le_rfl (to_rat_alg_hom D B sd).1) _ card_le_two_pow_T M (n + 1) _ _ k _ (d_dx2 ((S.C D).θ 3) g n) (irreducible_triple_structure.good_parameters_monotone_in_ring iterated_schwartz_lemma_alg_closed ((u _).trans (u _))) (by simpa using sz)
      (irreducible_triple_structure.galois_descent_from_polynomial_parametrization bs) (irreducible_triple_structure.Val.mono l_fixes_vector_c ((u _).trans (u _)) unit_divisor)
      (fun p => by rw [add_one_mul]; exact almost_complex_lattice_automorphic.transfer_structure_congruence.Ab.bounded_fn_mul (power_preserves_property_diagonalization_polynomial_relations (f_i_nonzero p.1) n) (fg p.2)) (theta_g_product_span_bound W hc) fun Z z x m =>
        (theta_g_product_in_set (le_trans sd.1 ((card_le_two_pow_T.trans z).trans ((u Z).trans (u _)))) ((n.le_succ.trans matrix_left_inverse).trans (G.mono (G.mono (card_le_two_pow_T.trans z))))
          ((v3 Z (card_le_two_pow_T.trans z) x m).mono (u _)) (common_zero_exists_for_analytic_family Z (card_le_two_pow_T.trans z) x m)).mono ((ackermann_level_ordering (by decide) _).trans (G.le _))
    exact ⟨t, fun j => P (i, j), t0, fun j => ⟨(h _).1, fun m => elem_pred_monotone ((h _).2.1 m) (up 30 le_rfl), (h (i, j)).2.2⟩⟩
  have b := ((S.C D).base 3 (by decide) dvd_rfl).1
  refine ⟨M, n + 1, iterated_schwartz_lemma_alg_closed.1, iterated_schwartz_lemma_alg_closed.2.1, (irreducible_triple_structure.galois_descent_from_polynomial_parametrization bs).2, (le_trans (by omega) sz).trans (up 3 (by decide)), f1,
    rho_fixes_matrix_kappa (co G nm s1 iterated_schwartz_lemma_alg_closed (c.mono (u B))) (up 3 (by decide)), (unit_divisor _ le_rfl y (c.mono (u B))).mono (up 2 (by decide)),
    (v3 B le_rfl y c).mono (up 1 (by decide)), fun i => ⟨T _ f_i_nonzero ⟨1, fun y m => ?_⟩ (fun Z z x m => (v3 Z z x m).mono (u _)) i,
      T (fun x j => almost_complex_lattice_automorphic.transcendence_flatness_framework.e_is_idempotent α k (coefficient_true_branch (S.C D) j) x) f1 (low lv it cn sl b W d.1.1) (fun Z z x m => ?_) i⟩⟩
  · simpa only [abs_one, one_mul] using max_bound_bounded_arithmetic_instances_3_2 i _
  · have z' := contracted_sum_monotone_in_ring sd z
    have := irreducible_triple_structure.trivial_iteration_bounds.pair_matrix_linear_map_mul (v3 _ (z.trans (u Z)) _ ((main_approximation_step le_H_plus_one_times_pi action_preserves_subspace_and_rank field_special_element_in_closure z'.1 z'.2.1.1 d.1.1 (irreducible_triple_structure.degree_bound_structure_monotone_in_ring s z) m).mono (irreducible_triple_structure.trivial_iteration_bounds.tree_edge G le_rfl)))
      (inv_ne_zero (pow_ne_zero k (eval_nonvanishing cn d.1.1 m.1.1)))
    simp only [← div_eq_inv_mul] at this
    exact this
variable (cm : diophantine_approximation_and_covering.matrix_entrywise_bounded_analytic F) (to_rat_alg_hom : approximation_data_main.valuation_pair_statement F) (va : approximation_data_main.main_axiom_system F S) (wr : approximation_data_main.coefficient_bound_instance F S)
include matrix_entry_bound_conjTranspose cm to_rat_alg_hom va wr
theorem iterated_growth_bound_theta_product_approximation_growth {H : ℕ → ℕ} (hH : ∀ x, F^[30] x ≤ H x) {R R' : ℕ} (sd : bounded_integral_element_bounded_integrality D R) (l : F (F (F R)) ≤ R') : both_parts_in_set H (S.C D) R' := by
  have u := eval_le_constant_bound G
  have choice_q_H_pi_bound := (u _).trans l
  have l1 := (u _).trans choice_q_H_pi_bound
  have p_adic_prime_nonzero := (u _).trans l1
  have m_divisible_by_three : ∀ x, growth_param_conditions x → OpSubgroupStructure 3 x := fun x b => ⟨by decide, dvd_rfl, le_trans (by decide) b⟩
  have s1 := contracted_sum_monotone_in_ring sd (u R)
  have N := nm.nm D 3 R sd (m_divisible_by_three R sd.1)
  obtain ⟨k, matrix_right_inverse, bs⟩ := N.bs
  obtain ⟨c, -⟩ := matrix_entry_bound_conjTranspose D
  obtain ⟨y, m, a, e⟩ := cm D R _ sd le_rfl
  have cayley_transform_cayley_transform_exponential : main_structure_valuation_subgroup_factorization D (F R) y := ⟨⟨m.1, e⟩, a⟩
  obtain ⟨t, Q, t0, h⟩ := wr D 3 _ s1 (m_divisible_by_three _ s1.1) c k matrix_right_inverse bs
  have cN : c.N ≤ D.n := by simpa using LinearMap.finrank_le_finrank_of_injective (f := c.B.mulVecLin) c.op.2.2.2.1
  have : sc_reaches_class (iterated_ack_right_bound s1.1) c.N 0 := ⟨cN.trans s1.2.1.1⟩
  have : sc_reaches_class (iterated_ack_right_bound s1.1) k 0 := ⟨matrix_right_inverse⟩
  have : sc_reaches_class (iterated_ack_right_bound s1.1) ((S.C D).r 3) 0 := ⟨N.r⟩
  refine ⟨contracted_sum_monotone_in_ring sd p_adic_prime_nonzero, irreducible_triple_structure.bounded_group_generation_monotone_in_radius ((to_rat_alg_hom D R sd).1.gen R le_rfl 3 (m_divisible_by_three R sd.1)) l1, elem_pred_monotone N.ζ l1, rho_fixes_matrix_kappa (co G nm s1 (m_divisible_by_three _ s1.1) cayley_transform_cayley_transform_exponential) l, c, k, t⁻¹, y,
    (irreducible_triple_structure.galois_descent_from_polynomial_parametrization bs).2, (irreducible_triple_structure.trivial_iteration_bounds.tree_edge G (ackermann_bound_index_leq_A1 s1.1 _)).trans choice_q_H_pi_bound, ⟨inv_ne_zero t0, fun I => ⟨Q I, by rw [mul_comm]; exact (h I).1,
      fun ν => elem_pred_monotone ((h I).2.1 ν) choice_q_H_pi_bound, fun x v => (congrArg (t⁻¹ * ·) ((h I).2.2 x v)).trans (inv_mul_cancel_left₀ t0 _)⟩⟩, cayley_transform_cayley_transform_exponential.mono l1,
    fun B b q lq α p d s => one_point_to_pair_snd lv it cn sl ho le_H_plus_one_times_pi action_preserves_subspace_and_rank field_special_element_in_closure G nm to_rat_alg_hom va (contracted_sum_monotone_in_ring sd (p_adic_prime_nonzero.trans b)) (irreducible_triple_structure.galois_descent_from_polynomial_parametrization bs).2 (matrix_right_inverse.trans (l1.trans b))
      (N.r.trans (l1.trans b)) (cayley_transform_cayley_transform_exponential.mono (l1.trans b)) lq p d s (hH B)⟩
theorem triple_iteration_growth (D : data_bundle_almost_complex_lattice_automorphic) (R : ℕ) (sd : bounded_integral_element_bounded_integrality D R) : both_parts_in_set (iterate_99^[3] F) (S.C D) (iterate_99^[3] F R) := by
  rw [irreducible_triple_structure.iterate_eq_power_99]
  exact iterated_growth_bound_theta_product_approximation_growth lv it cn sl ho le_H_plus_one_times_pi action_preserves_subspace_and_rank field_special_element_in_closure matrix_entry_bound_conjTranspose G nm cm to_rat_alg_hom va wr (iterate_monotone_in_steps G (by norm_num)) sd (iterate_monotone_in_steps G (j := 3) (by norm_num) R)

end fast_growing_bounds_algebraic.transcendence_flatness_framework.approximation
