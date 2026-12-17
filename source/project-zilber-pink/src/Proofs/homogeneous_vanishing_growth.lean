import Proofs.schwarz_lemma_bound_2
import Proofs.determinant_denominator_bound
import Proofs.composed_map_nonvanishing
import Proofs.adic_approximation_represent
import Proofs.homogeneous_ideal_approximation

set_option autoImplicit false
set_option synthInstance.maxSize 9999
namespace fast_growing_bounds_algebraic.irreducible_triple_structure.homogeneous_vanishing_approximation
open almost_complex_lattice_automorphic fast_growing_bounds_algebraic.K Matrix MvPolynomial Filter Topology smoothness_elimination_density.K
open W (derivation_as_end integrality_conditions_main)
open trivial_iteration_bounds (hom)
variable {D : data_bundle_almost_complex_lattice_automorphic} {κ : Type} {M w r Z Δ d₀ : ℕ} {β : Fin (derivation_as_end D) → vec_2 D.n ℂ} {cd : vec_2 D.n ℝ → Fin (derivation_as_end D) → ℂ} {y₀ : vec_2 D.n ℝ}
  {η : vec_2 D.n ℝ → Fin r → ℂ} {𝒞 : vec_2 D.n ℝ → Prop}
open trivial_iteration_bounds (bounded_vanishing_extends fintype_index approximation_extension_with_vanishing hb pair_matrix_linear_map_mul)
open matrix_determinant_diophantine_approximation.J (meet_infimum_predicate_transfer compatible_structure_canonical_family)
structure good_element_structure_graded_factorization_step : Prop where
  (lv : almost_complex_lattice_automorphic.F.theta_abelian_variety_heights) (le_H_plus_one_times_pi : almost_complex_lattice_automorphic.F.gram_matrix_determinant) (action_preserves_subspace_and_rank : almost_complex_lattice_automorphic.F.axiom_equivariance) (field_special_element_in_closure : almost_complex_lattice_automorphic.F.special_element_in_closure) (mul_e2_eq_self : divisibility_base_property) (it : good_tuple_structure_polynomial_representation_and_determinant_solvers.zilber_pink_proof) (ho : good_tuple_structure_polynomial_representation_and_determinant_solvers.automorphic_function_algebra) (commutator_x : smoothness_elimination_density.m_def_5) (ja : smoothness_elimination_density.transfer_data_property)
  (pr : matrix_determinant_diophantine_approximation.compact_escape_bound) (id : galois_descent_framework.analytic_function_axioms) (dg : bounded_ratio_property) (li : local_constancy_from_eigenvalue)
variable {F : ℕ → ℕ}
theorem divisibility_implies_property (block_matrix_type : 3 ∣ M) (h : good_tuple_structure_polynomial_representation_and_determinant_solvers.p_adic_condition D M η w) : data_structure_height_bounds_and_theta_series_approximation D w η := ⟨h.1, fun j f a =>
  let ⟨_, p1, p2⟩ := (h.2 j f).1 (bound_monotone_in_modulus a block_matrix_type); (hb p1).imp fun _ c y m => (congrArg norm (p2 y m)).trans_le (c _)⟩
theorem prod_pow_units (g : fast_growing_structure F) {R : ℕ} (z : growth_param_conditions R) : ∃ L : ℕ → ℕ, Monotone L ∧ L 0 = R ∧ (∀ i, L (i + 1) = F (L i)) ∧ (∀ i, growth_param_conditions (L i)) ∧
    (∀ i k, k ≤ 9 → A k (L i) ≤ L (i + 1)) ∧ ∀ i, L i = F^[i] R :=
  ⟨fun i => F^[i] R, fun _ _ h => iterate_monotone_in_steps g h R, rfl, fun i => Function.iterate_succ_apply' F i R, fun i => le_trans z (iterate_monotone_in_steps g i.zero_le R),
    fun i _ h => ((ackermann_level_ordering h _).trans (g.le _)).trans_eq (Function.iterate_succ_apply' F i R).symm, fun _ => rfl⟩
theorem weight_function_sieve_bilinear_intersection_axioms {e N K : ℕ} (z : growth_param_conditions Z) (a : e ≤ Z) (b : w ≤ Z) (c : r ≤ Z) (d : N ≤ Z) (k : K ≤ Z) : w * (N.factorial ^ 2 * K) ≤ A 1 Z ∧
    e + 1 + 1 ≤ A 1 Z ∧ (e + 1) * (N * (w * (e + 1) + 1) ^ e + 1) ≤ A 1 Z ∧ w * (e + 1) + 1 ≤ A 1 Z ∧ r ^ (e + 1) ≤ A 1 Z ∧
      (r + r) * (w * N) + (w * K + w * K) ≤ A 1 Z ∧ w * K + (N + r ^ K) ≤ A 1 Z :=
  have : sc_reaches_class (iterated_ack_right_bound z) e 0 := ⟨a⟩
  have : sc_reaches_class (iterated_ack_right_bound z) w 0 := ⟨b⟩
  have : sc_reaches_class (iterated_ack_right_bound z) r 0 := ⟨c⟩
  have : sc_reaches_class (iterated_ack_right_bound z) N 0 := ⟨d⟩
  have : sc_reaches_class (iterated_ack_right_bound z) K 0 := ⟨k⟩
  ⟨ackermann_bound_index_leq_A1 z _, ackermann_bound_index_leq_A1 z _, ackermann_bound_index_leq_A1 z _, ackermann_bound_index_leq_A1 z _, ackermann_bound_index_leq_A1 z _, ackermann_bound_index_leq_A1 z _, ackermann_bound_index_leq_A1 z _⟩
theorem growth_rate_existence (H : good_element_structure_graded_factorization_step) (le_add_dup : invertible_scaling_element_exists_approximation_hypotheses_valuation_definitions (A 20)) (g : fast_growing_structure F) : jacobian_determinant_bound_group_action_analytic_solution F := fun D R q hs B b M w r η β m l u v hβ => by
  obtain ⟨L, monomial_to_poly, p_adic_prime_nonzero, monomial_inverse_map, f_preserves_bound, la, li⟩ := prod_pow_units g (le_trans q.sd.1 b)
  have lb : ∀ i, B ≤ L i := fun i => p_adic_prime_nonzero.ge.trans (monomial_to_poly i.zero_le)
  have sd := fun i => contracted_sum_monotone_in_ring q.sd (b.trans (lb i))
  have w_of_EE_identity := fun i => (le_of_add_le_left l).trans (lb i)
  have r1 := fun i => (le_of_add_le_right l).trans (lb i)
  have e1 : ∀ i, derivation_as_end D ≤ L i := fun i => ((Nat.div_le_self _ _).trans (rank_le_width _)).trans (sd i).2.1.1
  obtain ⟨cd, c⟩ := ex H.commutator_x hβ
  obtain ⟨y₀, c₀⟩ : ∃ y, main_structure_valuation_subgroup_factorization D (L 2) y := by_contra fun n => one_ne_zero (bounded_vanishing_extends H.lv g q b m (Nat.zero_le _) (bounded_fn_constant 1)
    (fun y c => absurd ⟨y, by rwa [monomial_inverse_map, monomial_inverse_map, p_adic_prime_nonzero]⟩ n) _ (mem_connectedComponentIn D.mem))
  obtain ⟨α, a1, -, fiber_norm_scaling⟩ := le_add_dup D _ y₀ (sd 2) c₀
  replace a1 : neighborhood_structure (L 5) α := degree_bound_structure_monotone_in_ring a1 (by rw [li 5, li 2]; exact (infl_bound_via_A g (n := 3) (by omega) _).trans_eq (Function.iterate_add_apply F 3 2 B).symm)
  obtain ⟨δ, h⟩ := mul_preservation c H.ja fiber_norm_scaling.1.1 (fun i k => den_divisibility (a1 i k)) (Nat.factorial_pos _)
  have q0 := mul_pos (Nat.pow_pos (n := 2) (L 5).factorial_pos) (det_nat_abs_pos (D := D))
  have m1 : OpSubgroupStructure (M * _) (L 6) := ⟨mul_pos m.1 q0, m.2.1.mul_right _, (weight_function_sieve_bilinear_intersection_axioms (f_preserves_bound 5) (e1 5) (m.2.2.trans (lb 5)) (r1 5) le_rfl
    ((det_minor_abs_bound (sd 4)).trans (la 4 1 (by omega)))).1.trans (la 5 1 (by omega))⟩
  generalize (L 5).factorial ^ 2 * _ = q₀ at h q0 m1
  obtain ⟨_, r', η', ⟨a, rfl⟩, l', u', v'⟩ := hs _ (b.trans (lb 6)) _ w m1 u.2.1 (w_of_EE_identity 6)
  rw [← monomial_inverse_map] at l'
  have a0 : 0 < a := Nat.pos_of_mul_pos_left u'.2.1
  have a7 : a ≤ L 7 := (Nat.le_mul_of_pos_left a u.2.1).trans (le_of_add_le_left l')
  obtain ⟨-, s1, s2, cancellation_mod_three, existence_bound_nat_param, -⟩ := weight_function_sieve_bilinear_intersection_axioms (f_preserves_bound 8) (e1 8) (w_of_EE_identity 8) (r1 8) le_rfl le_rfl
  have galois_gl_finite_fiber_3 := la 8 1 (by omega)
  have property_embedding_monotone_in_R : ∀ k ≤ A 1 (L 9), ∀ f, D.symplectic_change_of_basis (M * q₀) k f → (∀ y, main_structure_valuation_subgroup_factorization D (L 11) y → f y = 0) → ∀ y ∈ D.X, f y = 0 := fun k p f a => by
    rw [monomial_inverse_map, monomial_inverse_map]
    exact bounded_vanishing_extends H.lv g q (b.trans (lb 9)) (good_parameters_monotone_in_ring m1 (monomial_to_poly (by omega))) (p.trans ((la 9 1 (by omega)).trans_eq (monomial_inverse_map 9))) a
  have im := fun y => derivative_injectivity (y := y) c H.mul_e2_eq_self m.1 m.2.1 u.2
  have d1 := divisibility_implies_property m.2.1 u.2
  have t : ∀ f : vec_2 D.n ℝ → Fin r → ℂ, (∀ i, D.symplectic_change_of_basis (M * q₀) w (f · i)) → data_structure_height_bounds_and_theta_series_approximation D w f → (∀ y, main_structure_valuation_subgroup_factorization D (L 11) y → contraction_like_map (L 13) (f y)) →
      transcendence_period_bounds D (vanishing_ideal_cone_geometry (L 15)) 1 η' fun y i => f y i ^ a := fun f x y z => (approximation_extension_with_vanishing H.lv H.mul_e2_eq_self H.it H.ho (𝒞 := main_structure_valuation_subgroup_factorization D (L 11)) m1.1 (f_preserves_bound 14)
    ⟨(le_of_add_le_right l').trans (monomial_to_poly (by omega)), le_trans (by decide) (f_preserves_bound 14), (Fintype.card_fin r).trans_le (r1 14)⟩ u'.2
    (fun i => by rw [mul_one, mul_comm w]; exact power_of_bounded_function_q_submodule_and_formal_series (x i) a) (by rw [mul_one]; exact differentiability_of_power y a0)
    (fun k p => property_embedding_monotone_in_R k ((p.trans (by rw [mul_one]; exact Nat.le_add_left _ _)).trans
      (weight_function_sieve_bilinear_intersection_axioms (f_preserves_bound 9) (e1 9) (w_of_EE_identity 9) (r1 9) le_rfl (a7.trans (monomial_to_poly (by omega)))).2.2.2.2.2.1))
    fun x p => ⟨p.1.1, (v' _ (monomial_to_poly (by omega)) x p).mono ((monomial_inverse_map 11).ge.trans (monomial_to_poly (by omega))),
      (pointwise_power_preserves_bounded (f_preserves_bound 13) (a7.trans (monomial_to_poly (by omega))) (z x p)).mono (la 13 1 (by omega))⟩).mono fun _ p => elem_pred_monotone p (la 14 4 (by omega))
  obtain ⟨k, kappa_injective, cons_vector_def⟩ := joint_multiplicity (f_preserves_bound 15) a0 ⟨a7.trans (monomial_to_poly (by omega)), (le_of_add_le_right l').trans (monomial_to_poly (by omega))⟩
    (t η (fun i => bound_monotone_in_modulus (coordinate_projection_preserves_bound u.2 i) (dvd_mul_right _ _)) d1 fun y p => (v _ (lb 11) y p).mono ((monomial_inverse_map 11).ge.trans (monomial_to_poly (by omega))))
    (t (fun y i => δ y ^ w * η (integrality_conditions_main α y) i) (fun i => h.theta_specialization M w _ (coordinate_projection_preserves_bound u.2 i)) (growth_bound_with_multiplier c H.ja fiber_norm_scaling.1.1 h u.2.1 (fun i => (coordinate_projection_preserves_bound u.2 i).1.1) im
      fun M j f p a => (H.dg D w _ η d1).2 _ _ j f (compatible_structure_canonical_family H.lv p) (meet_infimum_predicate_transfer a)) fun y p => pair_matrix_linear_map_mul ((v _ (lb 12) _ ((scaled_w_pair_in_relation H.le_H_plus_one_times_pi H.action_preserves_subspace_and_rank H.field_special_element_in_closure (sd 11)
        fiber_norm_scaling.1.1 (degree_bound_structure_monotone_in_ring a1 (monomial_to_poly (by omega))) p).mono (la 11 1 (by omega)))).mono (monomial_inverse_map 12).ge) (pow_ne_zero w (h.ne.1 y p.1.1).1))
  obtain ⟨I₀, n₀⟩ := im y₀ c₀.1.1
  have iterated_growth_bound := galois_gl_finite_fiber_3.trans (monomial_to_poly (show 9 ≤ 16 by omega))
  refine (index_type_constructor (𝒞 := main_structure_valuation_subgroup_factorization D (L 11)) (Δ := L 8) c H.id H.pr (f_preserves_bound 16) m.1 m.2.1 u.2 h q0 kappa_injective (c₀.mono (monomial_to_poly (by omega))) fiber_norm_scaling.2.2.1
    (fun f a => H.li D α f a y₀ c₀.1.1 fiber_norm_scaling) I₀ n₀ rfl rfl ⟨s1.trans iterated_growth_bound, s2.trans iterated_growth_bound, w_of_EE_identity 16⟩ ⟨r1 16, cancellation_mod_three.trans iterated_growth_bound, existence_bound_nat_param.trans iterated_growth_bound⟩
    (fun k n f x y => monomial_inverse_map 7 ▸ q.dim _ (b.trans (lb 7)) _ k n f (subgroup_index_bound_monotone_in_ring (compatible_structure_canonical_family H.lv m1.1) ((fintype_index g (sd 6) m1).trans (monomial_inverse_map 6).ge)) (fun i => meet_infimum_predicate_transfer (x i)) y)
    (fun k p => property_embedding_monotone_in_R k (p.trans (weight_function_sieve_bilinear_intersection_axioms (f_preserves_bound 9) (e1 9) (w_of_EE_identity 9) (r1 9) (s2.trans galois_gl_finite_fiber_3) (cancellation_mod_three.trans galois_gl_finite_fiber_3)).2.2.2.2.2.1)) fun y p => ⟨p.1.1,
      (cons_vector_def y p.1.1 ((v' _ (monomial_to_poly (by omega)) y p).mono ((monomial_inverse_map 11).ge.trans (monomial_to_poly (by omega))))).imp fun _ x =>
        ⟨x.1, fun i => elem_pred_monotone (x.2.1 i) (la 15 3 (by omega)), fun i => elem_pred_monotone (x.2.2 i) (la 15 3 (by omega))⟩⟩).mono fun _ p => elem_pred_monotone p ?_
  exact ((tower_additivity 2 9 _).ge.trans ((ackermann_monotone_in_level 2 (la 16 9 le_rfl)).trans (la 17 2 (by omega)))).trans ((monomial_to_poly (show 18 ≤ 99 by omega)).trans_eq (li 99))
theorem final_growth_property (mul_e2_eq_self : divisibility_base_property) (commutator_x : smoothness_elimination_density.m_def_5) (pr : matrix_determinant_diophantine_approximation.compact_escape_bound) (bool_flag_fin4 : base_property_from_nonvanishing_cover_approximation_hypotheses_valuation_definitions) (g : fast_growing_structure F) (wr : jacobian_determinant_bound_group_action_analytic_solution F) : double_iteration_property F := fun D R q hs B b M m lv m0 power_bound_formula => by
  obtain ⟨w, r, η, complement_wrt_subalgebra_sup, l, u, v⟩ := hs B b M m lv m0 power_bound_formula
  obtain ⟨β, hβ⟩ := (commutator_x D).1
  obtain ⟨cd, c⟩ := ex commutator_x hβ
  have scaled_basis_function := eval_le_constant_bound g B
  obtain ⟨t, Q, t0, e⟩ := wr D R q hs _ (b.trans scaled_basis_function) M w r η β (good_parameters_monotone_in_ring lv scaled_basis_function) l u (v.mono le_rfl scaled_basis_function) hβ
  obtain ⟨n, n1, ι, s, θ, s0, bs, hθ⟩ := homogeneous_multivariate_bounded_representation bool_flag_fin4 lv.1 lv.2.1 u.2 (Nat.succ_pos _) (Q := Q) (fun I => ⟨(e I).1, fun s =>
    predicate_closed_under_pow (pr D M w r η β I lv.1 lv.2.1 (coordinate_projection_preserves_bound u.2) hβ).2.1 (s * t⁻¹) fun y p => by
      rw [show W.taylor_determinant D β _ y ^ w = _ from (e I).2.2 y p, mul_assoc, inv_mul_cancel_left₀ t0]⟩) fun y p =>
    (derivative_injectivity c mul_e2_eq_self lv.1 lv.2.1 u.2 p).imp fun I x => right_ne_zero_of_mul (((e I).2.2 y p).symm.trans_ne (pow_ne_zero w x))
  have z : growth_param_conditions (F B) := le_trans (le_trans q.sd.1 b) scaled_basis_function
  have e1 : derivation_as_end D ≤ F B := ((Nat.div_le_self _ _).trans (rank_le_width _)).trans (contracted_sum_monotone_in_ring q.sd (b.trans scaled_basis_function)).2.1.1
  obtain ⟨-, -, -, cancellation_mod_three, existence_bound_nat_param, -⟩ := weight_function_sieve_bilinear_intersection_axioms z e1 (le_of_add_le_left l) (le_of_add_le_right l) le_rfl le_rfl
  have a1 := irreducible_triple_structure.bound_A_monotone 1 (F B)
  have nn : ∀ x, F^[102] x ≤ iterate_99 (iterate_99 F) x := fun x => (iterate_monotone_in_steps g (by norm_num) x).trans_eq (congrFun (iterate_eq_power_99 F 2) x).symm
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at n1
  refine ⟨_, n, θ, complement_wrt_subalgebra_sup.mul_right _, ((Nat.add_le_add_left n1 _).trans (weight_function_sieve_bilinear_intersection_axioms (le_trans z a1) (e1.trans a1) ((le_of_add_le_left l).trans a1)
    ((le_of_add_le_right l).trans a1) existence_bound_nat_param cancellation_mod_three).2.2.2.2.2.2).trans (((tower_additivity 1 1 _).trans_le ((ackermann_level_ordering (by omega) _).trans (g.le _))).trans
      ((iterate_monotone_in_steps g (j := 2) (by omega) B).trans (nn B))), bs, fun B' b' y p => ⟨bs.1.1.elim fun _ x => x.1.model.ne y p.1.1, ?_⟩⟩
  obtain ⟨L, monomial_to_poly, -, monomial_inverse_map, f_preserves_bound, la, li⟩ := prod_pow_units g (le_trans (le_trans q.sd.1 b) b')
  obtain ⟨-, σ, h_prime_order, σ1⟩ := v B' b' y p
  have matrix_right_inverse : F B ≤ L 1 := (g.mono b').trans_eq (li 1).symm
  have delta_x_expansion_sum := (cancellation_mod_three.trans ((ackermann_monotone_in_level 1 matrix_right_inverse).trans (la 1 1 (by omega)))).trans (monomial_to_poly (show 2 ≤ 100 by omega))
  have r1 := fun i (x : 1 ≤ i) => (Fintype.card_fin r).trans_le (((le_of_add_le_right l).trans matrix_right_inverse).trans (monomial_to_poly x))
  have : ∀ a : _ ⊕ (Fin (w * (derivation_as_end D + 1) + 1) → Fin r), (a.elim Q fun I => ∏ l, X (I l)).IsHomogeneous (w * (derivation_as_end D + 1) + 1) ∧
      analytic_path_structure (L 101) (a.elim Q fun I => ∏ l, X (I l)) := Sum.rec (fun I => ⟨(e I).1, (e I).1.totalDegree_le.trans (delta_x_expansion_sum.trans (monomial_to_poly (by omega))),
    fun μ => elem_pred_monotone ((e I).2.1 μ) (((iterate_is_monotone g 100 b').trans_eq (li 100).symm).trans (monomial_to_poly (by omega)))⟩) fun I => ⟨product_of_variables_is_homogeneous_homogeneous_vanishing_approximation I, tower_exp_and_integral_bounds.mv_poly_height_bound_mono
        (tower_exp_and_integral_bounds.product_card_bound_analytic_combinatorics (r1 100 (by omega)) (by simpa using delta_x_expansion_sum) fun l _ => tower_exp_and_integral_bounds.variable_satisfies (le_trans (by decide) (f_preserves_bound 100)) _)
          ((((iterated_ack_right_bound (f_preserves_bound 100)).approx_star 0 8).trans (iterated_ack_right_bound_bounded_by_A1 _ 1)).trans (la 100 1 (by omega)))⟩
  refine ⟨σ ^ (w * (derivation_as_end D + 1) + 1) * s⁻¹, mul_ne_zero (pow_ne_zero _ h_prime_order) (inv_ne_zero s0), fun i => ?_⟩
  rw [hθ, mul_assoc, inv_mul_cancel_left₀ s0, ← hom (this _).1]
  exact elem_pred_monotone (eval_polynomial_algebraic (f_preserves_bound 101) (r1 101 (by omega)) (this _).2 fun i => elem_pred_monotone (σ1 i) ((li 1).ge.trans (monomial_to_poly (by omega))))
    (((la 101 1 (by omega)).trans_eq (li 102)).trans (nn B'))
end fast_growing_bounds_algebraic.irreducible_triple_structure.homogeneous_vanishing_approximation
