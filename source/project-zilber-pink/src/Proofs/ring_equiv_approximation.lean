import Proofs.integrality_symplectic_height
import Proofs.homogeneous_ideal_approximation
import Proofs.matrix_lattice_growth_bounds

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.irreducible_triple_structure.aux_construction
open almost_complex_lattice_automorphic fast_growing_bounds_algebraic.K Matrix MvPolynomial Filter Topology
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds)
open galois_descent_framework (compatible_data matrix_inverse_data cartan_matrix_condition rational_hat_eval)
open galois_descent_framework.galois_congruence_uniqueness (J_relation_respects_eq relation_scalar_compat_galois_congruence_uniqueness agrees_with_f_on_D_M)
open galois_descent_framework.K (coercion_commutes composition_law_group_action_invariance_and_polynomial_algebra identity_group_action_invariance_and_polynomial_algebra rational_matrix_to_real_group congruence_element_maps_to_group)
variable {D : data_bundle_almost_complex_lattice_automorphic} {K : matrix_inverse_data D} {c : compatible_data D} {F : ℕ → ℕ} {k a r s w d M R B Z : ℕ} {u u' θ : vec_2 D.n ℝ → Fin r → ℂ} {β β' : sq_matrix D.n ℚ}

theorem scaling_factor_existence (p : 0 < a) (t : ℂ) : ∀ᶠ z in 𝓝 t, z ^ a = t ^ a → z = t := by
  have f : ({z | z ^ a = t ^ a} \ {t}).Finite :=
    (Polynomial.nthRoots a (t ^ a)).finite_toSet.subset fun z h => (Polynomial.mem_nthRoots p).2 h.1
  filter_upwards [f.isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl] with z h e
  exact by_contra fun n => h ⟨e, n⟩
theorem approx_norm (p : 0 < a) (x : Fin r → ℂ) : ‖x‖ ^ a ≤ ‖fun I : Fin a → Fin r => ∏ l, x (I l)‖ := by
  cases isEmpty_or_nonempty (Fin r)
  · rw [Subsingleton.elim x 0, norm_zero, zero_pow p.ne']; exact norm_nonneg _
  obtain ⟨i, e⟩ := Finite.exists_max fun i => ‖x i‖
  refine (pow_le_pow_left₀ (norm_nonneg _) ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 e) a).trans
    (le_of_eq_of_le ?_ (norm_le_pi_norm _ fun _ => i))
  simp
theorem integral_i (z : 2 ≤ Z) : vanishing_ideal_cone_geometry Z Complex.I :=
  ⟨.X ^ 2 + .C 1, (Polynomial.monic_X_pow_add_C _ two_ne_zero).ne_zero, Polynomial.natDegree_X_pow_add_C.trans_le z, fun i => by
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C, abs_le]; split_ifs <;> omega, by simp⟩
theorem product_preserves_algebraic_independence (z : growth_param_conditions Z) (l : a ≤ Z) {x : Fin r → ℂ} (h : contraction_like_map Z x) : contraction_like_map (A 1 Z) fun I : Fin a → Fin r => ∏ l, x (I l) := by
  obtain ⟨n, t, t0, h⟩ := h
  obtain ⟨i, n⟩ := Function.ne_iff.1 n
  refine ⟨fun e => Finset.prod_ne_zero_iff.2 (fun _ _ => n) (congrFun e fun _ => i), t ^ a, pow_ne_zero _ t0, fun I => ?_⟩
  have := tower_exp_and_integral_bounds.bounded_finprod (s := Finset.univ) (f := fun l => t * x (I l)) (by simpa using l) fun l _ => h _
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
  exact elem_pred_monotone this (tower_exp_and_integral_bounds.iterated_map_bound_bounded_k z)
theorem subst_preserves_relation {x : Fin r → ℂ} {σ : ℂ ≃+* ℂ} (f : symplectic_structure Z σ) (h : contraction_like_map Z x) : valid_params_probabilistic_independence_bounds (σ ∘ x) x :=
  let ⟨t, t0, h⟩ := h.2
  ⟨σ t / t, div_ne_zero ((map_ne_zero σ).2 t0) t0, funext fun i => show x i = σ t / t * σ (x i) by
    rw [div_mul_eq_mul_div, ← map_mul, f _ (h i), mul_div_cancel_left₀ _ t0]⟩
theorem block_extract_lower_right {σ : ℂ ≃+* ℂ} (z : growth_param_conditions Z) (l : r ≤ Z) (f : symplectic_structure Z σ) (h : complex_invariance Z fun p => ∃ y ∈ D.X, valid_params_probabilistic_independence_bounds (u y) p) : sigma_conjugation_pairing σ u := fun y m =>
  have e := fun τ f => (holds_free_lattice_evaluation.complement_mul_mu _ Z _ z ((Fintype.card_fin r).trans_le l) h).2.2 τ f _ ⟨y, m, 1, one_ne_zero, (one_smul _ _).symm⟩
  ⟨(e σ f).imp fun x ⟨a, t, t0, b⟩ => ⟨a, t⁻¹, inv_ne_zero t0, by rw [b, inv_smul_smul₀ t0]⟩,
    (e σ.symm fun v a => σ.symm_apply_eq.2 (f v a).symm).imp fun x ⟨a, t, t0, b⟩ => ⟨a, σ t, (map_ne_zero σ).2 t0,
      funext fun i => (σ.symm_apply_eq.1 (congrFun b i)).trans (map_mul σ _ _)⟩⟩
theorem den (h : neighborhood_structure Z β) (i j) : (β i j).den ∣ Z.factorial :=
  Nat.dvd_factorial (β i j).den_pos ((holds_free_lattice_evaluation.bounded_complex_number_property_holds_root_norm_and_integrality Z _ (dependence_transfer.algebraic_element_preserved_forward (Rat.castHom ℂ) (h i j))).2.2.2.2.2.2 _ rfl).1
theorem matrix_vector_preserves_property (le_H_plus_one_times_pi : almost_complex_lattice_automorphic.F.gram_matrix_determinant) (action_preserves_subspace_and_rank : almost_complex_lattice_automorphic.F.axiom_equivariance) (field_special_element_in_closure : almost_complex_lattice_automorphic.F.special_element_in_closure) {y} (z : growth_param_conditions Z) (n : D.n ≤ Z) (h : D.matroid_isomorphism D β) (q : neighborhood_structure Z β) (c : main_structure_valuation_subgroup_factorization D Z y) :
    main_structure_valuation_subgroup_factorization D (A 1 Z) (map_to_real_x β *ᵥ y) := by
  obtain ⟨-, -, a, b, -⟩ := action_preserves_subspace_and_rank D D _ _ y h (L.strong_implies_weak_condition (le_H_plus_one_times_pi D ⊤ y ⟨c.1.1, fun _ _ _ _ => trivial, fun _ _ => L.mem_real_span_top⟩).2.2.2.2.1)
  exact ⟨((field_special_element_in_closure D).2.1 _ (h.2.2.2 y c.1.1)).2 ((congrArg (D.product_height · _) b).trans (a.trans (((field_special_element_in_closure D).2.1 y c.1.1).1 c.1))),
    trivial_iteration_bounds.map_submodule_by_linear z n (fun x => dependence_transfer.algebraic_element_preserved_forward (Rat.castHom ℝ) (q x.1 x.2.1)) c.2⟩
theorem divisibility_implies_approximation (m : 3 ∣ M) (b : cartan_matrix_condition M k θ) : data_structure_height_bounds_and_theta_series_approximation D k θ := ⟨b.2.1, fun j f h =>
  let ⟨_, p, e⟩ := b.2.2.2.2 j f (smoothness_elimination_density.K.bound_monotone_in_modulus h m)
  (trivial_iteration_bounds.hb p).imp fun _ h y hy => (congrArg _ (e y hy)).trans_le (h _)⟩
theorem scaling_preserves_approximation_approximation_scaling_transfer (p : 0 < a) (h : data_structure_height_bounds_and_theta_series_approximation D k u) : data_structure_height_bounds_and_theta_series_approximation D (k * a * 1) (deriv_coefficient_vanishing D a u) := ⟨mul_pos (mul_pos h.1 p) one_pos, fun j f m => by
  rw [mul_one, mul_assoc] at m
  obtain ⟨C, e⟩ := h.2 _ f m
  refine ⟨|C|, fun y hy => (e y hy).trans (mul_le_mul (le_abs_self C) ?_ (by positivity) (abs_nonneg C))⟩
  rw [pow_mul]
  exact pow_le_pow_left₀ (by positivity) (approx_norm p _) j⟩
theorem explicit_formula_for_transformed_function (y) : rational_hat_eval D β k θ y = fun i => (D.twisted_determinant ((map_to_real_x β).map Complex.ofReal) y ^ k)⁻¹ * θ (map_to_real_x β *ᵥ y) i :=
  funext fun _ => div_eq_inv_mul _ _
theorem trace_sequence (g : fast_growing_structure F) (t : iterated_f_nine_property F^[3]) (q : good_bound_structure_approximation_hypotheses_valuation_definitions F D R) (b : R ≤ B) (l : OpSubgroupStructure M B) {η : vec_2 D.n ℝ → Fin s → ℂ} (e : w = k * a)
    (z : w + s + 1 + r ^ a ≤ B) (bs : cartan_matrix_condition M w η) (v : Val F D B η) (theta_specialization : ∀ i, D.symplectic_change_of_basis M k (u · i)) (good_dim : data_structure_height_bounds_and_theta_series_approximation D k u) (v' : Val F^[2] D B u) :
    transcendence_period_bounds D (vanishing_ideal_cone_geometry (F^[27] B)) 1 η (deriv_coefficient_vanishing D a u) := by
  subst e
  have f : F ≤ F^[3] := iterate_monotone_in_steps g (j := 1) (by omega)
  refine (t D R (q.mono f le_rfl) B b M _ _ η 1 _ _ l (by simpa using z) (galois_descent_from_polynomial_parametrization bs) (v.mono f le_rfl) (fun I => ?_)
    (scaling_preserves_approximation_approximation_scaling_transfer (Nat.pos_of_mul_pos_left bs.2.1) good_dim) fun B' b' y c => ?_).mono fun x h =>
      elem_pred_monotone h (congrFun (Function.iterate_mul F 3 9) B).ge
  · have := smoothness_elimination_density.K.bounded_fn_prod Finset.univ (F := fun l y => u y (I l)) (a := fun _ => k) fun l _ => theta_specialization _
    rwa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm, ← mul_one (k * a)] at this
  have o : B ≤ F^[2] B' := le_trans b' (iterate_monotone_in_steps g (j := 0) (by omega) B')
  exact (product_preserves_algebraic_independence (le_trans q.sd.1 (b.trans o)) (le_trans ((Nat.le_mul_of_pos_left a good_dim.1).trans (by omega)) o) (v' B' b' y c)).mono
    ((trivial_iteration_bounds.tree_edge g le_rfl).trans_eq (Function.iterate_succ_apply' F 2 B').symm)

section
variable (cn : matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property) (hc : Lie.main_structural_properties) (ce : Lie.coefficient_integral_formula) (K) (h : D.matroid_isomorphism D β) (h' : D.matroid_isomorphism D β') (i : β * β' = 1) (a₁ : ∀ i j, (β i j).den ∣ d)
  (a₂ : ∀ i j, (β' i j).den ∣ d)
include cn hc ce K h h' i a₁ a₂
open almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.transfer_structure_congruence.matroid_structure_entropy_decomposition_determinant_4 in
theorem scaled_function_preserves_property {f} (m : D.symplectic_change_of_basis M k f) : D.symplectic_change_of_basis (M * (d * d)) k (galois_descent_framework.fiber_set_bounded_dependence_structure D (map_to_real_x β) k f) := by
  refine ⟨galois_descent_framework.K.preserves_function_space cn hc ce K.tochart_data_structure (rational_matrix_to_real_group h) m.1, fun γ g y hy => ?_⟩
  obtain ⟨δ, g', e⟩ := analytic_root_selection.matrix_conjugate h.2.2.1 ((Set.image_subset_iff.2 h.2.2.2).antisymm fun y m => ⟨_, h'.2.2.2 y m,
    show map_to_real_x β *ᵥ map_to_real_x β' *ᵥ y = y by rw [mulVec_mulVec, ← rat_det_mul, i, coe_matrix_one, one_mulVec]⟩) i (mul_eq_one_comm.1 i) a₁ a₂ g
  have : matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D γ k (galois_descent_framework.fiber_set_bounded_dependence_structure D (map_to_real_x β) k f) y = galois_descent_framework.fiber_set_bounded_dependence_structure D (map_to_real_x β) k f y := by
    rw [coercion_commutes, composition_law_group_action_invariance_and_polynomial_algebra cn _ (congruence_element_maps_to_group cn g) hy, ← e, ← composition_law_group_action_invariance_and_polynomial_algebra cn _ (rational_matrix_to_real_group h) hy, ← coercion_commutes]
    exact congrArg (· / _) (agrees_with_f_on_D_M cn m g' (h.2.2.2 y hy))
  exact ((div_eq_iff (pow_ne_zero k (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.vector_x cn (group_action_analytic_solution.polynomial_data_structure.membership_implies_condition g) hy).1)).1 this).trans (mul_comm _ _)
open almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.transfer_structure_congruence.matroid_structure_entropy_decomposition_determinant_4 in
theorem transformed_function_approximation (lv : almost_complex_lattice_automorphic.F.theta_abelian_variety_heights) (dg : bounded_ratio_property) (p : 0 < d) (m : data_structure_height_bounds_and_theta_series_approximation D k θ) : data_structure_height_bounds_and_theta_series_approximation D k (rational_hat_eval D β k θ) := ⟨m.1, fun j f theta_specialization => by
  have i' := mul_eq_one_comm.1 i
  refine ((dg D k _ θ m).2 _ _ j _ (matrix_determinant_diophantine_approximation.J.compatible_structure_canonical_family lv (by positivity)) (matrix_determinant_diophantine_approximation.J.meet_infimum_predicate_transfer (scaled_function_preserves_property K cn hc ce h' h i' a₂ a₁ theta_specialization))).imp fun C e y hy => ?_
  have e₁ : f y = galois_descent_framework.fiber_set_bounded_dependence_structure D (map_to_real_x β) (k * j) (galois_descent_framework.fiber_set_bounded_dependence_structure D (map_to_real_x β') (k * j) f) y := by
    rw [composition_law_group_action_invariance_and_polynomial_algebra cn _ (rational_matrix_to_real_group h) hy, ← rat_det_mul, i', coe_matrix_one, identity_group_action_invariance_and_polynomial_algebra cn hy]
  refine le_of_eq_of_le (congrArg _ (e₁.trans (div_eq_inv_mul _ _))) ?_
  rw [show rational_hat_eval D β k θ y = (D.twisted_determinant ((map_to_real_x β).map Complex.ofReal) y ^ k)⁻¹ • θ (map_to_real_x β *ᵥ y) from explicit_formula_for_transformed_function y, norm_smul, mul_pow, norm_mul, pow_mul, ← inv_pow, norm_pow, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (e _ (h.2.2.2 y hy)) (by positivity)⟩
end

variable (over_matrix_identity : galois_descent_framework.jet_bundle_axioms)
include over_matrix_identity
theorem homogeneous_polynomial_scaling_approximation_scaling_transfer {t : ℂ} (h : K.flat_up_to_order c k u (t • u)) {P : MvPolynomial (Fin r) ℂ} (p : P.IsHomogeneous 1) (f : P.map (c.σ : ℂ →+* ℂ) = P) :
    K.J c k (fun y => eval (u y) P) (t • fun y => eval (u y) P) := by
  have := (over_matrix_identity D K c).2.2.2.2.1 _ _ _ _ _ P h p
  rw [mul_one, f] at this
  exact J_relation_respects_eq over_matrix_identity this (fun _ _ => rfl) fun x _ => (trivial_iteration_bounds.hom p t (u x)).trans (by rw [pow_one]; rfl)
theorem factorization_exponent_stability_result (it : galois_descent_framework.analytic_function_axioms) {τ : ℂ} (p : 0 < a) (t0 : τ ≠ 0) (h : K.flat_up_to_order c k u u') (n : u c.y' ≠ 0) (ho : ∀ i, D.smooth_decay_condition (u · i))
    (v : K.flat_up_to_order c (k * a) (deriv_coefficient_vanishing D a u) (τ • deriv_coefficient_vanishing D a u)) : ∃ t : ℂ, t ≠ 0 ∧ K.flat_up_to_order c k u (t • u) := by
  obtain ⟨o, n⟩ := Function.ne_iff.1 n
  have m := c.ok.2.1
  have J := (over_matrix_identity D K c).2.2.2.1
  have e : ∀ I, ∀ᶠ x in 𝓝[D.X] c.y', deriv_coefficient_vanishing D a u' x I = τ * deriv_coefficient_vanishing D a u x I := fun I => by
    have := (over_matrix_identity D K c).2.2.2.2.1 _ k a u u' (∏ l, X (I l)) h (by
      simpa using IsHomogeneous.prod Finset.univ (fun l => X (I l)) (fun _ => 1) fun l _ => isHomogeneous_X ℂ _)
    simp only [map_prod, map_X, eval_X] at this
    exact ((J _ _ _ this).2.2.2.1 _).1 (v I)
  have wronskian_growth_bound := ((it D _).2.1 _ m ((it D _).1.1 (ho o) _ m)).1
  have nz := Tendsto.eventually_ne wronskian_growth_bound n
  have e0 : ∀ᶠ x in 𝓝[D.X] c.y', (u' x o / u x o) ^ a = τ := (e fun _ => o).mp (nz.mono fun x z w => by
    simp only [deriv_coefficient_vanishing, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at w
    rw [div_pow, w, mul_div_cancel_right₀ _ (pow_ne_zero _ z)])
  have e1 := e0.self_of_nhdsWithin m
  have q : ∀ᶠ x in 𝓝[D.X] c.y', (u' x o / u x o) ^ a = (u' c.y' o / u c.y' o) ^ a → u' x o / u x o = u' c.y' o / u c.y' o :=
    Tendsto.eventually (((it D _).2.1 _ m (J _ _ _ (h o)).2.1).1.div wronskian_growth_bound n) (scaling_factor_existence p _)
  generalize u' c.y' o / u c.y' o = t at e1 q
  have t1 : t ≠ 0 := fun z => t0 (by rw [← e1, z, zero_pow p.ne'])
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_one.2 p
  refine ⟨t, t1, fun i => ((J _ _ _ (h i)).2.2.2.1 _).2 ?_⟩
  filter_upwards [e (Fin.cons i fun _ => o), e0, nz, q] with x w w_is_grade_zero z q
  simp only [deriv_coefficient_vanishing, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    (div_eq_iff z).1 (q (w_is_grade_zero.trans e1.symm))] at w
  exact mul_right_cancel₀ (pow_ne_zero b (mul_ne_zero t1 z)) (w.trans (by rw [← e1]; show _ = t * u x i * _; ring))

theorem lie_structure_transfer_property (lv : almost_complex_lattice_automorphic.F.theta_abelian_variety_heights) (le_H_plus_one_times_pi : almost_complex_lattice_automorphic.F.gram_matrix_determinant) (action_preserves_subspace_and_rank : almost_complex_lattice_automorphic.F.axiom_equivariance) (field_special_element_in_closure : almost_complex_lattice_automorphic.F.special_element_in_closure) (cn : matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property) (property_B_monotone_in_R : matrix_entrywise_analytic_complex_structure_analytic_matrices.algebra_closure_property) (hc : Lie.main_structural_properties) (ce : Lie.coefficient_integral_formula)
    (fintype_index : good_tuple_structure_polynomial_representation_and_determinant_solvers.refined_iterate_covering) (term_soudpy : galois_descent_framework.schwarz_vanishing_approximation) (el : galois_descent_framework.group_action_closure_axioms) (it : galois_descent_framework.analytic_function_axioms) (relation_monotone_zero_level : galois_descent_framework.uniform_property) (pf : galois_descent_framework.is_bounded_degree_poly_eval) (one : unipotent_element_case) (dg : bounded_ratio_property) (result_at_20 : invertible_scaling_element_exists_approximation_hypotheses_valuation_definitions (A 20))
    (g : fast_growing_structure F) (sc_inv_lam_pow_c : iterated_f_nine_property F^[3]) (ac : galois_height_theory F) (co : image_density_property F) : auxiliary_bound_property_approximation_hypotheses_valuation_definitions F := fun D R Q H K Y submatrix_2 B hB N L σ f => by
  obtain ⟨s, e, trace_zero_sl2_subalgebra⟩ : ∃ s : Sc, (∀ j, s.tower_10_pow_100 j = F^[j] B) ∧ ∀ i j, F^[i] (s.tower_10_pow_100 j) = s.tower_10_pow_100 (i + j) :=
    ⟨sc_from_growth g (le_trans Q.sd.1 hB), fun _ => rfl, fun i j => (Function.iterate_add_apply F i j B).symm⟩
  replace f : ∀ j ≤ 99 * 99, symplectic_structure (s.tower_10_pow_100 j) σ := fun j l z h =>
    f z (elem_pred_monotone h ((s.up l).trans_eq ((e _).trans (congrFun (Function.iterate_mul F 99 99) B))))
  have b : ∀ j, B ≤ s.tower_10_pow_100 j := fun j => (e 0).ge.trans s.up
  have b' : ∀ j, R ≤ s.tower_10_pow_100 j := fun j => le_trans hB (b j)
  have f2 : F ≤ F^[2] := iterate_monotone_in_steps g (j := 1) (by omega)
  obtain ⟨c, cm⟩ : ∃ c, main_structure_valuation_subgroup_factorization D (s.tower_10_pow_100 1) c := by_contra fun n => one_ne_zero (Q.bounded_vanishing_extends B hB (D.tag_of 3) 0 (Nat.zero_le _) (fun _ => 1)
    ⟨le_rfl, by simp, (Subgroup.relIndex_self _).trans_le (L.1.trans_le L.2.2)⟩ (matrix_determinant_diophantine_approximation.J.equivariant_function_characterization_filtered_ring_approximation.2 ⟨(matrix_entrywise_analytic_complex_structure_analytic_matrices.P.symplectic_family_condition D).one_mem, fun _ _ _ _ =>
      ((mul_one _).trans (pow_zero _)).symm⟩) (fun y h => (n ⟨y, h.mono (e 1).ge⟩).elim) _ matrix_entrywise_analytic_complex_structure_analytic_matrices.P.zero_mem_V)
  obtain ⟨α, a1, a2, fiber_norm_scaling⟩ := result_at_20 D _ c (contracted_sum_monotone_in_ring Q.sd (b' 1)) cm
  replace a1 := degree_bound_structure_monotone_in_ring a1 ((infl_bound_via_A g (n := 3) (by omega) _).trans_eq (trace_zero_sl2_subalgebra 3 1))
  replace a2 := degree_bound_structure_monotone_in_ring a2 ((infl_bound_via_A g (n := 3) (by omega) _).trans_eq (trace_zero_sl2_subalgebra 3 1))
  have h := fiber_norm_scaling.1.1
  have h' := ((el D).2.1 α fiber_norm_scaling.1).1.1
  have i : α * α⁻¹ = 1 := mul_nonsing_inv α (Ne.isUnit fun z => (rational_matrix_to_real_group h).1.1.ne_zero
    (((Rat.castHom ℝ).map_det α).symm.trans ((congrArg _ z).trans (map_zero _))))
  have : sc_reaches_class s N 0 := ⟨L.2.2.trans (b 0)⟩
  have L' : OpSubgroupStructure (N * ((s.tower_10_pow_100 (3 + 1)).factorial * (s.tower_10_pow_100 (3 + 1)).factorial)) (s.tower_10_pow_100 7) :=
    ⟨mul_pos L.1 (by positivity), L.2.1.mul_right _, count_in_set s _ _⟩
  obtain ⟨w, r, η, wd, sz, ⟨bs, -⟩, v⟩ := H _ (b' 7) _ _ L' (s.tower_10_pow_100 1).factorial_pos (count_in_set s _ _)
  replace sz := sz.trans_eq (trace_zero_sl2_subalgebra 1 7)
  have one_point_to_pair_snd : ∀ {k a t} {u : _ → Fin t → ℂ}, w = k * a → t ≤ F B → (∀ i, D.symplectic_change_of_basis _ k (u · i)) → data_structure_height_bounds_and_theta_series_approximation D k u → Val F^[2] D (s.tower_10_pow_100 11) u →
      transcendence_period_bounds D (fun z => σ z = z) 1 η (deriv_coefficient_vanishing D a u) := fun {k a t u} idempotent_commutes_with_a l theta_specialization good_dim v' =>
    have : sc_reaches_class s (w + r) 8 := ⟨sz⟩
    have : sc_reaches_class s t 1 := ⟨l.trans (e 1).ge⟩
    have : sc_reaches_class s a 8 := ⟨((Nat.le_mul_of_pos_left a good_dim.1).trans idempotent_commutes_with_a.ge).trans (le_of_add_le_left sz)⟩
    (trace_sequence g sc_inv_lam_pow_c Q (b' 11) (good_parameters_monotone_in_ring L' s.up) idempotent_commutes_with_a (count_in_set s _ _) bs (v.mono le_rfl s.up) theta_specialization good_dim v').mono fun z h =>
      f _ (by omega) z (elem_pred_monotone h (trace_zero_sl2_subalgebra 27 11).le)
  have lm : ∀ M, 3 ∣ M → M ∣ N → OpSubgroupStructure M B := fun M m n => ⟨Nat.pos_of_dvd_of_pos n L.1, m, (Nat.le_of_dvd L.1 n).trans L.2.2⟩
  have pm : ∀ M, 3 ∣ M → M ∣ N → ∃ a, w = Y.w M * a ∧ transcendence_period_bounds D (fun z => σ z = z) 1 η (deriv_coefficient_vanishing D a (Y.η M)) := fun M m n =>
    have y := submatrix_2 B hB M (lm M m n)
    have z := (Y.bs M (lm M m n).1 m).2
    ((Nat.dvd_factorial z.2.1 ((le_of_add_le_left y.1).trans (e 1).ge)).trans wd).imp fun a idempotent_commutes_with_a => ⟨idempotent_commutes_with_a, one_point_to_pair_snd idempotent_commutes_with_a (le_of_add_le_right y.1)
      (fun i => smoothness_elimination_density.K.bound_monotone_in_modulus (z.2.2.1 i) (n.mul_right _)) (divisibility_implies_approximation m z) (y.2.mono f2 (b 11))⟩
  have card_le_two_pow_T := (Y.bs 3 three_pos dvd_rfl).2
  have h_zero_set_cover := submatrix_2 B hB 3 (lm 3 dvd_rfl L.2.1)
  obtain ⟨ε, i_e_anticommutation, -⟩ := term_soudpy D
  obtain ⟨a, rfl, two_pow_le_ack_three⟩ := pm 3 dvd_rfl L.2.1
  have T := one D K _ _ _ card_le_two_pow_T σ ε α _ a r η c cm.1.1 fiber_norm_scaling i_e_anticommutation L'.1 L'.2.1 bs (f 0 (by omega) _ (integral_i (le_trans (by decide) (s.f_preserves_bound 0))))
    (fun i => f 1 (by omega) _ (dependence_transfer.algebraic_element_preserved_forward Complex.ofRealHom (cm.2 (i, ()))))
    (subst_preserves_relation (f _ (by omega)) ((v _ le_rfl c (cm.mono s.up)).mono (trace_zero_sl2_subalgebra 1 7).le))
    (block_extract_lower_right (s.f_preserves_bound _) ((le_of_add_le_right sz).trans s.up) (f _ (by omega))
      (rho_fixes_matrix_kappa (co D R Q _ (b' _) _ _ _ η (good_parameters_monotone_in_ring L' s.up) sz bs (v.mono le_rfl s.up)) (trace_zero_sl2_subalgebra 9 _).le)) two_pow_le_ack_three
    (one_point_to_pair_snd rfl (le_of_add_le_right h_zero_set_cover.1) (fun j => scaled_function_preserves_property K cn hc ce h h' i (den a1) (den a2) (smoothness_elimination_density.K.bound_monotone_in_modulus (card_le_two_pow_T.2.2.1 j) L.2.1))
      (transformed_function_approximation K cn hc ce h h' i (den a1) (den a2) lv dg (Nat.factorial_pos _) (divisibility_implies_approximation dvd_rfl card_le_two_pow_T)) fun B' o y c => by
        rw [explicit_formula_for_transformed_function]
        exact trivial_iteration_bounds.pair_matrix_linear_map_mul (h_zero_set_cover.2 _ (((b 11).trans o).trans (eval_le_constant_bound g _)) _ ((matrix_vector_preserves_property le_H_plus_one_times_pi action_preserves_subspace_and_rank field_special_element_in_closure (le_trans (s.f_preserves_bound 11) o)
          (Q.sd.2.1.1.trans ((b' 11).trans o)) h (degree_bound_structure_monotone_in_ring a1 (le_trans s.up o)) c).mono (trivial_iteration_bounds.tree_edge g le_rfl)))
          (inv_ne_zero (pow_ne_zero _ (galois_descent_framework.K.cocycle_property cn (rational_matrix_to_real_group h) c.1.1).1)))
  suffices h_mu_property : ∀ d : compatible_data D, d.σ = σ → _ → hypothesis_structure_nonzero_weights K Y N d from fun y m => (T y m).imp (.imp fun d u => ⟨u.1, u.2.1, h_mu_property d u.1 u.2.2⟩)
    (.imp fun d u => ⟨u.1, u.2.1, h_mu_property d u.1 u.2.2⟩)
  rintro d rfl ⟨h_main_implication, t, t0, j⟩
  refine ⟨h_main_implication, fun M m n => ?_⟩
  obtain ⟨a', idempotent_commutes_with_a, t₀, P, n0, hP⟩ := pm M m n
  obtain ⟨⟨j', successor_index_selector⟩, z⟩ := Y.bs M (lm M m n).1 m
  have y := submatrix_2 B hB M (lm M m n)
  have rk : ∀ i, galois_descent_framework.finite_generation_bound D (Y.w 3 * j') (Y.η M · i) := fun i => successor_index_selector ▸ (galois_descent_framework.galois_congruence_uniqueness.rank_in_subset cn property_B_monotone_in_R fintype_index (lm M m n).1 (z.2.2.1 i) (one_mem _)).2
  choose u' hu using fun i => (relation_monotone_zero_level D K _ _ _ d.ok.1 ((pf D K _ _ _ card_le_two_pow_T _ d.ok.1 j').1 _ (rk i))).1 d rfl
  rw [← successor_index_selector] at hu
  rw [idempotent_commutes_with_a] at j
  refine (factorization_exponent_stability_result over_matrix_identity it (a := a') (τ := d.σ t₀ * t / t₀) (u' := fun y i => u' i y) (Nat.pos_of_mul_pos_left (bs.2.1.trans_eq idempotent_commutes_with_a))
    (div_ne_zero (mul_ne_zero ((map_ne_zero _).2 n0) t0) n0) hu ((dg D _ _ _ (divisibility_implies_approximation m z)).1 _ d.ok.2.1) (fun i => (z.2.2.1 i).1.1)
    fun I => J_relation_respects_eq over_matrix_identity (relation_scalar_compat_galois_congruence_uniqueness over_matrix_identity (homogeneous_polynomial_scaling_approximation_scaling_transfer over_matrix_identity j (hP I).1 (MvPolynomial.ext _ _ fun μ => (coeff_map _ _ _).trans ((hP I).2.1 μ))) t₀)
      (fun x m => ((hP I).2.2 x m).symm) fun x m => ?_).imp fun t' delta_x_expansion_sum => ⟨delta_x_expansion_sum.1, fun γ hγ i => ?_⟩
  · show d.σ t₀ * (t * eval (η x) (P I)) = d.σ t₀ * t / t₀ * deriv_coefficient_vanishing D a' (Y.η M) x I
    rw [(hP I).2.2 x m]; field_simp
  obtain ⟨G, g1, g2⟩ := ac D R Q _ (b' 1) M _ _ _ (good_parameters_monotone_in_ring (lm M m n) (b 1)) (y.1.trans (e 1).ge) (galois_descent_from_polynomial_parametrization z) (y.2.mono le_rfl (b 1)) γ hγ
  have ev : ∀ x ∈ D.X, eval (Y.η M x) (∑ l, C (G i l) * X l) = matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D γ (Y.w M) (Y.η M · i) x := fun x m => by
    rw [g2 x m]; simp [mulVec, dotProduct]
  refine J_relation_respects_eq over_matrix_identity (homogeneous_polynomial_scaling_approximation_scaling_transfer over_matrix_identity delta_x_expansion_sum.2 (IsHomogeneous.sum _ _ _ fun l _ => (isHomogeneous_X ℂ l).C_mul _) ?_) ev fun x m => congrArg (t' * ·) (ev x m)
  simp only [map_sum, map_mul, map_C, map_X]
  exact Finset.sum_congr rfl fun l _ => congrArg (C · * _) (f _ (by omega) _ (elem_pred_monotone (g1 i l) (trace_zero_sl2_subalgebra 9 1).le))

end fast_growing_bounds_algebraic.irreducible_triple_structure.aux_construction
