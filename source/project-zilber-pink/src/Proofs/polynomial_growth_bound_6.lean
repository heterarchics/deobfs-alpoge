import Proofs.nonvanishing_growth_bounds
import Proofs.ackermann_function_growth
import Proofs.ackermann_valuation_transfer

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
namespace fast_growing_bounds_algebraic.irreducible_triple_structure.trivial_iteration_bounds
open almost_complex_lattice_automorphic fast_growing_bounds_algebraic.K Matrix MvPolynomial
open matrix_determinant_diophantine_approximation.J (meet_infimum_predicate_transfer compatible_structure_canonical_family)
variable {D : data_bundle_almost_complex_lattice_automorphic} {κ : Type} [Fintype κ] {F : ℕ → ℕ} {M w r j k R B Z : ℕ} (lv : almost_complex_lattice_automorphic.F.theta_abelian_variety_heights) (mul_e2_eq_self : divisibility_base_property) (it : good_tuple_structure_polynomial_representation_and_determinant_solvers.zilber_pink_proof) (ho : good_tuple_structure_polynomial_representation_and_determinant_solvers.automorphic_function_algebra)

theorem tree_edge (g : fast_growing_structure F) (h : k ≤ A 1 B) : k ≤ F B := h.trans ((ackermann_level_ordering (by omega) B).trans (g.le B))
theorem fintype_index (g : fast_growing_structure F) (s : bounded_integral_element_bounded_integrality D B) (m : OpSubgroupStructure M B) : M ^ D.n ^ 2 ≤ F B :=
  have : sc_reaches_class (iterated_ack_right_bound s.1) M 0 := ⟨m.2.2⟩
  have : sc_reaches_class (iterated_ack_right_bound s.1) D.n 0 := ⟨s.2.1.1⟩
  tree_edge g (ackermann_bound_index_leq_A1 s.1 _)
include lv
theorem bounded_vanishing_extends (g : fast_growing_structure F) (q : good_bound_structure_approximation_hypotheses_valuation_definitions F D R) (b : R ≤ B) (m : OpSubgroupStructure M B) (l : k ≤ F B) {u} (h : D.symplectic_change_of_basis M k u) :
    (∀ y, main_structure_valuation_subgroup_factorization D (F (F B)) y → u y = 0) → ∀ y ∈ D.X, u y = 0 :=
  q.bounded_vanishing_extends (F B) (b.trans (eval_le_constant_bound g B)) _ k l u (subgroup_index_bound_monotone_in_ring (compatible_structure_canonical_family lv m.1) (fintype_index g (contracted_sum_monotone_in_ring q.sd b) m)) (meet_infimum_predicate_transfer h)
include mul_e2_eq_self it ho
theorem approximation_extension_with_vanishing {η : vec_2 D.n ℝ → Fin r → ℂ} {f : vec_2 D.n ℝ → κ → ℂ} {𝒞 : vec_2 D.n ℝ → Prop} (p : 0 < M) (z : growth_param_conditions Z)
    (l : r ≤ Z ∧ j ≤ Z ∧ Fintype.card κ ≤ Z) (W : good_tuple_structure_polynomial_representation_and_determinant_solvers.p_adic_condition D M η w) (m : ∀ i, D.symplectic_change_of_basis M (w * j) (f · i)) (d : data_structure_height_bounds_and_theta_series_approximation D (w * j) f)
    (s : ∀ k ≤ w * j + w * j, ∀ u, D.symplectic_change_of_basis M k u → (∀ y, 𝒞 y → u y = 0) → ∀ y ∈ D.X, u y = 0)
    (v : ∀ y, 𝒞 y → y ∈ D.X ∧ contraction_like_map Z (η y) ∧ contraction_like_map Z (f y)) : transcendence_period_bounds D (vanishing_ideal_cone_geometry (A 4 Z)) j η f := by
  classical
  obtain ⟨y₀, c₀⟩ : ∃ y, 𝒞 y := by_contra fun n => one_ne_zero (s 0 (Nat.zero_le _) (fun _ => 1) ⟨good_tuple_structure_polynomial_representation_and_determinant_solvers.const_mem_bounded_diff_on 1, fun _ _ _ _ => by simp⟩
    (fun y c => absurd ⟨y, c⟩ n) _ (mem_connectedComponentIn D.mem))
  obtain ⟨i₀, n₀⟩ := Function.ne_iff.1 (v y₀ c₀).2.2.1
  choose σ h_prime_order σ1 using fun y : {y // 𝒞 y} => (v y y.2).2.1.2
  choose τ h_intro_56 sc_inv_lam_pow_le_one using fun y : {y // 𝒞 y} => (v y y.2).2.2.2
  choose P poly_q lie_adjoint_and_bilinear_forms using fun i => (W.2 j _).1 (m i)
  obtain ⟨x, hx⟩ : ∃ x : {y // 𝒞 y} → Fin r → ℂ, ∀ y, x y = fun i => σ y * η y i := ⟨_, fun _ => rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : {y // 𝒞 y} → κ → ℂ, ∀ y i, u y i = τ y * f y i := ⟨_, fun _ _ => rfl⟩
  have : sc_reaches_class (iterated_ack_right_bound z) r 0 := ⟨l.1⟩
  have : sc_reaches_class (iterated_ack_right_bound z) j 0 := ⟨l.2.1⟩
  have : sc_reaches_class (iterated_ack_right_bound z) (Fintype.card κ) 0 := ⟨l.2.2⟩
  have : ∀ y, algebraic_element ℂ (iterated_ack_right_bound z) (x y) 0 := fun y => ⟨fun i => by rw [hx]; exact σ1 y i.1⟩
  have : ∀ y i, algebraic_element ℂ (iterated_ack_right_bound z) (u y i) 0 := fun y i => ⟨fun _ => by rw [hu]; exact sc_inv_lam_pow_le_one y i⟩
  have col_dot_symm : complex_invariance (A 1 Z) fun c : Unit × (κ → monic_weighted_homogeneous_structure (Fin r) j → ℂ) =>
      (∀ i (μ : {μ : monic_weighted_homogeneous_structure (Fin r) j // Finsupp.weight 1 (monomial_to_poly μ) ≠ j}), c.2 i μ.1 = 0) ∧
      (∀ y i i', eval (x y) (perm_cond_apply (c.2 i)) * u y i' = eval (x y) (perm_cond_apply (c.2 i')) * u y i) ∧ eval (x ⟨y₀, c₀⟩) (perm_cond_apply (c.2 i₀)) ≠ 0 := valuation_bound_implies_coverage z
  have cc : to_lex_ordering ℂ (κ → monic_weighted_homogeneous_structure (Fin r) j → ℂ) ≤ A 1 Z := ackermann_bound_index_leq_A1 z _
  have e0 : ∀ y i, eval (x y) (perm_cond_apply fun μ : monic_weighted_homogeneous_structure (Fin r) j => (P i).coeff (monomial_to_poly μ)) = σ y ^ j * f y i := fun y i => by
    rw [truncation_inverse_of_bounded_degree (poly_q i).totalDegree_le, hx, hom (poly_q i), ← lie_adjoint_and_bilinear_forms i y (v y y.2).1]
  obtain ⟨c, ⟨c1, c2, abs_le_one_cases⟩, main_result_step_three⟩ := (holds_free_lattice_evaluation.main_K_tensor_ranking_instance Unit _ (A 1 Z) ((sc_from_ack_two z).f_preserves_bound 1) (Nat.zero_le _) cc _ col_dot_symm () () (fun i μ => (P i).coeff (monomial_to_poly μ))
    ⟨fun i μ => by_contra fun n => μ.2 (poly_q i n), fun y i i' => by simp only [e0, hu]; ring,
      (e0 _ _).trans_ne (mul_ne_zero (pow_ne_zero _ (h_prime_order _)) n₀)⟩).1
  rw [tower_additivity] at main_result_step_three
  have al : coordinate_integrality ℂ (A 1 (A 3 Z)) c := holds_free_lattice_evaluation.bounded_field_operations_property_holds.1 Unit _ _ ((sc_from_ack_two z).f_preserves_bound 3) (Nat.zero_le _) (cc.trans (ackermann_level_ordering (by omega) Z)) _ _ (·.elim) main_result_step_three
  rw [tower_additivity] at al
  have hm : ∀ i, (perm_cond_apply (c i)).IsHomogeneous j := fun i μ n => by
    obtain ⟨μ, rfl⟩ : μ ∈ Set.range monomial_to_poly := by_contra fun q => n (coeff_of_truncation_vanishes _ q)
    exact by_contra fun q => n ((mv_polynomial_coeff_extraction_bounded_complex_field_properties _ _).trans (c1 i ⟨μ, q⟩))
  have fa := fun i => (W.2 j fun y => eval (η y) (perm_cond_apply (c i))).2 ⟨_, hm i, fun _ _ => rfl⟩
  obtain ⟨t, ht⟩ := proportional_vectors_growth_bound_nonvanishing lv mul_e2_eq_self it ho (a := fun y i => eval (η y) (perm_cond_apply (c i))) (compatible_structure_canonical_family lv p) (fun i => ⟨meet_infimum_predicate_transfer (fa i), meet_infimum_predicate_transfer (m i)⟩) d
    fun y q i i' => sub_eq_zero.1 (s _ le_rfl (fun y => eval (η y) (perm_cond_apply (c i)) * f y i' - eval (η y) (perm_cond_apply (c i')) * f y i)
      ⟨(good_tuple_structure_polynomial_representation_and_determinant_solvers.product_height D).sub_mem ((good_tuple_structure_polynomial_representation_and_determinant_solvers.product_height D).mul_mem (fa i).1 (m i').1) ((good_tuple_structure_polynomial_representation_and_determinant_solvers.product_height D).mul_mem (fa i').1 (m i).1), fun γ g y q =>
        (congrArg₂ (· - ·) (congrArg₂ (· * ·) ((fa i).2 γ g y q) ((m i').2 γ g y q))
          (congrArg₂ (· * ·) ((fa i').2 γ g y q) ((m i).2 γ g y q))).trans (by ring)⟩ (fun y e => by
        have := c2 ⟨y, e⟩ i i'
        simp only [hx, hom (hm _), hu] at this
        exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero j (h_prime_order ⟨y, e⟩)) (h_intro_56 ⟨y, e⟩)) (by linear_combination this)) y q)
  have t0 : t ≠ 0 := fun e => abs_le_one_cases (by
    simp only [hx, hom (hm _)]
    exact mul_eq_zero_of_right _ ((congrFun (ht y₀ (v y₀ c₀).1) i₀).trans (mul_eq_zero_of_left e _)))
  exact ⟨t⁻¹, fun i => perm_cond_apply (c i), inv_ne_zero t0, fun i => ⟨hm i, (coefficients_bounded_implies_height_bound (fun μ => al (i, μ, ())) ((ackermann_bound_index_leq_A1 z _).trans (ackermann_level_ordering (by omega) Z))).2,
    fun y q => (eq_inv_mul_iff_mul_eq₀ t0).2 (congrFun (ht y q) i).symm⟩⟩
theorem g_implies_property (g : fast_growing_structure F) : iterated_f_nine_property F := fun D R q B b M w r η j κ _ f m l u v theta_specialization d v' => by
  have z : growth_param_conditions B := le_trans q.sd.1 b
  have a : B ≤ F (F B) := (eval_le_constant_bound g _).trans (eval_le_constant_bound g _)
  have a' := a.trans (eval_le_constant_bound g _)
  have : sc_reaches_class (iterated_ack_right_bound z) w 0 := ⟨le_trans (by omega) l⟩
  have : sc_reaches_class (iterated_ack_right_bound z) j 0 := ⟨le_trans (by omega) l⟩
  exact (approximation_extension_with_vanishing lv mul_e2_eq_self it ho m.1 (le_trans z a') (by omega) u.2 theta_specialization d (fun k e _ => bounded_vanishing_extends lv g q b m (e.trans (tree_edge g (ackermann_bound_index_leq_A1 z _))))
    fun y c => ⟨c.1.1, v _ a y c, v' _ a y c⟩).mono fun _ h =>
      elem_pred_monotone h (((ackermann_level_ordering (by omega) _).trans (g.le _)).trans (iterate_monotone_in_steps g (j := 4) (k := 9) (by omega) B))

end fast_growing_bounds_algebraic.irreducible_triple_structure.trivial_iteration_bounds
