import Proofs.homogeneous_poly_inequalities

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace almost_complex_lattice_automorphic.transfer_structure_congruence.homogeneous_polynomial_vanishing_and_lattice_decomposition
open Matrix Complex Set MvPolynomial almost_complex_lattice_automorphic.good_tuple_structure_polynomial_representation_and_determinant_solvers
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds)
open matrix_quadratic_form_bounds.F (g_S_bound)
open automorphic_forms.complex_factorization (separation_iff_pointwise)
variable {D E : data_bundle_almost_complex_lattice_automorphic} {κ : Type} [Fintype κ] {M j : ℕ} {θ : vec_2 D.n ℝ → κ → ℂ}

theorem base_existence_key (lo : good_tuple_structure_polynomial_representation_and_determinant_solvers.jet_extension_local) {𝒯} (B : D.Base M θ 𝒯) (m0 : 0 < M) (ad_J_is_idempotent_cubed : 3 ∣ M) : ∃ k, separation_data_structure D M (D.tag_of M) k θ := by
  obtain ⟨k, kappa_injective, triple_y_one_one_y_inv⟩ := B.full
  refine ⟨k * 1, ⟨by omega, m0, ad_J_is_idempotent_cubed, ⟨le_rfl, by rw [Subgroup.subgroupOf_self]; infer_instance⟩, fun i =>
    (triple_y_one_one_y_inv 1 _).2 ⟨X i, isHomogeneous_X ℂ i, fun _ _ => (eval_X i).symm⟩⟩,
    fun y u y' v h => ((B.sep y u y' v).1 h).imp fun γ a => ⟨a.1, y, rfl, a.2⟩, B.derivative_injectivity, fun x u => ?_⟩
  obtain ⟨T, t, t0⟩ := B.model.Z_F_family x u
  obtain ⟨c, c0, -⟩ := max_bound_bounded_arithmetic_instances_3_2 (B.model.ne x u)
  have ev : ∀ z : κ → ℂ, eval z (X c * ∏ i ∈ T, X i) = z c * ∏ i ∈ T, z i := fun z => by simp
  refine ⟨1 + T.card, X c * ∏ i ∈ T, X i, by omega, (isHomogeneous_X ℂ c).mul (by
    simpa using IsHomogeneous.prod T X (fun _ => 1) fun i _ => isHomogeneous_X ℂ i), (ev _).trans_ne (mul_ne_zero c0 t0),
    fun ε ε0 => (lo D M κ θ 𝒯 m0 ad_J_is_idempotent_cubed B ε ε0).imp fun K a => ⟨a.1, a.2.1, fun y v w n =>
      a.2.2 T t y v (le_of_mul_le_mul_left ?_ (norm_pos_iff.2 n))⟩⟩
  rw [ev, norm_mul, pow_add, pow_one, mul_left_comm] at w
  rw [mul_left_comm, mul_left_comm ε]
  exact w.trans (mul_le_mul_of_nonneg_right (norm_le_pi_norm _ c) (norm_nonneg _))
theorem matrix_block_embedding (lv : F.theta_abelian_variety_heights) (m0 : galois_analytic_division_framework) {P : transfer_structure_transfer_structure_congruence E} (h : ∀ M σ z z' w, 0 < M → 3 ∣ M → P.is_Galois_equivariant_pair σ z z' w →
    ∃ R : vec_2 E.n ℝ → vec_2 E.n ℝ → Prop, (∀ x' ∈ E.X, ∃ x, R x x' ∧ P.transfer_relation_at_N σ w M x x') ∧
    ∀ W, compatible_subring_structure E M W → ∀ x ∈ E.X, x ∉ W → ∃ f : vec_2 E.n ℝ → ℂ, ∃ f' ∈ E.tempered_analytic_functions, f x ≠ 0 ∧ (∀ a ∈ W, f a = 0) ∧
      ∀ a a', R a a' → (f a = 0 ↔ f' a' = 0)) : weight_pair_condition P := fun M σ z z' w m1 ad_J_is_idempotent_cubed mk W cl => by
  obtain ⟨R, surjectivity_alpha, h⟩ := h M σ z z' w m1 ad_J_is_idempotent_cubed mk
  obtain ⟨-, -, -, a⟩ := m0 E P σ z z' w mk
  have key : ∀ x x', P.transfer_relation_at_N σ w M x x' → x' ∈ jet_universe_contains_special_set (E.tag_of M) (g_S_bound (P.transfer_relation_at_N σ w M) W) → x ∈ W :=
    fun x x' b ⟨γ, g, y', ⟨y, one_le_y_x, y2⟩, e⟩ => by
      obtain ⟨δ, d, _, rfl, rfl⟩ := ((a M y y' m1 ad_J_is_idempotent_cubed y2).2 x x' b).2 ⟨γ, g, y', rfl, e⟩
      exact closure_eq_invariant_set.1 cl.2 δ d _ one_le_y_x
  have sub : g_S_bound (P.transfer_relation_at_N σ w M) W ⊆ E.X := fun x' ⟨_, _, _, b, _⟩ => (P.wf _ _ _ _ b).2.1
  refine ⟨separation_iff_pointwise.2 ⟨sub, fun x' u n => ?_⟩, closure_eq_invariant_set.2 fun γ g x' u => ?_⟩
  · obtain ⟨x, b, b'⟩ := surjectivity_alpha x' u
    obtain ⟨f, f', f1, f2, l_fixes_vector_c, bracket_mul_vec_commute_phi⟩ := h W cl x (b'.elim fun _ c => (P.wf _ _ _ _ c.1).1) fun v => n ⟨x, v, b'⟩
    exact ⟨f', f1, fun v => f2 ((bracket_mul_vec_commute_phi x x' b).2 v), fun y' v => (surjectivity_alpha y' (sub v)).elim fun y c =>
      (bracket_mul_vec_commute_phi y y' c.1).1 (l_fixes_vector_c y (key y y' c.2 (subset_of_saturation _ _ v)))⟩
  · obtain ⟨x, -, b⟩ := surjectivity_alpha _ (group_action_preserves_subset lv g (sub u))
    exact ⟨x, key _ _ b ⟨γ, g, x', u, rfl⟩, b⟩
theorem matrix_conjugate {Q : MvPolynomial κ ℂ} (q : Q.IsHomogeneous j) (σ : ℂ ≃+* ℂ) {x y : κ → ℂ} (h : valid_params_probabilistic_independence_bounds (fun i => σ (x i)) y) :
    eval x Q = 0 ↔ eval y (MvPolynomial.map (σ : ℂ →+* ℂ) Q) = 0 := by
  obtain ⟨s, s0, rfl⟩ := h
  have := map_eval (σ : ℂ →+* ℂ) x Q
  rw [homogeneous_eval_scalar_mul (q.map _), mul_eq_zero_iff_left (pow_ne_zero j s0)]
  exact ⟨fun z => this.symm.trans (by rw [z, map_zero]), fun z => σ.injective ((this.trans z).trans (map_zero σ).symm)⟩
theorem product_in_function_space (h : ∀ i, (fun y => θ y i) ∈ D.tempered_analytic_functions) (A : Matrix κ κ ℂ) (I : Fin j → κ) :
    (fun y => ∏ l, (A *ᵥ θ y) (I l)) ∈ D.tempered_analytic_functions :=
  prod_preserves_S (R := product_height D) fun _ _ => sum_preserves_S fun i _ => mul_mem (const_mem_bounded_diff_on _) (h i)

theorem embed_to_r_vector (lv : F.theta_abelian_variety_heights) (lo : good_tuple_structure_polynomial_representation_and_determinant_solvers.jet_extension_local) (pd : matrix_entries_are_polynomials_of_degree_le) (lp : direct_sum_preserves_structure) (pm : matrix_entrywise_polynomial_growth_bound) (m0 : galois_analytic_division_framework) (wz : separation_property_transfer_structure_congruence) (wp : separation_product_closure) (swap_flag : separation_implies_matrix_representation) : integer_matrix_properties :=
    fun g D' ρ π s T t D C => by
  obtain ⟨E, e, p⟩ := pd D D'
  obtain ⟨P, hP⟩ := pm D D' E e p (transfer_from_class C) T
  refine ⟨E, e, P, p, hP, matrix_block_embedding lv m0 fun M σ z z' w m1 ad_J_is_idempotent_cubed mk => ?_⟩
  obtain ⟨Λ, k', κ', _, θ', B', a'⟩ := swap_flag g D' ρ π s T t M m1 ad_J_is_idempotent_cubed
  have b := (C.base M m1 ad_J_is_idempotent_cubed).1
  obtain ⟨k, B⟩ := base_existence_key lo b m1 ad_J_is_idempotent_cubed
  obtain ⟨G, B''⟩ := wp D D' E e p M _ Λ k k' _ _ _ _ B B'
  obtain ⟨x₀, y₀, u, x₁, y₁, u', c, c', -, -, cg⟩ := (hP σ z z' w).1 mk
  obtain ⟨A, -, a⟩ := C.lin M σ x₀ y₀ u m1 ad_J_is_idempotent_cubed c
  obtain ⟨A', a'⟩ := a' σ x₁ y₁ u' c'
  obtain ⟨p1, p2⟩ := linear_map_lift lp p
  refine ⟨fun x x' => valid_params_probabilistic_independence_bounds (fun i => σ (slice_by_index e (fun x (I : Fin k' → _) => ∏ l, C.θ M x (I l))
    (fun x (I : Fin k → _) => ∏ l, θ' x (I l)) x i)) (slice_by_index e (fun x (I : Fin k' → _) => ∏ l, (A *ᵥ C.θ M x) (I l))
    (fun x (I : Fin k → _) => ∏ l, (A' *ᵥ θ' x) (I l)) x'), fun z hz => ?_, fun W cl x hx n => ?_⟩
  · obtain ⟨y, y', rfl⟩ := exists_sum_decomposition e z
    obtain ⟨h1, h2⟩ := (p.2.1 y y').1 hz
    obtain ⟨u₀, -, mk', inv_apply_2⟩ := (m0 D (transfer_from_class C) σ x₀ y₀ u c).1
    obtain ⟨x, m⟩ := (transfer_from_class C).tot M _ _ _ _ m1 ad_J_is_idempotent_cubed mk' y h1
    obtain ⟨v, d, matrix_map_subtype⟩ := (inv_apply_2 M m1 x y).2 m
    obtain ⟨x', ⟨v', d', h_v'_prop⟩, s', h_coefficient_update, h'⟩ := a' y' h2
    obtain ⟨s, s0, h⟩ := (a x (C.wf _ _ _ _ d).1).2 y v d matrix_map_subtype
    refine ⟨probability_x e x x', ⟨s ^ k' * s' ^ k, mul_ne_zero (pow_ne_zero _ s0) (pow_ne_zero _ h_coefficient_update), _root_.funext fun I => ?_⟩,
      fun N => reindex_family_via_equiv_structure_transfer_via_reindexing e (v N) (v' N), (hP _ _ _ _).2 ⟨x, y, v, x', y', v', d, d', rfl, rfl, fun _ _ _ _ => by simp⟩, fun i j => ?_⟩
    · simp only [pair_bilinear_form, h, h', Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, map_mul, map_prod]
      ring
    have tuple_x : (M : ℤ) ∣ (reindex_family_via_equiv_structure_transfer_via_reindexing e (v M) (v' M) - reindex_family_via_equiv_structure_transfer_via_reindexing e (u M) (u' M)) i j := by
      obtain ⟨i | i, rfl⟩ := e.surjective i <;> obtain ⟨j | j, rfl⟩ := e.surjective j
      exacts [by simpa [reindex_family_via_equiv_structure_transfer_via_reindexing] using matrix_map_subtype i j, by simp [reindex_family_via_equiv_structure_transfer_via_reindexing], by simp [reindex_family_via_equiv_structure_transfer_via_reindexing], by simpa [reindex_family_via_equiv_structure_transfer_via_reindexing] using h_v'_prop i j]
    have := tuple_x.sub (cg M m1 i j)
    simp only [Matrix.sub_apply] at this ⊢
    rwa [sub_sub_sub_cancel_right] at this
  obtain ⟨_, ⟨j, Q, q, -, rfl⟩, f2, l_fixes_vector_c⟩ := (separation_iff_pointwise.1 (wz E M G _ _ _ B'' W cl)).2 x hx n
  exact ⟨_, _, mvpoly_eval_mem_bounded_diff_on (θ := slice_by_index e (fun x (I : Fin k' → _) => ∏ l, (A *ᵥ C.θ M x) (I l))
    fun x (I : Fin k → _) => ∏ l, (A' *ᵥ θ' x) (I l)) (fun I => mul_mem (p1.product_height (product_in_function_space b.jet_implies A I.1))
      (p2.product_height (product_in_function_space (fun i => (B'.theta_specialization.2.2.2.2 i).1) A' I.2))) (MvPolynomial.map (σ : ℂ →+* ℂ) Q), f2, l_fixes_vector_c,
    fun _ _ => matrix_conjugate q σ⟩

end almost_complex_lattice_automorphic.transfer_structure_congruence.homogeneous_polynomial_vanishing_and_lattice_decomposition
