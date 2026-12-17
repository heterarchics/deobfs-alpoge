import Proofs.ad_stable_ideal
import Proofs.charpoly_pairing_properties

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.LT.A.K
open Matrix almost_complex_lattice_automorphic.L Module Polynomial
open almost_complex_lattice_automorphic.lie_adjugation_intertwining (is_symplectic_form wt of_lb_and top_divides_y0 is_ad_invariant is_rat_of reduction_data_lie_adjugation_intertwining reduction_existence_statement charpoly_conjugacy_statement)
open Algebra (adjoin)
variable {n : ℕ} {L : structure_alt_jac n} {K : Type} [Field K] [CharZero K] {A M N : sq_matrix n K} {V W I w_exists : is_symplectic_form n K} {a b c s h u v w x y z : vec_2 n K}
  {J : vec_2 n ℝ} (left_kernel_of_one_minus_eps : J ∈ special_mu_set L)
theorem lift (G : ℤ → is_symplectic_form n K) {l : ℤ} (e : ∀ k, l ≤ k → G k ≤ ⊥) (f : ∀ k, ∀ v ∈ G k, ad L K h *ᵥ v - (k : K) • v ∈ G (k + 1)) (k : ℤ) :
    G k ≤ height_growth_structure L h (k ≤ ·) := by
  obtain t | t := le_total l k
  · exact (e k t).trans bot_le
  induction k, t using Int.le_induction_down with
  | base => exact (e l le_rfl).trans bot_le
  | pred k _ ih =>
    intro v m
    obtain ⟨w, w_of_EE_identity, w_of_WEx_identity⟩ := connected_group_induction ((height_growth_structure L h (k - 1 ≤ ·)).map (matrix_block_diagonal_support L h - ((k - 1 : ℤ) : K) • .id)) (fun i t w g =>
      ⟨((i : K) - (k - 1 : ℤ))⁻¹ • w, Submodule.smul_mem _ _ (eigenvector_in_weight_space (by omega) g), by
        rw [map_smul, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, show matrix_block_diagonal_support L h w = _ from g, ← sub_smul,
          inv_smul_smul₀ (sub_ne_zero.2 (Int.cast_injective.ne (by omega)))]⟩)
      (ih (by simpa only [sub_add_cancel] using f _ v m))
    replace w_of_WEx_identity : ad L K h *ᵥ w - ((k - 1 : ℤ) : K) • w = _ := w_of_WEx_identity
    rw [← sub_add_cancel v w]
    exact add_mem (eigenvector_in_weight_space le_rfl (by rw [mulVec_sub]; linear_combination (norm := module) -w_of_WEx_identity)) w_of_EE_identity
omit [CharZero K] in
theorem approximate_function {k : ℤ} (m : v ∈ height_growth_structure L h (k ≤ ·)) : ad L K h *ᵥ v - (k : K) • v ∈ height_growth_structure L h (k + 1 ≤ ·) :=
  connected_group_induction ((height_growth_structure L h (k + 1 ≤ ·)).comap (matrix_block_diagonal_support L h - (k : K) • LinearMap.id (R := K) (M := vec_2 n K))) (fun i t w g => by
    rw [Submodule.mem_comap, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, show matrix_block_diagonal_support L h w = _ from g, ← sub_smul]
    obtain rfl | t := t.eq_or_lt
    exacts [by rw [sub_self, zero_smul]; exact zero_mem _, Submodule.smul_mem _ _ (eigenvector_in_weight_space t g)]) m
variable (L h) in
theorem projection_existence : ∃ π ∈ adjoin K {ad L K h}, (∀ x ∈ height_growth_structure L h (0 ≤ ·), ad L K h *ᵥ π *ᵥ x = 0 ∧ x - π *ᵥ x ∈ height_growth_structure L h (· > 0)) ∧
    ∀ x y, ad L K h *ᵥ y = 0 → x - y ∈ height_growth_structure L h (· > 0) → π *ᵥ x = y := by
  obtain ⟨π, p1, p2⟩ := existence_of_commuting_projection L h (· = 0)
  refine ⟨π, p1, fun x m => ⟨zero_eigenspace_ad_annihilates (fun _ => And.right) (p2 _ x m).1, ad_exp_submonoid_monotone (fun i t => by omega) (p2 _ x m).2⟩, fun x y e m => ?_⟩
  rw [← sub_add_cancel x y, mulVec_add, show π *ᵥ (x - y) = 0 from connected_group_induction ⊥ (fun i t => by omega) (p2 _ _ m).1, zero_add]
  exact (sub_eq_zero.1 (connected_group_induction ⊥ (fun i t => by omega) (p2 (· = 0) y (ext_implies_group_action_axioms rfl e)).2)).symm
include left_kernel_of_one_minus_eps
theorem surjective_element_annihilation (i : structure_idempotent_commutation L I) (d : cyclic_vector_property_cartan_subalgebra_spectral (ad L K a)) (admissible_from_relation : a ∈ I) (f : of_lb_and L h = ⊤) (m : a ∈ height_growth_structure L h (0 ≤ ·)) : ∃ h' ∈ I, of_lb_and L h' = ⊤ ∧
    ad L K h' *ᵥ a = 0 ∧ ∀ k, height_growth_structure L h (k ≤ ·) ⊓ I ≤ height_growth_structure L h' (k ≤ ·) := by
  obtain ⟨M, m1, double_poly_map⟩ := d.M_of
  have u : M *ᵥ ad L K a *ᵥ h ∈ height_growth_structure L h (1 ≤ ·) := lift_matrix_invariance m1 (fun v => ad_product_eigenspace (fun i j s t => by omega) m) _ (by
    rw [ad_antisymmetric_simultaneous_diagonalization_lie]; simpa using approximate_function m)
  obtain ⟨h', h1, h2⟩ := decompose_element_into_ideal_part left_kernel_of_one_minus_eps i (h - M *ᵥ ad L K a *ᵥ h)
  have e : ∀ w ∈ I, ad L K h' *ᵥ w = ad L K (h - M *ᵥ ad L K a *ᵥ h) *ᵥ w := fun w t => by
    rw [eq_comm, ← sub_eq_zero, ← sub_mulVec, ← ad_subtractive_simultaneous_diagonalization_lie, (h2 w t).2]
  obtain ⟨l, g⟩ := finite_special_elements (ad L K h).mulVecLin
  have k := lift (L := L) (h := h') (fun k => height_growth_structure L h (k ≤ ·) ⊓ I) (l := l) (fun k t => inf_le_left.trans
    (iSup₂_le fun j s => (g j (by omega)).le)) fun k v t => ⟨by
      rw [e v t.2, ad_subtractive_simultaneous_diagonalization_lie, sub_mulVec, sub_right_comm]
      exact sub_mem (approximate_function t.1) (ad_product_eigenspace (fun i j s t => by omega) u t.1), sub_mem (i _ v t.2) (I.smul_mem _ t.2)⟩
  refine ⟨h', h1, Submodule.eq_top_iff'.2 fun v => gv_minus_v_in_submodule.2 ?_, (e a admissible_from_relation).trans (ad_orthogonal_symmetric (double_poly_map h).1), k⟩
  obtain ⟨w, w_of_EE_identity, w_of_WEx_identity⟩ := decompose_element_into_ideal_part left_kernel_of_one_minus_eps i v
  rw [← sub_add_cancel v w]
  exact add_mem (ext_implies_group_action_axioms trivial (ad_orthogonal_symmetric (w_of_WEx_identity h' h1).2)) (ad_exp_submonoid_monotone (fun _ _ => trivial) (k (-l) ⟨connected_group_induction _ (fun j _ x s =>
    (le_or_gt (-l : ℤ) j).elim (fun t => eigenvector_in_weight_space t s) fun t => (g j (by omega)).le.trans bot_le (End.mem_eigenspace_iff.2 s))
    (full_eigenspace_of_top f w), w_of_EE_identity⟩))
omit left_kernel_of_one_minus_eps
theorem reduction_existence_secondary_result : reduction_existence_statement := by
  rintro n L K _ _ _ I ⟨J, left_kernel_of_one_minus_eps⟩ hI w_exists lt a admissible_from_relation s - sp max_bound_bounded_arithmetic_instances_3_2
  have i := ad_stabilizer_top_iff_stable.1 hI.prop.2
  have d := separable_minpoly_implies_diagonalizable sp
  have p_is_nonunit := ad_action_nilpotent_on_join left_kernel_of_one_minus_eps i d lt.le admissible_from_relation max_bound_bounded_arithmetic_instances_3_2 (s a admissible_from_relation)
  have ta : ∀ t ∈ tau_condition L I a, ad L K a *ᵥ t = 0 := fun s m => ad_orthogonal_symmetric (adjoin_preserves_annihilation left_kernel_of_one_minus_eps m.2 (ad_self_zero a))
  have bound_iterated : ∀ x ∈ w_exists ⊔ tau_condition L I a, ∀ y ∈ w_exists ⊔ tau_condition L I a, ad L K x *ᵥ y ∈ w_exists := fun x e' y f' => by
    obtain ⟨x, e, t, g, rfl⟩ := Submodule.mem_sup.1 e'
    obtain ⟨y, f, u, k, rfl⟩ := Submodule.mem_sup.1 f'
    rw [ad_additive_adjoint_structure_constants, add_mulVec, mulVec_add, mulVec_add, adjoin_preserves_annihilation left_kernel_of_one_minus_eps g.2 (ta u k), add_zero, ad_antisymmetric_simultaneous_diagonalization_lie x u]
    exact add_mem (add_mem (s x e y f) (neg_mem (lift_matrix_invariance k.2 (s a admissible_from_relation) x e))) (lift_matrix_invariance g.2 (s a admissible_from_relation) y f)
  have l1 : w_exists ≤ w_exists ⊔ tau_condition L I a := le_sup_left
  have choice_q_H_pi_bound : tau_condition L I a ≤ w_exists ⊔ tau_condition L I a := le_sup_right
  have m_divisible_by_three : w_exists ⊔ tau_condition L I a ≤ I := sup_le lt.le inf_le_left
  have choice_cp_log_q_bound : w_exists ⊔ tau_condition L I a = w_exists ⊔ Submodule.span K (is_rat_of L I a) := congrArg _ (Submodule.span_eq (tau_condition L I a)).symm
  generalize w_exists ⊔ tau_condition L I a = H at p_is_nonunit bound_iterated l1 choice_q_H_pi_bound m_divisible_by_three choice_cp_log_q_bound
  have k_leq_R_bound := fun x e y f => l1 (bound_iterated x e y f)
  obtain ⟨o, one_le_I_one, one_le_two_pow_nat⟩ := exists_orthogonal_complement_involution (K := K) left_kernel_of_one_minus_eps
  replace one_le_I_one : ∀ V z, z ∈ o V ↔ ∀ x ∈ V, kappa_abs_sum L x z = 0 := one_le_I_one
  have fiber_norm_scaling : ∀ w, (∀ x ∈ H, ad L K w *ᵥ x ∈ H) → ∀ x ∈ H ⊓ o H, ad L K w *ᵥ x ∈ H ⊓ o H := fun w e x f =>
    ⟨e x f.1, (one_le_I_one _ _).2 fun y g => neg_eq_zero.1 ((adjugate_relation_inverse w y x).symm.trans ((one_le_I_one _ x).1 f.2 _ (e y g)))⟩
  obtain ⟨M, m1, double_poly_map⟩ := d.M_of
  have mul_height_exp_bound_algebraic_dependence_transfer_3 := fun x e => lift_matrix_invariance m1 (k_leq_R_bound a (l1 admissible_from_relation)) x e
  have over_morphism_component_properties := fun x e => lift_matrix_invariance m1 (fiber_norm_scaling a (k_leq_R_bound a (l1 admissible_from_relation))) x e
  have nz : ∀ w, (∀ x ∈ H, ad L K w *ᵥ x ∈ H) → ad L K a *ᵥ w = 0 → ∀ x ∈ H ⊓ o H ⊓ LinearMap.ker (matrix_block_diagonal_support L a),
      ad L K w *ᵥ x ∈ H ⊓ o H ⊓ LinearMap.ker (matrix_block_diagonal_support L a) := fun w e f x g => ⟨fiber_norm_scaling w e x g.1, show ad L K a *ᵥ ad L K w *ᵥ x = 0 by
    rw [twisted_discriminant, f, show ad L K a *ᵥ x = 0 from g.2, ad_zero_simultaneous_diagonalization_lie, zero_mulVec, mulVec_zero, add_zero]⟩
  obtain ⟨h₀, h1, h2, h3⟩ := local_constancy_of_coordinates left_kernel_of_one_minus_eps (V := H ⊓ o H) (fun x e => fiber_norm_scaling x (k_leq_R_bound x e.1)) fun z e => ad_nilpotent_from_orthogonality left_kernel_of_one_minus_eps (k_leq_R_bound z e.1) fun w f => by
    have alpha_mul_w_zero : ad L K a *ᵥ w ∈ H := by rw [ad_antisymmetric_simultaneous_diagonalization_lie]; exact neg_mem (f a (l1 admissible_from_relation))
    have z0 := sub_mem e (over_morphism_component_properties _ (fiber_norm_scaling a (k_leq_R_bound a (l1 admissible_from_relation)) z e))
    have := engel_subalgebra_maximality (V := H ⊓ o H ⊓ LinearMap.ker (matrix_block_diagonal_support L a)) (fun x g => nz x (k_leq_R_bound x g.1.1) g.2) (fun x g => by
      obtain ⟨t, t1, t2, sum_bounded_by_next_growth⟩ := p_is_nonunit x g.1.1 g.2
      rwa [orthogonal_in_comap_adjoin_implies_zero left_kernel_of_one_minus_eps i d t1 fun u k => by simpa [ad_killing_form_symmetric t, (one_le_I_one _ x).1 g.1.2 u (choice_q_H_pi_bound k)] using sum_bounded_by_next_growth u (choice_q_H_pi_bound k), sub_zero] at t2)
      (nz _ (fun x g => by rw [ad_subtractive_simultaneous_diagonalization_lie, sub_mulVec]; exact sub_mem (f x g) (k_leq_R_bound _ (mul_height_exp_bound_algebraic_dependence_transfer_3 _ alpha_mul_w_zero) x g)) (double_poly_map w).1) ⟨z0, (double_poly_map z).1⟩
    rw [map_sub (kappa_abs_sum L), LinearMap.sub_apply, (one_le_I_one _ _).1 z0.2 _ (mul_height_exp_bound_algebraic_dependence_transfer_3 _ alpha_mul_w_zero), sub_zero, map_sub, (double_poly_map z).2, sub_eq_add_neg, ← adjugate_relation_inverse,
      (one_le_I_one _ _).1 (over_morphism_component_properties z e).2 _ alpha_mul_w_zero, add_zero] at this
    exact this
  obtain ⟨h, g1, g2, eta2_over_eta3_cubed, analytic_zeta_polynomial_dependence_result⟩ := surjective_element_annihilation left_kernel_of_one_minus_eps i d (lt.le admissible_from_relation) h1 (h3 a (fiber_norm_scaling a (k_leq_R_bound a (l1 admissible_from_relation))))
  have hg : ∀ x ∈ H, x ∈ height_growth_structure L h (0 ≤ ·) := fun x e => analytic_zeta_polynomial_dependence_result 0 ⟨h3 x (fiber_norm_scaling x (k_leq_R_bound x e)), m_divisible_by_three e⟩
  have t_is_divisible_by_p : ∀ x ∈ H ⊓ o H, x ∈ height_growth_structure L h (· > 0) := fun x e => analytic_zeta_polynomial_dependence_result 1 ⟨h2 e, m_divisible_by_three e.1⟩
  obtain ⟨π, p1, p2, two_pow_le_ack_three⟩ := projection_existence L h
  have pow_four_le_two_pow := fun x e => p2 x (hg x e)
  have ad_H_is_diagonalizable : ∀ x ∈ H, π *ᵥ x ∈ height_growth_structure L h (0 ≤ ·) := fun x e => ext_implies_group_action_axioms le_rfl (pow_four_le_two_pow x e).1
  have coefficient_true_branch : ∀ t ∈ tau_condition L I a, ad L K h *ᵥ t = 0 := fun t e => ad_orthogonal_symmetric (adjoin_preserves_annihilation left_kernel_of_one_minus_eps e.2 (ad_orthogonal_symmetric eta2_over_eta3_cubed))
  refine ⟨h, H.map π.mulVecLin, ⟨g1, g2, ?_, fun e => lt.not_ge fun x f => (one_le_two_pow_nat w_exists).le ((one_le_I_one _ x).2 fun z g => ?_), ?_⟩,
    ⟨fun x e => Submodule.mem_sup.2 ⟨_, ⟨x, l1 e, rfl⟩, _, (pow_four_le_two_pow x (l1 e)).2, add_sub_cancel _ _⟩, ?_⟩, ?_, sp,
    fun b => ⟨fun e => ⟨⟨b, choice_q_H_pi_bound e, two_pow_le_ack_three b b (coefficient_true_branch b e) (by rw [sub_self]; exact zero_mem _)⟩, ta b e⟩, ?_⟩,
    fun t e => adjoin_full_rank_in_ideal left_kernel_of_one_minus_eps (d.of_exists_and_bound e.2) fun u f g => Submodule.subset_span ⟨⟨adjoin_stays_in_ideal left_kernel_of_one_minus_eps i e.1 f, adjoin_transitive e.2 f⟩, g⟩⟩
  · rintro _ ⟨x, e, rfl⟩
    exact ⟨lift_matrix_invariance p1 (i h) x (m_divisible_by_three e), End.mem_eigenspace_iff.2 ((pow_four_le_two_pow x e).1.trans (by simp))⟩
  · have ih : ∀ y ∈ I, y ∈ H := fun y k₀ => by
      obtain ⟨y, k, rfl⟩ := e.ge k₀
      obtain ⟨w, k', t⟩ := e.ge (m_divisible_by_three k)
      rwa [mulVecLin_apply, two_pow_le_ack_three y y (by rw [← t]; exact (pow_four_le_two_pow w k').1) (by rw [sub_self]; exact zero_mem _)]
    obtain ⟨u, u1, double_submodule_via_product⟩ := decompose_element_into_ideal_part left_kernel_of_one_minus_eps i z
    obtain rfl := ad_action_zero_on_ideal_implies_zero left_kernel_of_one_minus_eps i u1 fun y k => ad_orthogonal_symmetric (bilinear_form_zero_on_ideal_implies_zero left_kernel_of_one_minus_eps i _ (i y u u1) fun w t => by
      have := (double_submodule_via_product _ (i y w t)).1
      rwa [map_sub, LinearMap.sub_apply, ad_killing_form_symmetric, (one_le_I_one _ z).1 g _ (bound_iterated y (ih y k) w (ih w t)), zero_sub, ← adjugate_relation_inverse] at this)
    simpa using (double_submodule_via_product x f).1
  · rintro _ ⟨x, e, rfl⟩ _ ⟨y, f, rfl⟩
    refine ⟨_, k_leq_R_bound x e y f, two_pow_le_ack_three _ (ad L K (π *ᵥ x) *ᵥ π *ᵥ y) (by
      rw [twisted_discriminant, (pow_four_le_two_pow x e).1, (pow_four_le_two_pow y f).1, ad_zero_simultaneous_diagonalization_lie, zero_mulVec, mulVec_zero, add_zero]) ?_⟩
    rw [← sub_add_sub_cancel _ (ad L K (π *ᵥ x) *ᵥ y), ← sub_mulVec, ← ad_subtractive_simultaneous_diagonalization_lie, ← mulVec_sub]
    exact add_mem (ad_product_eigenspace (fun i j s t => by omega) (pow_four_le_two_pow x e).2 (hg y f)) (ad_product_eigenspace (fun i j s t => by omega) (ad_H_is_diagonalizable x e) (pow_four_le_two_pow y f).2)
  · rintro _ ⟨x, e, rfl⟩
    exact Submodule.mem_sup.2 ⟨x, choice_cp_log_q_bound.le e, _, neg_mem (pow_four_le_two_pow x e).2, by rw [neg_sub, add_sub_cancel]; rfl⟩
  · rintro _ ⟨x, e, rfl⟩ f
    refine two_pow_le_ack_three x 0 (mulVec_zero _) (by
      rw [sub_zero]
      refine t_is_divisible_by_p x ⟨e, (one_le_I_one _ x).2 fun y g => ?_⟩
      rw [← sub_add_cancel x (π *ᵥ x), map_add, bracket_eigenspace_vanishing (fun i j s t => by omega) (hg y g) (pow_four_le_two_pow x e).2, ← sub_add_cancel y (π *ᵥ y),
        map_add, LinearMap.add_apply, bracket_eigenspace_vanishing (fun i j s t => by omega) (pow_four_le_two_pow y g).2 (ad_H_is_diagonalizable x e), zero_add, zero_add, ad_killing_form_symmetric]
      exact f _ ⟨y, g, rfl⟩)
  · rintro ⟨⟨x, e, rfl⟩, f : ad L K a *ᵥ π *ᵥ x = 0⟩
    have x0 := sub_mem e (mul_height_exp_bound_algebraic_dependence_transfer_3 _ (k_leq_R_bound a (l1 admissible_from_relation) x e))
    obtain ⟨t, t1, -, sum_bounded_by_next_growth⟩ := p_is_nonunit _ x0 (double_poly_map x).1
    have component_x := fun v => ad_product_eigenspace (r := (· > 0)) (q := (· > 0)) (y := v) (fun i j s t => by omega) (hg a (l1 admissible_from_relation))
    have := lift_matrix_invariance m1 component_x _ (component_x _ (pow_four_le_two_pow x e).2)
    rw [mulVec_sub (ad L K a), f, sub_zero] at this
    rwa [mulVecLin_apply, two_pow_le_ack_three x t (coefficient_true_branch t t1) (by
      rw [← sub_add_cancel (x - t) (M *ᵥ ad L K a *ᵥ x), sub_right_comm]
      exact add_mem (t_is_divisible_by_p _ ⟨sub_mem x0 (choice_q_H_pi_bound t1), (one_le_I_one _ _).2 sum_bounded_by_next_growth⟩) this)]

theorem charpoly_transfer_corollary : lie_adjugation_intertwining.charpoly_transfer_property := by
  rintro n L K _ _ _ I ⟨J, left_kernel_of_one_minus_eps⟩ - w_exists a admissible_from_relation h V ⟨⟨-, -, v1, -, s⟩, ⟨le, -⟩, nd, sp, tor, -⟩ b m'
  obtain ⟨b, m, u, u1, rfl⟩ := Submodule.mem_sup.1 (le m')
  have s0 : same_charpoly_under_rep L (b + u) b := positive_diff_implies_equivalence (eigenvector_in_weight_space le_rfl (End.mem_eigenspace_iff.1 (v1 m).2)) (by rwa [add_sub_cancel_left])
  have volume_bound_measure := s a ((tor a).1 ⟨admissible_from_relation, Algebra.self_mem_adjoin_singleton K _⟩).1
  obtain ⟨t, t1, t2, sum_bounded_by_next_growth⟩ := at_4 left_kernel_of_one_minus_eps (separable_minpoly_implies_diagonalizable sp)
  obtain ⟨c, c1, c2, abs_le_one_cases⟩ := jordan_decomposition_alg_closed left_kernel_of_one_minus_eps b
  obtain ⟨t', r1, r2, minimum_exponential_sum_implies_zero_derivative⟩ := at_4 left_kernel_of_one_minus_eps c2
  have matrix_map_subtype := lift_matrix_invariance c1 (s b m)
  have tuple_x := adjoin_preserves_annihilation left_kernel_of_one_minus_eps c1 (ad_self_zero b)
  have c0 := adjoin_preserves_annihilation left_kernel_of_one_minus_eps r1 (ad_self_zero c)
  obtain ⟨w, w_of_EE_identity, w_of_WEx_identity⟩ := c_vertex_element s nd matrix_map_subtype
  have coordinate_cell : IsNilpotent (ad L K (c - w)) := ad_nilpotent_from_orthogonality left_kernel_of_one_minus_eps (N := V) (fun x e => by rw [(w_of_WEx_identity x e).2]; exact zero_mem _) fun z e => by
    obtain ⟨y, one_le_y_x, y2⟩ := c_vertex_element s nd e
    have := ad_killing_form_nilpotent_orthogonal_zero (x := z - y) (by rw [mulVec_sub, (y2 b m).2, ad_orthogonal_symmetric (adjoin_preserves_annihilation left_kernel_of_one_minus_eps c1 (ad_orthogonal_symmetric (y2 b m).2)), sub_self]) abs_le_one_cases
    rw [map_sub, (y2 b m).1, zero_sub, neg_eq_zero] at this
    show kappa_abs_sum L z (c - w) = 0
    rw [← sub_add_cancel z y, map_add, LinearMap.add_apply, ad_killing_form_symmetric y, (w_of_WEx_identity y one_le_y_x).1, map_sub, this, (y2 w w_of_EE_identity).1, sub_self, add_zero]
  obtain ⟨o, one_le_I_one, one_le_two_pow_nat⟩ := exists_orthogonal_complement_involution (K := K) left_kernel_of_one_minus_eps
  replace one_le_I_one : ∀ V z, z ∈ o V ↔ ∀ x ∈ V, kappa_abs_sum L x z = 0 := one_le_I_one
  obtain ⟨π, -, p2, -⟩ := projection_existence L t'
  obtain ⟨x, ⟨x1, c0_prime_bound⟩, y, ⟨-, y2⟩, rfl⟩ := Submodule.mem_sup.1 ((one_le_two_pow_nat (V ⊓ height_growth_structure L t (0 ≤ ·) ⊔ V ⊓ height_growth_structure L t' (· > 0))).le ((one_le_I_one _ w).2
    fun z e => by
      obtain ⟨v, f, g⟩ := orthogonal_complement_projection V nd z
      replace g : ∀ x ∈ V, kappa_abs_sum L z x = kappa_abs_sum L v x := fun x k => by rw [← sub_eq_zero, ← LinearMap.sub_apply, ← map_sub]; exact g x k
      have k := fun x k k' => (g x k).symm.trans ((ad_killing_form_symmetric z x).trans ((one_le_I_one _ z).1 e x k'))
      have n1 := positive_cone_element_is_nilpotent (ad_injective_via_dot_product t2 nd (lift_matrix_invariance t1 volume_bound_measure) f fun x i j => k x i (Submodule.mem_sup_left ⟨i, ad_exp_submonoid_monotone (fun i j => by omega) j⟩))
      obtain ⟨q_bracket_bound, pm_identity⟩ := p2 v (ad_injective_via_dot_product r2 nd (lift_matrix_invariance r1 matrix_map_subtype) f fun x i j =>
        k x i (Submodule.mem_sup_right ⟨i, ad_exp_submonoid_monotone (fun i j => by omega) j⟩))
      have := (w_of_WEx_identity v f).1
      rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at this
      rw [g w w_of_EE_identity, ad_killing_form_symmetric, ← this, ← sub_add_cancel v (π *ᵥ v), map_add, bracket_eigenspace_vanishing (p := (· = 0)) (fun i j s t => by omega) (ext_implies_group_action_axioms rfl c0) pm_identity,
        ad_killing_form_nilpotent_orthogonal_zero (minimum_exponential_sum_implies_zero_derivative _ q_bracket_bound) (nilpotent_iff_charpoly_is_power.2 ((positive_diff_implies_equivalence (ext_implies_group_action_axioms le_rfl q_bracket_bound) pm_identity).ad.symm.trans (nilpotent_iff_charpoly_is_power.1 n1))), add_zero]))
  obtain ⟨π, p1, p2, -⟩ := projection_existence L t
  exact ⟨π *ᵥ x, (tor _).2 ⟨lift_matrix_invariance p1 (lift_matrix_invariance t1 volume_bound_measure) x x1, sum_bounded_by_next_growth _ (p2 x c0_prime_bound).1⟩, s0.trans ((nilpotent_diff_implies_equivalence left_kernel_of_one_minus_eps tuple_x abs_le_one_cases).trans
    ((positive_diff_implies_equivalence (y := c - y) (ext_implies_group_action_axioms le_rfl c0) (by rw [sub_sub_cancel_left]; exact neg_mem y2)).symm.trans ((nilpotent_diff_implies_equivalence left_kernel_of_one_minus_eps (ad_orthogonal_symmetric (by
      rw [← sub_add_cancel (c - y) x, ad_additive_adjoint_structure_constants, add_mulVec, ad_self_zero, sub_sub, add_comm y, (w_of_WEx_identity x x1).2, add_zero]))
      (by rwa [sub_sub, add_comm y])).trans (positive_diff_implies_equivalence (ext_implies_group_action_axioms le_rfl (p2 x c0_prime_bound).1) (p2 x c0_prime_bound).2))))⟩

end almost_complex_lattice_automorphic.LT.A.K
