import Proofs.hensel_lift_positivity
import Proofs.finite_basis_decomposition

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.transfer_data_structure_lie_adjugation_intertwining.data_structure_height_bounds_and_theta_series_approximation
open Matrix almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2 almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.modulus_exponent_shifted almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.K Filter
open almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.A hiding power_bounds
section
variable {T x y : ℝ} {a b c : ℕ} (h : 2 ≤ T)
theorem bounded_rational_scaling.le {z : ℂ} (u : bounded_rational_scaling x z) (l : x ≤ y) : bounded_rational_scaling y z := let ⟨d, a, b, c⟩ := u
  ⟨d, a, ⟨b.1, fun σ => (b.2 σ).trans (Real.exp_le_exp.2 l)⟩, c.1, fun σ => (c.2 σ).trans (Real.exp_le_exp.2 l)⟩
theorem intertwining_pow (x0 : 0 ≤ x) (u : x ≤ T ^ a) : x ^ b ≤ T ^ (a * b) := pow_mul T a b ▸ pow_le_pow_left₀ x0 u b
include h
theorem exists_shifted (u : x ≤ T ^ a) (l : a ≤ b) : x ≤ T ^ b := u.trans (pow_le_pow_right₀ (by linarith) l)
theorem pad_prefix (u : x ≤ T ^ a) (v : y ≤ T ^ a) : x + y ≤ T ^ (a + 1) := by
  have : 0 ≤ T ^ a := by positivity
  rw [pow_succ]
  nlinarith
theorem scalar_mul_le_power_sum (x0 : 0 ≤ x) (u : x ≤ T ^ a) : c * x ≤ T ^ (c + a) := pow_add T c a ▸ mul_le_mul
  ((show (c : ℝ) ≤ 2 ^ c by exact_mod_cast c.lt_two_pow_self.le).trans (pow_le_pow_left₀ two_pos.le h c)) u x0 (by positivity)
end
theorem mem_of_mem_le {n l : ℕ} {H : frobenius_lift_framework.graded_structure n l} {R : Type} [CommRing R] {Λ} {A A' : Subring R} (h : A ≤ A') : algebraic_group_decomposition.G H Λ A ≤ algebraic_group_decomposition.G H Λ A' :=
  sup_le (algebraic_group_decomposition.t_upper_bound fun ν _ a b => algebraic_group_decomposition.torus_in_group_G (algebraic_group_decomposition.unit_action_in_T ν (h a) (h b))) (algebraic_group_decomposition.upper_monotone_in_level fun _ a b _ c => algebraic_group_decomposition.root_elem_in_group_G a b (h c))
variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {p : ℕ} [Fact p.Prime] {e : p_adic_data_structure D C p}

theorem deep_algebraic_existence_result (E : comprehensive_algebraic_structure e) (matrix_conjugate : ∀ P P' Q' : triplet_structure e, compatible_data e.v.σ P P' → (compatible_data e.v.σ P Q' → filtration_structure_module_map_teichmuller_2.Eq P' Q') ∧
      ∀ g, compatible_data e.v.σ (P.apply_group_element_at_index g) (P'.apply_group_element_at_index (g.map e.σ))) (fr : ∀ (P : triplet_structure e) h b, structure_special_element_closure_congruence P h b → ∀ g ∈ algebraic_group_decomposition.G e.H ⊤ ⊤,
      structure_special_element_closure_congruence (P.apply_group_element_at_index g) (g * h) (g * b * (g.map e.σ)⁻¹)) {g} (m : g ∈ e.𝒢) {x y F} (o : g.is_pull_family x y F) (k : H.vector_field_and_frame_conditions)
    (hk : ∀ z ∈ k, e.v.σ z = z ∧ ∀ ε : ℝ, 0 < ε → ∃ q : ℚ, e.v.ν (z - q) < ε) (hx : ∀ r, x r ∈ e.w.V.toSubring ⊓ k.toSubring) {q}
    (q_bracket_bound : q ∈ algebraic_group_decomposition.G e.H ⊤ (e.w.V.toSubring ⊓ k.toSubring)) (pm_identity : strict_weight_vanishing e.H e.μ q) : uniform_diophantine_structural_data.good_function_structure_probabilistic_independence_bounds C e.v y ∧
      ∀ (P : triplet_structure e) b γ, P.y = y → cartan_matrix_condition P b γ → ∃ b', cartan_matrix_condition (⟨y, 1, q * F⟩ : triplet_structure e) b' γ := by
  obtain ⟨X, -, f, -⟩ := g.fr x y F o
  let a2_2 : g.R →+* e.w.V := x.codRestrict _ fun r => (hx r).1
  constructor
  · have le : ∀ j, e.v.ν (C.θ 3 y j) ≤ e.v.ν (C.θ 3 y g.i) := fun j => by
      rw [← f j, map_mul]; exact mul_le_of_le_one_left (e.v.ν.nonneg _) (v_invariant_under_proj (a2_2 _))
    obtain ⟨n0, i, n1⟩ := Q.sup_valuation_norm_pos (C := C) e.v X
    have shift_two := (n1.trans_le (le i)).antisymm (Q.valuation_le_threshold e.v y g.i)
    obtain ⟨T, t1, t2⟩ := g.Z_F_family
    refine ⟨X, ⟨T, t1, (map_prod _ _ _).trans (Finset.prod_eq_pow_card fun j m => ?_)⟩, fun i j => (hk _ ?_).2⟩
    · rw [← f j, map_mul, shift_two, show e.v.ν (x (g.f j)) = 1 from (v_invariant_under_proj (a2_2 _)).antisymm ((map_one e.v.ν).ge.trans
        (divisibility_iff_padic_norm_bound.1 (((t2 j m).map a2_2).dvd (a := 1)))), one_mul]
    · rw [← f i, ← f j, mul_div_mul_right _ _ (e.v.ν.pos_iff.1 (shift_two ▸ n0))]
      exact div_mem (hx _).2 (hx _).2
  rintro ⟨y, a, prime_property_type⟩ b γ rfl ⟨rfl, ⟨h, -, -, -, mk⟩, tower_height_bound, h_gamma_lt, c1, -⟩
  obtain ⟨c, G, z, complement_wrt_subalgebra_sup⟩ := E.complement_wrt_subalgebra_sup mk
  obtain ⟨a, admissible_from_relation, j, x', xj, -, den, on⟩ := e.full_system_cond.neighborhood_property_conclusion g m a2_2 y F o
  have o' := (on x' y F).2 (xj ▸ o)
  obtain ⟨κ, rfl⟩ : ∃ κ : sq_matrix e.s.N ℂ, prime_property_type = κ * F := by
    obtain ⟨y₀, a₀, F₀, ⟨d, cd, α, u, rfl, t2, sum_bounded_by_next_growth⟩, kappa_injective, orthogonal_pair_l⟩ := relation_backward_direction complement_wrt_subalgebra_sup.2.1
    obtain ⟨δ, g, rfl⟩ := lift_to_set_member u cd three_pos (abs_le_one_cases E.p_gt_three) (mul_one (semiconj_map p α) ▸ (show a₀ = _ from t2) ▸ kappa_injective)
    obtain ⟨κ, -, w⟩ := e.full_system_cond.property_downward 3 3 a admissible_from_relation c complement_wrt_subalgebra_sup.2.1.1 _ _ _ _ _ _ o' (congruence_group_action_mul g (hom_group_action_equiv δ y ▸ orthogonal_pair_l))
    exact ⟨matrix_map_K_to_C e h * κ, by rw [Matrix.mul_assoc, ← w]; exact sum_bounded_by_next_growth.symm.trans (Matrix.mul_assoc _ _ _)⟩
  have coefficient_with_base : ∀ κ, ∀ b ∈ unit_approximation_set D p 3, shift_le_x (⟨y, b, κ * F⟩ : triplet_structure e) a x' κ := fun _ _ k => relation_forward_direction admissible_from_relation eq_refl_idempotent_eigenvalue_bounds k o'
  have fx : ∀ r, (x' r : ℂ) = e.v.σ (x' r) := fun r => (sub_eq_zero.1 (e.v.ν.nonpos_iff.1 (ge_of_tendsto'
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (poly_q_is (e := e.toLoc))) fun n => by
      induction n generalizing r with
      | zero => exact v_invariant_under_proj (e := e.toLoc) (⟨_, (e.valuation_power_set_bound _).2 ((e.v.fr _).1.trans_le (v_invariant_under_proj (x' r)))⟩ - x' r)
      | succ n ih =>
        obtain ⟨r₀, w, hw⟩ := den r
        have : (x' r : ℂ) = p * x' w + x r₀ := by
          rw [eq_add_of_sub_eq hw, map_add, map_mul, map_natCast, show x' (j r₀) = _ from DFunLike.congr_fun xj r₀]; rfl
        rw [this, map_add, map_mul, map_natCast, (hk _ (hx _).2).1, add_sub_add_right_eq_sub, ← mul_sub, map_mul, e.v.hp.2, pow_succ']
        exact mul_le_mul_of_nonneg_left (ih w) (by positivity)))).symm
  have matrix_right_inverse := modular_set_mul_closed one_in_modular_set h_gamma_lt
  have h_main_hypothesis_8 : κ = κ.map e.v.σ := by
    obtain ⟨-, -, -, -, -, -, -, y', u, u', F', mk, li, w⟩ := id c1
    obtain ⟨F'', w'⟩ := eq_exists_left (P := (⟨y, 1 * γ, κ.map e.v.σ * F⟩ : triplet_structure e)) (eq_component_extraction w :)
    exact (E.unique_representation_of_bounded_integer_structure (unique_representation_of_bounded_integer_structure (coefficient_with_base κ _ matrix_right_inverse) ((matrix_conjugate _ _ _ c1).1 ⟨a, x', x', κ, coefficient_with_base κ 1 one_in_modular_set, coefficient_with_base _ _ matrix_right_inverse, fx, y', u, u', F'', mk, li, w'⟩))
      (coefficient_with_base _ _ matrix_right_inverse) bounded_integer_matrix_independent_structure.identity_2).2
  obtain ⟨w, i, G', rfl, -, h_remainder_12⟩ := E.admissibility_local_extension complement_wrt_subalgebra_sup one_mem_units (by rw [from_membership]; exact coefficient_with_base κ 1 one_in_modular_set)
  rw [from_membership] at h_remainder_12
  generalize h * matrix_to_complex e i = h' at h_remainder_12
  obtain rfl := (E.unique_representation_of_bounded_integer_structure (coefficient_with_base κ 1 one_in_modular_set) h_remainder_12.2.1 bounded_integer_matrix_independent_structure.identity_2).2
  have hσ : sc_from_ack e h' = h' := map_injective_matrix ((Matrix.ext fun i j => e.hK.1 _).trans h_main_hypothesis_8.symm)
  obtain ⟨_, rho_commutes_with_smul, monic_polynomial_eval⟩ := E.G
  obtain ⟨t, ht⟩ := (rho_commutes_with_smul.two (map_natCast e.ι _ ▸ monic_polynomial_eval.map e.ι)).exists_right_inv
  replace ht : 2 * t.1 = 1 := congrArg Subtype.val ht
  have h2 : IsUnit (2 : ↥(e.w.V.toSubring ⊓ k.toSubring)) := .of_mul_eq_one ⟨t, t.2,
    eq_inv_of_mul_eq_one_right ht ▸ (inv_mem (ofNat_mem k 2) : 2⁻¹ ∈ k)⟩ (Subtype.ext ht)
  obtain ⟨q, q0, rfl⟩ := (algebraic_group_decomposition.G_map_subring_top _ h2 ⊤).ge q_bracket_bound
  obtain ⟨q', ev_negation_identity, four_arg_typed_product⟩ : ∃ q' ∈ algebraic_group_decomposition.G e.H ⊤ (⊤ : Subring e.W), (Subring.subtype _).mapMatrix q = matrix_map_K_to_C e (matrix_to_complex e q') :=
    ⟨_, algebraic_group_decomposition.map_matrix_preserves_group (((e.w.V.toSubring ⊓ k.toSubring).subtype.codRestrict e.K fun z => (e.hK.2 _).2 fun ε p => ((hk _ z.2.2).2 ε p).elim fun r u =>
      ⟨r, SubfieldClass.ratCast_mem _ r, u⟩).codRestrict e.W fun z => z.2.1) h2 q0, rfl⟩
  have h_surj_map : sc_from_ack e (matrix_to_complex e q') = matrix_to_complex e q' := map_injective_matrix (Matrix.ext fun i j => (e.hK.1 _).trans (by
    have := (hk _ (q i j).2.2).1
    rwa [show (q i j).1 = _ from congrFun₂ four_arg_typed_product i j] at this))
  rw [four_arg_typed_product] at pm_identity ⊢
  obtain ⟨a1, a2, a3⟩ := E.gamma_in_level3_implies_L_property (.id _) ev_negation_identity
  have d := fun {g} (m : g ∈ algebraic_group_decomposition.G e.H ⊤ (⊤ : Subring e.K)) => bounded_det_F (E.gamma_in_level3_implies_L_property e.W.subtype m).1
  have g1 := mul_mem (a3 e.W.subtype) (E.gamma_in_level3_implies_L_property e.W.subtype h_remainder_12.1).2.1
  have G_set_map_sigma_closed : sc_from_ack e (matrix_to_complex e q' * h'⁻¹) = matrix_to_complex e q' * h'⁻¹ := by
    rw [map_mul, h_surj_map, show sc_from_ack e h'⁻¹ = (sc_from_ack e h')⁻¹ from inv_map_ring_hom (d h_remainder_12.1) _, hσ]
  have mk' := fr _ _ _ h_remainder_12.mk _ g1
  have c2 := (matrix_conjugate _ _ (triplet_structure.mk y 1 F) c1).2 (matrix_to_complex e q' * h'⁻¹)
  rw [show (matrix_to_complex e q' * h'⁻¹).map e.σ = _ from G_set_map_sigma_closed] at mk' c2
  rw [nonsing_inv_mul_cancel_right _ _ (d h_remainder_12.1)] at mk'
  have perm_cond_apply : matrix_map_K_to_C e (matrix_to_complex e q') * F = matrix_map_K_to_C e (matrix_to_complex e q' * h'⁻¹) * (matrix_map_K_to_C e h' * F) := by
    rw [← Matrix.mul_assoc, ← map_mul, nonsing_inv_mul_cancel_right _ _ (d h_remainder_12.1)]
  have f1 : strict_weight_vanishing e.H e.μ q' := fun i j l => Subtype.ext (Subtype.ext (pm_identity i j l))
  rw [perm_cond_apply]
  refine ⟨_, rfl, ⟨_, E.eqv_scaling.2 ⟨q', ev_negation_identity, rfl⟩, a1.1.1.map (matrix_to_complex e), quotient_ker_map_first f1 _, mk'⟩, show sc_from_ack e _ = _ by
    rw [map_mul, map_mul, show sc_from_ack e _⁻¹ = (sc_from_ack e _)⁻¹ from inv_map_ring_hom (d g1) _, G_set_map_sigma_closed, show sc_from_ack e b = b from tower_height_bound], h_gamma_lt, c2, ?_⟩
  obtain ⟨_, _, _, m''⟩ := E.complement_wrt_subalgebra_sup mk'
  obtain ⟨l, l1, choice_q_H_pi_bound⟩ := E.holds_for_small_eta m''
  have h_kernel_induced := (E.K ⊤).h_mu_property _ _ E.p_in_weight_set.2 (Ideal.mem_span_singleton_self _)
  have s1 := h_kernel_induced.commute_with_element (p := p) (product_inverse_in_S f1 (bounded_det_F a1))
  have s2 : matrix_to_complex e (coprimality_of_Z_up p e.H e.μ q'⁻¹) * e.H.nat_poly_bound_growth_bound_predicates e.μ e.ϖ = e.H.nat_poly_bound_growth_bound_predicates e.μ e.ϖ * matrix_to_complex e q'⁻¹ := regular_scalar_cancellation element_p_is_regular (by
    have := congrArg (matrix_to_complex e) s1
    rw [map_mul, map_mul, show matrix_to_complex e (weight_condition_commute_frobenius p e.H e.μ e.W) = _ from map_weight_support_and_adic_conditions_4 _] at this
    obtain ⟨d1, d2⟩ := adjoint_mul_scalar (power_bounds e.toapprox_condition_A) e.hϖ
    rw [← smul_one_mul, ← d1, mul_assoc, ← mul_assoc (weight_condition_commute_frobenius _ _ _ _), ← this, mul_assoc, d2, ← mul_assoc, mul_smul_one])
  have nat_poly_bound_growth_bound_predicates : e.H.nat_poly_bound_growth_bound_predicates e.μ e.ϖ ∈ algebraic_group_decomposition.G e.H ⊤ ⊤ := algebraic_group_decomposition.torus_in_group_G (algebraic_group_decomposition.unit_action_in_T _ trivial trivial)
  have cancellation_mod_three := E.hensel_lemma_style (h_kernel_induced.regular_p_transfer_right_factor E.p_in_weight_set.1 (action_inverse_id a1) s1) ((E.gamma_in_level3_implies_L_property e.W.subtype (by
    rw [← mul_nonsing_inv_cancel_right _ (matrix_to_complex e _) (d nat_poly_bound_growth_bound_predicates), s2]
    exact mul_mem (mul_mem nat_poly_bound_growth_bound_predicates ((E.gamma_in_level3_implies_L_property (.id _) a2).2.2 _)) (E.gamma_in_level3_implies_L_property e.W.subtype nat_poly_bound_growth_bound_predicates).2.1)).2.2 _)
  refine ⟨_, E.eqv_scaling.2 ⟨_, mul_mem ev_negation_identity (mul_mem l1 cancellation_mod_three), rfl⟩, ?_⟩
  rw [map_mul, map_mul, mul_assoc (matrix_to_complex e q') (_ * _), mul_assoc (matrix_to_complex e l), s2, ← mul_assoc (matrix_to_complex e l), ← choice_q_H_pi_bound, h_surj_map, mul_assoc _ (matrix_to_complex e q'),
    ← map_mul, mul_nonsing_inv _ (bounded_det_F a1), map_one, mul_one, mul_nonsing_inv_cancel_left _ _ (d (a3 _))]

theorem main_result_from_four_hypotheses (ty : existence_uniqueness_of_solutions) (nat : intertwiner_compatibility) (gl_int_to_matrix_R : parametric_solver_property) (property_N : algebraic_group_decomposition.structural_axioms) : comprehensive_global_field_bound_implication := by
  intro S fib _ leaf_2 _ fb red coherence_axiom_holds property_one_from_group_and_function opaque_lie_decomposition_result uniform_existence_from_semisimple_squarefree_root galois_stability_of_solution_set_power_series_solution_and_eigenvalue hgt galois_image_membership gcd_in_span_bound D ite_choice eventually_bounded_equiv g ζ z
  obtain ⟨c1, -, h1⟩ := eval_poly_mv_at ty nat gl_int_to_matrix_R fb property_N leaf_2 red D _ g ite_choice
  obtain ⟨linear_bound_coefficient, -, h5⟩ := coherence_axiom_holds D _ g ite_choice
  obtain ⟨main_result_final, -, reduction_coordinate_height_dichotomy⟩ := property_one_from_group_and_function D _ g ite_choice
  obtain ⟨c2, h2⟩ := hgt D g ite_choice (opaque_lie_decomposition_result D ite_choice eventually_bounded_equiv)
  obtain ⟨abs_le_one_cases, m, h3⟩ := galois_image_membership g.toapprox_condition_A
  have shifted_finsupp_construction := g.eq_on_X_from_aeq.2.2.2
  have := shifted_finsupp_construction.fin.2.1
  choose n c r combined_gauge_map h0 using fun a : matrix_degree_bounded.tale_data_structure (S.C D) g.s g.K₁ g.N₀ => gen fib a z
  choose main_result_step_three h4 using gcd_in_span_bound
  obtain ⟨c₀, hc⟩ := (shifted_finsupp_construction.fin.1.image fun a => ((c a + c2 + 2) * (abs_le_one_cases + 1) + 1) * main_result_step_three (Fintype.card (Option (Fin (n a)) ⊕ Fin m)) +
    ((c1 + linear_bound_coefficient + main_result_final).factorial + 0) + 1 + abs_le_one_cases * c a).bddAbove
  refine ⟨c₀, fun y k η U t B i ho ge de monomial_eval_polynomial_representation_degree => ?_⟩
  obtain ⟨a, admissible_from_relation, x, F, o⟩ := shifted_finsupp_construction.gen y i.1
  replace hc := hc ⟨a, admissible_from_relation, rfl⟩
  obtain ⟨k', bound_iterated, k_leq_R_bound, card_le_two_pow_T, block_matrix_assembly⟩ := h0 a x y F k η o i ho
  obtain ⟨L, l1, choice_q_H_pi_bound⟩ := h2 a admissible_from_relation x y F k η U t B o i ho ge de monomial_eval_polynomial_representation_degree
  obtain ⟨q, q_bracket_bound, pm_identity, Λ, -, q0, ev_negation_identity⟩ := uniform_existence_from_semisimple_squarefree_root D g.toapprox_condition_A F y (frame_at_zero_iff.2 ⟨i.1, (a.fr _ _ _ o).2.1⟩) U t ge
  obtain ⟨_, -, parameterized_level_map⟩ := g.hH.1.parameterized_level_map
  have γ := (parameterized_level_map _ le_rfl ℂ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)).isUnit).1
  have eta_pos := ho.1
  obtain ⟨T, hT⟩ : ∃ T : ℝ, Module.finrank ℚ k + η + B + 2 = T := ⟨_, rfl⟩
  have d0 := fun n : ℕ => n.cast_nonneg (α := ℝ)
  obtain ⟨t1, t2, sum_bounded_by_next_growth⟩ : 2 ≤ T ∧ (Module.finrank ℚ k : ℝ) ≤ T ^ 1 ∧ η + 1 ≤ T ^ 1 := by
    have := d0 B; have := d0 (Module.finrank ℚ k); rw [pow_one]; refine ⟨?_, ?_, ?_⟩ <;> linarith
  rw [hT] at l1 ⊢
  have opaque_implication_3 := t1.trans_eq (pow_one T).symm
  have e1 : (Module.finrank ℚ k' : ℝ) ≤ T ^ (c a + 1) := (by exact_mod_cast card_le_two_pow_T : _ ≤ (c a : ℝ) * _).trans (scalar_mul_le_power_sum t1 (d0 _) t2)
  obtain ⟨k₂, b, h_card_bound_17, s2_computable, avg_point_eq, delta_prime, q', four_arg_typed_product, field_extension_rational_function_closure, pointwise_has_witness⟩ := h3 k' (T ^ (c a + c2 + 1)) L Λ q q_bracket_bound k_leq_R_bound (exists_shifted t1 opaque_implication_3 (by omega))
    (fun l i j => bounded_rational_scaling.le (l1 l i j) (exists_shifted t1 le_rfl (by omega))) (fun σ u z v => (choice_q_H_pi_bound _).1 (galois_stability_of_solution_set_power_series_solution_and_eigenvalue D g ite_choice a admissible_from_relation x y F U t σ o ge
      (combined_gauge_map a ((σ.toRingHom.comp x).eqLocus x) fun i => u _ (block_matrix_assembly (some i)).1) z ((choice_q_H_pi_bound z).2 v))) pm_identity fun z => by
      rw [← choice_q_H_pi_bound, ← ev_negation_identity]
      exact exists_congr fun w => and_congr_right fun _ => by
        exact (mulVec_mulVec w q F).symm.congr_left.trans (mulVec_injective_iff_isUnit.2 (γ.G_is_in_domain q_bracket_bound).1).eq_iff
  have e2 : (Module.finrank ℚ k₂ : ℝ) ≤ T ^ (abs_le_one_cases + (c a + 1)) := (by exact_mod_cast avg_point_eq : _ ≤ (abs_le_one_cases : ℝ) * _).trans (scalar_mul_le_power_sum t1 (d0 _) e1)
  let b₀ : Option (Fin (n a)) ⊕ Fin m → ℂ := Sum.elim (fun i => i.elim ζ (x ∘ r a)) b
  have hb : ∀ i, b₀ i ∈ k₂ ∧ bounded_rational_scaling (T ^ ((c a + c2 + 2) * (abs_le_one_cases + 1))) (b₀ i) := Sum.forall.2
    ⟨fun i => ⟨h_card_bound_17 (block_matrix_assembly i).1, bounded_rational_scaling.le (block_matrix_assembly i).2 (exists_shifted t1 (scalar_mul_le_power_sum t1 (by linarith) sum_bounded_by_next_growth) (by nlinarith))⟩, fun i => ⟨(delta_prime i).1, bounded_rational_scaling.le (delta_prime i).2
      (exists_shifted t1 (intertwining_pow (by positivity) (pad_prefix t1 (exists_shifted t1 e1 (by omega)) le_rfl)) (Nat.mul_le_mul_left _ abs_le_one_cases.le_succ))⟩⟩
  obtain ⟨r₀, product_sum_eval, height_zero_real, r1, r2, minimum_exponential_sum_implies_zero_derivative⟩ := h4 _ k₂ _ (b₀ ∘ (Fintype.equivFin _).symm) s2_computable (exists_shifted t1 opaque_implication_3 (Nat.succ_le_of_lt (by positivity)))
    fun i => hb _
  have mem := fun i => IntermediateField.subset_adjoin ℚ _ (((Fintype.equivFin _).symm.surjective.range_comp b₀).ge ⟨i, rfl⟩)
  have f_i_nonzero := (c1 + linear_bound_coefficient + main_result_final).factorial_pos
  refine ⟨r₀ * _, _, product_sum_eval, mul_pos height_zero_real f_i_nonzero, mem (.inl none), ?_, ((IntermediateField.finrank_le_of_le_right (sup_le (bound_iterated.trans h_card_bound_17)
    (IntermediateField.adjoin_le_iff.2 (Set.range_subset_iff.2 fun i => (hb _).1)))).trans avg_point_eq).trans ((Nat.mul_le_mul_left _ card_le_two_pow_T).trans
      (mul_assoc abs_le_one_cases _ _ ▸ Nat.mul_le_mul_right _ (le_add_self.trans hc))), fun l u v => (r2 l u v).mul_right _, ?_⟩
  · rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    exact exists_shifted t1 (pad_prefix t1 (exists_shifted t1 (r1.trans (intertwining_pow (by positivity) (pad_prefix t1 (exists_shifted t1 e2 (by nlinarith)) le_rfl))) le_self_add)
      (exists_shifted t1 ((Real.log_le_self (d0 _)).trans ((mul_one _).ge.trans (scalar_mul_le_power_sum t1 one_pos.le (pow_zero T).ge))) le_add_self))
      (le_self_add.trans hc)
  rintro p _ e rfl p_is_nonunit fx
  have l : c1 + linear_bound_coefficient + main_result_final < p := not_le.1 fun u => p_is_nonunit ((hasDerivAt_product_scaled.dvd_factorial.2 u).mul_left _)
  obtain ⟨v1, v2⟩ := minimum_exponential_sum_implies_zero_derivative p e.v fun u => p_is_nonunit (u.mul_right _)
  have matrix_conjugate := reduction_coordinate_height_dichotomy p e rfl (by omega) 1
  simp only [pow_one] at matrix_conjugate
  let A := e.w.V.toSubring ⊓ (IntermediateField.adjoin ℚ (Set.range (b₀ ∘ (Fintype.equivFin _).symm))).toSubring
  have graded_alg_hom_iterated : ∀ i, b₀ i ∈ A := fun i =>
    ⟨(e.valuation_power_set_bound _).2 (by simpa using v1 (Fintype.equivFin _ i)), mem i⟩
  refine (deep_algebraic_existence_result (h1 p e rfl (by omega)) (fun P P' Q' u => ⟨fun v => (((matrix_conjugate P).2 P' u).1 P Q' v).1 eq_refl_idempotent_eigenvalue_bounds, ((matrix_conjugate P).2 P' u).2.2.1⟩)
    (fun P h b u => ((h5 p e rfl (by omega)).2 P h b u).2.2.2.1) admissible_from_relation o _ (fun z u => ⟨fx z u, v2 (fun i => fx _ (mem _)) z u⟩)
    (combined_gauge_map a (A.comap x) fun i => graded_alg_hom_iterated (.inl (some i))) (mem_of_mem_le (Subring.closure_le.2 (Set.range_subset_iff.2 fun i => graded_alg_hom_iterated (.inr i))) four_arg_typed_product)
    field_extension_rational_function_closure).imp_right fun u P b γ' s bs => (u P b γ' s bs).elim fun b' w => ⟨_, b', Λ, w, Set.ext fun w => ?_⟩
  obtain ⟨w, rfl⟩ := mulVec_surjective_iff_isUnit.2 (γ.G_is_in_domain (membership_relaxation four_arg_typed_product)).1 w
  refine Iff.trans (exists_congr fun u => and_congr_right fun _ => ?_) ((choice_q_H_pi_bound w).trans (pointwise_has_witness w).symm)
  exact (mulVec_mulVec u q' F).symm.congr_left.trans (mulVec_injective_iff_isUnit.2 (γ.G_is_in_domain (membership_relaxation four_arg_typed_product)).1).eq_iff

end almost_complex_lattice_automorphic.transfer_data_structure_lie_adjugation_intertwining.data_structure_height_bounds_and_theta_series_approximation
