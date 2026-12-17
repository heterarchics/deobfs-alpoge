import Proofs.matrix_entry_bounds_5
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace theta_series_lie_algebra.pade_approximation_main
open Matrix Complex matrix_quadratic_form_bounds Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem inverse_of_exp_translation (double_poly_map : symplectic_embedding_axioms) (b : is_product_function g r ℚ) (s : neighborhood_structure r ℚ) : (six_zero_instance 1 b s)⁻¹ = six_zero_instance 1 (-b) (-s) := Matrix.inv_eq_right_inv (by
  rw [(((double_poly_map g r).1 ℚ).2.2 1 (one_mem _) b s).2.1, Matrix.one_mul, Matrix.one_mul, add_neg_cancel, add_neg_cancel,
    bilinear_map_equality, map_neg, bracket_self_zero_bounded_integer_lifts_and_rational_submodules, neg_zero, smul_zero, add_zero]
  exact ((double_poly_map g r).1 ℚ).2.1)
theorem conjugation_of_generator (double_poly_map : symplectic_embedding_axioms) (b : is_product_function g r ℚ) {s : neighborhood_structure r ℚ} (hs : s.IsSymm) :
    six_zero_instance 1 b s * central_element g r * (six_zero_instance 1 b s)⁻¹ = submodule_of_sub 1 0 b ((2 : ℚ) • s) := by
  rw [central_element, conjugation_formula_zero_a double_poly_map (one_mem _) b hs]
  simp only [Matrix.mul_zero, zero_add, one_smul, bracket_right_zero, mul_one]
theorem hensel_lemma_holds (choice_q_H_pi_bound : symplectic_action_axiom) (m1 : seminorm_axioms) (ad_J_is_idempotent_cubed : orbit_decomposition_axioms) {T : triplet_structure (g + r)} (hT : T ∈ extended_siegel_domain g r) (b : is_product_function g r ℚ) {s : neighborhood_structure r ℚ}
    (hs : s.IsSymm) : delta_i (mobius_transform_matrix_quadratic_form_bounds (six_zero_instance 1 b s) T) = delta_i T ∧ abs_ev (mobius_transform_matrix_quadratic_form_bounds (six_zero_instance 1 b s) T) = abs_ev T + map_to_real_x b ∧
      at_5 (mobius_transform_matrix_quadratic_form_bounds (six_zero_instance 1 b s) T) = at_5 T + real_cast_bound_at_level (map_to_real_x s + (2 : ℝ)⁻¹ • make_tuple (map_to_real_x b) (abs_ev T)) := by
  obtain ⟨a1, a2, -⟩ := (ad_J_is_idempotent_cubed g r).1 T hT
  have a3 := ((ad_J_is_idempotent_cubed g r).2.1 (delta_i T) hT.2 (abs_ev T) (at_5 T) a2).2.2.2.2 1 (one_mem _) b s hs
  rw [show scaled_y0 _ _ _ = T from a1, ((choice_q_H_pi_bound g).2.2.1 _).1, show toR (1 : matrix_over g ℚ) = 1 from
    Matrix.map_one _ Rat.cast_zero Rat.cast_one, Matrix.one_mul] at a3
  have a_le_t_minus_invR_times_J_with_Q := ((ad_J_is_idempotent_cubed g r).2.1 (delta_i T) hT.2 (abs_ev T + map_to_real_x b) _ (a2.add (((hs.map Rat.cast).add ((bracket_is_symmetric (map_to_real_x b) (abs_ev T) m1).smul
    (2 : ℝ)⁻¹)).map ofReal))).2
  rw [a3]
  exact ⟨a_le_t_minus_invR_times_J_with_Q.1, a_le_t_minus_invR_times_J_with_Q.2.1, a_le_t_minus_invR_times_J_with_Q.2.2.1⟩
theorem symm_transform_preserves_properties (double_poly_map : symplectic_embedding_axioms) (galois_analytic_div : symplectic_action_axioms_theta_series_lie_algebra) {𝔨 𝔩 : Lie (g + r)} {b : is_product_function g r ℚ} {s : neighborhood_structure r ℚ} (hs : s.IsSymm)
    (c : compatible_data (six_zero_instance 1 b s) 𝔨 𝔩) {T : triplet_structure (g + r)} (hT : T ∈ extended_siegel_domain g r) :
    (compatible_tau_lie 𝔩 T → compatible_tau_lie 𝔨 (mobius_transform_matrix_quadratic_form_bounds (six_zero_instance 1 (-b) (-s)) T)) ∧ (good_sequence_properties 𝔩 T → good_sequence_properties 𝔨 (mobius_transform_matrix_quadratic_form_bounds (six_zero_instance 1 (-b) (-s)) T)) :=
  have h := ((galois_analytic_div g r _ (block_matrix_property double_poly_map (one_mem _) (-b) hs.neg)).2.2.2 𝔩 𝔨
    (inverse_of_exp_translation double_poly_map b s ▸ divisibility_symmetry (positive_definite_implies_invertible_det (block_matrix_property double_poly_map (one_mem _) b hs)) c)).2.2 T hT
  ⟨h.1, h.2.1⟩
theorem decompose_symplectic_element_decomposition (double_poly_map : symplectic_embedding_axioms) {γ : multiplicative_submultiplicative (g + r)} (h : fixes_low_vectors γ) : ∃ (γ₀ : multiplicative_submultiplicative g) (b : is_product_function g r ℚ) (s : neighborhood_structure r ℚ),
    omega_is_good γ₀.1 ∈ symplecticGroup (Fin g) ℚ ∧ s.IsSymm ∧ omega_is_good γ.1 = six_zero_instance (omega_is_good γ₀.1) b s := by
  obtain ⟨h1, γ₀, -, -, h2, -⟩ := (double_poly_map g r).2.2.1 γ h
  obtain ⟨γ', h3, b, s, hs, e⟩ := (((double_poly_map g r).1 ℚ).1 _).1 h1
  obtain rfl : omega_is_good γ₀.1 = γ' := by
    rw [← (((double_poly_map g r).1 ℚ).2.2 γ' h3 b s).1, ← e, h2]
    rfl
  exact ⟨γ₀, b, s, h3, hs, e⟩
theorem commutator_symplectic_form_identity (x y : is_product_function g r ℤ) : int_matrix_to_ring_linear_map ℚ (yᵀ * J (Fin g) ℤ * x - xᵀ * J (Fin g) ℤ * y) = make_tuple (conditional_vector_map ℚ x) (conditional_vector_map ℚ y) := by
  rw [map_sub, make_tuple, ← integral_span_base_change ℚ]
  exact congrArg₂ _ ((determinant_mul_bounded_integer_lifts_and_rational_submodules ℚ _ _).trans (congrArg (· * _) (determinant_mul_bounded_integer_lifts_and_rational_submodules ℚ _ _)))
    ((determinant_mul_bounded_integer_lifts_and_rational_submodules ℚ _ _).trans (congrArg (· * _) (determinant_mul_bounded_integer_lifts_and_rational_submodules ℚ _ _)))
theorem commutator_entry_bound {x y : is_product_function g r ℝ} {X Y : ℝ} (h : ∀ i j, |x i j| ≤ X) (h' : ∀ i j, |y i j| ≤ Y) (i j) :
    |make_tuple x y i j| ≤ 2 * (Fintype.card (fin_g_coproduct g) * (Fintype.card (fin_g_coproduct g) * (X * Y))) := by
  have left_kernel_of_one_minus_eps : ∀ i j, |J (Fin g) ℝ i j| ≤ 1 := fun i j => by
    rw [← integral_span_base_change ℝ]
    show |((J (Fin g) ℤ i j : ℤ) : ℝ)| ≤ 1
    exact_mod_cast J_matrix_entry_bound i j
  exact (abs_sub _ _).trans ((add_le_add (real_matrix_product_entry_bound (real_matrix_product_entry_bound (A := yᵀ) (fun i j => h' j i) left_kernel_of_one_minus_eps) h i j)
    (real_matrix_product_entry_bound (real_matrix_product_entry_bound (A := xᵀ) (fun i j => h j i) left_kernel_of_one_minus_eps) h' i j)).trans_eq (by ring))

theorem first (m1 : seminorm_axioms) (double_poly_map : symplectic_embedding_axioms) (galois_division_valuation : complex_conjugation_axioms) (transfer_integral_closure : orbit_stabilizer_axioms) (galois_analytic_div : symplectic_action_axioms_theta_series_lie_algebra) (stabilizer_axioms : stabilizer_classification_axioms) (g r : ℕ) : ∃ f, Poly f ∧
    ∀ (𝔥 𝔪 : Lie (g + r)) T (γ : multiplicative_submultiplicative (g + r)) N, fixes_low_vectors γ → compatible_data (omega_is_good γ.1) 𝔥 𝔪 → bounded_rational_submodule 𝔪.toSubmodule N → good_sequence_properties 𝔥 T →
      ∃ (z : ℤ) (v : is_product_function g r ℤ) (S : neighborhood_structure r ℤ), z ≠ 0 ∧ z.natAbs ≤ f N ∧ submodule_of_sub (z : ℚ) 0 (conditional_vector_map ℚ v) (conditional_vector_map ℚ S) ∈ 𝔥 := by
  obtain ⟨f, pf, hf⟩ := uniform_bound_for_intersection (block_submodule_construction (g := g) (r := r) m1 ⊤ ⊥ ⊤)
  refine ⟨_, (pf.comp (bound_composed_is_poly (fin_g_coproduct (g + r) × fin_g_coproduct (g + r)))).add (.const 1), fun 𝔥 𝔪 T γ N hγ matrix_conjugate hm hA => ?_⟩
  rcases Nat.eq_zero_or_pos r with hr | hr
  · refine ⟨1, 0, 0, one_ne_zero, Nat.le_add_left _ _, ?_⟩
    rw [(tuple_eq_iff _ 0 _ 0 (conditional_vector_map ℚ 0) 0 (conditional_vector_map ℚ 0) 0 m1).2 ⟨.inl hr, rfl, (int_matrix_to_ring_linear_map ℚ).map_zero, (int_matrix_to_ring_linear_map ℚ).map_zero⟩, mk_zero_x m1]
    exact 𝔥.zero_mem
  obtain ⟨γ₀, b, s, h0, hs, e⟩ := decompose_symplectic_element_decomposition double_poly_map hγ
  obtain ⟨⟨v₀, s₀, h1, h2⟩, -⟩ := stabilizer_axioms g r T hA.1
  have q_bracket_bound := block_matrix_property double_poly_map (one_mem _) v₀ h1
  obtain ⟨𝔨, c1⟩ := lie_correspondence_total (positive_definite_implies_invertible_det q_bracket_bound) 𝔥
  obtain ⟨v, S, h3, -⟩ := conjugate_sandwich_eq_id m1 double_poly_map (one_mem _) v₀ h1 hA.2.1 c1 (((transfer_integral_closure g r).2.2 _ ((galois_division_valuation g r T hA.1).2.2.2 _ q_bracket_bound).1).2.1 𝔨
    ((((galois_analytic_div g r _ q_bracket_bound).2.2.2 _ _ c1).2.2 T hA.1).2.1 hA).2.2 h2)
  rw [Matrix.mul_zero, Matrix.zero_mul, matrix_conjugate, e, conjugation_formula_zero_a double_poly_map h0 b hs] at h3
  by_contra hn
  have h4 := push (hf _ _ (rational_submodule_has_bounded_dual hm)) (entryLinearMap ℚ ℚ (g_inverse_lipschitz g r (.inr (.inr ⟨0, hr⟩))) (g_inverse_lipschitz g r (.inr (.inr ⟨0, hr⟩))))
    (s := {0}) (fun B hB hB' => by
      obtain ⟨t, -, _, rfl, v', -, S', e1⟩ := (mem_affine_group_iff_exists_triple m1).1 hB'.2
      obtain ⟨v, S, bound_iterated, k_leq_R_bound, -⟩ := conjugate_sandwich_eq_id m1 double_poly_map h0 b hs hA.2.1 (e ▸ matrix_conjugate) (e1.symm ▸ hB'.1 :)
      rw [Matrix.mul_zero, Matrix.zero_mul] at bound_iterated k_leq_R_bound
      rw [← e, e1, norm_inv_unit, omega_is_good, omega_is_good, ← determinant_mul_bounded_integer_lifts_and_rational_submodules, ← determinant_mul_bounded_integer_lifts_and_rational_submodules] at k_leq_R_bound
      have t1 := (diagonal_entry_of_block_matrix t 0 v' S' ⟨0, hr⟩).symm.trans (congrFun (congrFun e1 _) _)
      by_contra h5
      refine hn ⟨_, modular_pair_from_lifted_values ℤ (γ⁻¹.1 * B * γ.1), right_block_submatrix ℤ (γ⁻¹.1 * B * γ.1), fun h => h5 (Int.cast_eq_zero.2 h),
        Nat.le_succ_of_le (Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (hB _ _))), ?_⟩
      rw [t1, (top_right_block_of_block_matrix t 0 v S).symm.trans (congrArg (modular_pair_from_lifted_values ℚ) k_leq_R_bound), (bottom_right_block_of_block_matrix t 0 v S).symm.trans (congrArg (right_block_submatrix ℚ) k_leq_R_bound)] at bound_iterated
      exact bound_iterated) _ ⟨h3, (mem_affine_group_iff_exists_triple m1).2 ⟨_, trivial, 0, rfl, _, trivial, _, rfl⟩⟩
  rw [Submodule.span_zero_singleton] at h4
  exact one_ne_zero ((diagonal_entry_of_block_matrix _ _ _ _ _).symm.trans h4)

theorem lie_decomposition_existence {𝔩 : Lie (g + r)} {N : ℕ} (choice_q_H_pi_bound : symplectic_action_axiom) (h : spectral_gap_data 𝔩 N) :
    ∃ γ 𝔪, fixes_low_vectors γ ∧ compatible_data (omega_is_good γ.1) 𝔩 𝔪 ∧ bounded_rational_submodule 𝔪.toSubmodule N := by
  obtain ⟨γ, h1, h2⟩ := h
  have hu := SymplecticGroup.symplectic_det ((choice_q_H_pi_bound _).2.1 γ).1
  obtain ⟨𝔪, c⟩ := lie_correspondence_total hu 𝔩
  refine ⟨γ, 𝔪, h1, c, fun A hA => ?_⟩
  rw [← conjugation_involutive_bounded_integer_lifts_and_rational_submodules hu A] at hA ⊢
  refine Submodule.span_le (p := (Submodule.span ℚ _).comap (intersection_of_conjugated_subalgebras (omega_is_good γ.1))) |>.2 ?_ (h2 ((c _).2 hA))
  rintro A ⟨a1, B, a2, a3⟩
  exact Submodule.subset_span ⟨(c _).1 a1, B, a2, a3.trans (congrArg _ (norm_inv_unit γ).symm)⟩

theorem block_diag (l1 : inverse_sq_list) (choice_q_H_pi_bound : symplectic_action_axiom) (le_H_plus_one_times_pi : gram_matrix_determinant) (s1 : zero_block_matrix) (cancellation_mod_three : sl2_triple_structure_matrix_determinant_diophantine_approximation) (existence_bound_nat_param : group_element_matrix_bound) (iterated_ack_right_bound : ring_hom_row_transfer) (m1 : seminorm_axioms) (double_poly_map : symplectic_embedding_axioms) (ad_J_is_idempotent_cubed : orbit_decomposition_axioms)
    (galois_division_valuation : complex_conjugation_axioms) (transfer_integral_closure : orbit_stabilizer_axioms) (galois_analytic_div : symplectic_action_axioms_theta_series_lie_algebra) (stabilizer_axioms : stabilizer_classification_axioms) : special_set_def := by
  intro g r c hc
  obtain ⟨partial_sum_mul_element, pp, hp⟩ := rho_decomposition_unique l1 choice_q_H_pi_bound le_H_plus_one_times_pi s1 cancellation_mod_three existence_bound_nat_param iterated_ack_right_bound m1 double_poly_map stabilizer_axioms g r hc
  obtain ⟨f1, eval_composition_with_selector, hf1⟩ := first m1 double_poly_map galois_division_valuation transfer_integral_closure galois_analytic_div stabilizer_axioms g r
  obtain ⟨𝔭, hp1, hp2⟩ := (transfer_integral_closure g r).2.1
  obtain ⟨fn, sum_of_coefficients, hn⟩ := exists_polynomial_normalizer_bound (fin_g_coproduct (g + r))
  obtain ⟨proper_subgroup_existence, pi, hi⟩ := uniform_bound_for_intersection 𝔭.toSubmodule
  have P0 := Poly.identity_is_polynomial_growth.add (pi.comp sum_of_coefficients)
  have poly_q := (Poly.const (Fintype.card (fin_g_coproduct g × Fin r))).mul ((bound_composed_is_poly (fin_g_coproduct g × Fin r)).comp (pp.comp P0))
  have lie_adjoint_and_bilinear_forms := (Poly.const (Fintype.card (Fin r × Fin r))).mul ((bound_composed_is_poly (Fin r × Fin r)).comp (pp.comp P0))
  have n0 := Poly.const (Fintype.card (fin_g_coproduct g))
  obtain ⟨e, he⟩ := (((Poly.const 2).mul ((eval_composition_with_selector.comp P0).pow 2)).mul ((((Poly.const 1).add poly_q).add lie_adjoint_and_bilinear_forms).add
    (n0.mul (n0.mul (((Poly.const 1).add poly_q).mul poly_q))))).add pp
  refine ⟨e, fun 𝔩 T N hT hN hS => ?_⟩
  replace he := he N
  beta_reduce at he
  obtain ⟨γ, 𝔪, hγ, matrix_conjugate, hm⟩ := lie_decomposition_existence choice_q_H_pi_bound hS
  have h_ne := ((double_poly_map g r).2.2.1 γ hγ).1
  obtain ⟨γ₀, b₀, s₀, h0, hs₀, eγ⟩ := decompose_symplectic_element_decomposition double_poly_map hγ
  have par : ∀ (𝔨 𝔥 𝔫 : Lie (g + r)) b s M, s.IsSymm → compatible_data (six_zero_instance 1 b s) 𝔨 𝔥 → compatible_data (omega_is_good γ.1) 𝔥 𝔫 → bounded_rational_submodule 𝔫.toSubmodule M →
      compatible_tau_lie 𝔥 T → central_element g r ∈ 𝔨.normalizer → _ := fun 𝔨 𝔥 𝔫 b s M hs c1 c2 h1 h2 h3 =>
    hp 𝔨 𝔫 _ γ₀ _ _ M ((hs₀.add hs).add ((bracket_is_symmetric b₀ (omega_is_good γ₀.1 * b) m1).smul (2 : ℚ)⁻¹)) (by
      have := lie_correspondence_transitive c1 c2
      rwa [eγ, (((double_poly_map g r).1 ℚ).2.2 _ h0 b₀ s₀).2.1, Matrix.mul_one] at this) h1 ((symm_transform_preserves_properties double_poly_map galois_analytic_div hs c1 hT.1).1 h2)
      ((hensel_lemma_holds choice_q_H_pi_bound m1 ad_J_is_idempotent_cubed hT.1 (-b) hs.neg).1.symm ▸ hT.2.1) h3
  obtain ⟨𝔥, 𝔫, c2, g1, g2, eta2_over_eta3_cubed, analytic_zeta_polynomial_dependence_result⟩ : ∃ 𝔥 𝔫, compatible_data (omega_is_good γ.1) 𝔥 𝔫 ∧ bounded_rational_submodule 𝔫.toSubmodule (N + proper_subgroup_existence (fn N)) ∧ good_sequence_properties 𝔥 T ∧
      𝔥 ≤ 𝔩.normalizer ∧ (good_sequence_properties 𝔩 T → 𝔥 ≤ 𝔩) := by
    by_cases hA : good_sequence_properties 𝔩 T
    · exact ⟨𝔩, 𝔪, matrix_conjugate, bound_matrix_monotone hm (Nat.le_add_right _ _), hA, 𝔩.le_normalizer, fun _ => le_rfl⟩
    obtain ⟨a1, a2, -, a_le_t_minus_invR_times_J_with_Q, -⟩ := (transfer_integral_closure g r).2.2 T hT.1
    refine ⟨𝔩.normalizer ⊓ 𝔭, 𝔪.normalizer ⊓ 𝔭, fun A => and_congr (normalizer_interaction (positive_definite_implies_invertible_det h_ne) matrix_conjugate A) ?_,
      bound_matrix_monotone (hi _ _ (hn 𝔪 N hm)) (Nat.le_add_left _ _), ⟨hT.1, fun A h => (hp1 A).1 h.2, Submodule.span_mono
        (Set.image_mono (le_inf ((a_le_t_minus_invR_times_J_with_Q 𝔩 hN.2.1).1 hN) (a2 _ (hp2 T hT.1).1.2.2) :)) a1.2.2⟩, inf_le_left,
      fun h => absurd h hA⟩
    obtain ⟨𝔨, abs_le_one_cases⟩ := lie_correspondence_total (positive_definite_implies_invertible_det h_ne) 𝔭
    obtain ⟨h_finite_sub, main_result_step_three⟩ := exists_equivariant_conjugate (positive_definite_implies_invertible_det h_ne) 𝔭
    exact ⟨fun h => (hp1 _).2 (((((galois_analytic_div g r _ h_ne).2.2.2 _ _ abs_le_one_cases).2.2 T hT.1).2.1 (hp2 T hT.1).1).2.1 _ ((abs_le_one_cases A).1 h)),
      fun h => (hp1 _).2 (((((galois_analytic_div g r _ (galois_analytic_div g r _ h_ne).1).2.2.2 _ _ (divisibility_symmetry (positive_definite_implies_invertible_det h_ne) main_result_step_three)).2.2 T hT.1).2.1
        (hp2 T hT.1).1).2.1 _ ((main_result_step_three A).2 h))⟩
  obtain ⟨z, v, S, z0, integer_matrix_one, total_scale⟩ := hf1 𝔥 𝔫 T γ _ hγ c2 g1 g2
  have power_p_minus_one_in_closure : (z : ℚ) ≠ 0 := Int.cast_ne_zero.2 z0
  obtain ⟨v0, ev⟩ : ∃ v0, v0 = (z : ℚ)⁻¹ • conditional_vector_map ℚ v := ⟨_, rfl⟩
  obtain ⟨s0, twisted_eval_hom⟩ : ∃ s0, s0 = (2 : ℚ)⁻¹ • (z : ℚ)⁻¹ • conditional_vector_map ℚ S := ⟨_, rfl⟩
  have hs0 : s0.IsSymm := twisted_eval_hom ▸ ((exists_decomposition_symm m1 (g2.2.1 _ total_scale)).2.smul _).smul _
  obtain ⟨𝔨, c1⟩ := exists_equivariant_conjugate (positive_definite_implies_invertible_det (block_matrix_property double_poly_map (one_mem _) v0 hs0)) 𝔥
  have w_of_EE_identity : central_element g r ∈ 𝔨 := by
    have := 𝔥.smul_mem (z : ℚ)⁻¹ total_scale
    rw [tuple_smul _ _ _ _ _ m1, inv_mul_cancel₀ power_p_minus_one_in_closure, smul_zero] at this
    rwa [c1, conjugation_of_generator double_poly_map v0 hs0, ev, twisted_eval_hom, smul_inv_smul₀ two_ne_zero]
  have A1 := (symm_transform_preserves_properties double_poly_map galois_analytic_div hs0 c1 hT.1).2 g2
  obtain ⟨-, a2, a3, -⟩ := stabilizer_axioms g r _ A1.1
  obtain ⟨t1, -, sum_bounded_by_next_growth, -⟩ := a3 𝔨 A1.2.1 (𝔨.le_normalizer w_of_EE_identity)
  obtain ⟨-, u1, double_submodule_via_product⟩ := (a2 _ _ _ t1).1.1 (sum_bounded_by_next_growth w_of_EE_identity ▸ A1 :)
  obtain ⟨-, root_property_holds, R_valuation_height_diophantine_approximation⟩ := par 𝔨 𝔥 𝔫 v0 s0 _ hs0 c1 c2 g1 ((((transfer_integral_closure g r).2.2 T hT.1).2.2.1 𝔥 g2).1) (𝔨.le_normalizer w_of_EE_identity)
  rw [(hensel_lemma_holds choice_q_H_pi_bound m1 ad_J_is_idempotent_cubed hT.1 _ hs0.neg).2.1] at u1
  rw [(hensel_lemma_holds choice_q_H_pi_bound m1 ad_J_is_idempotent_cubed hT.1 _ hs0.neg).2.2] at double_submodule_via_product
  obtain ⟨b, bound_iterated, k_leq_R_bound⟩ := quantize_step root_property_holds u1
  obtain ⟨d, finset_product_norm_ratio⟩ : ∃ d, abs_ev T = q_to_real_matrix_map v0 + q_to_real_matrix_map (conditional_vector_map ℚ b) + d := ⟨abs_ev T - _, (add_sub_cancel _ _).symm⟩
  have d1 : abs_ev T + map_to_real_x (-v0) - q_to_real_matrix_map (conditional_vector_map ℚ b) = d := by rw [finset_product_norm_ratio, rat_matrix_to_real_map_equality, map_neg]; abel
  have d2 : ∀ i j, |d i j| ≤ _ := fun i j => (congrArg abs ((congrFun (congrFun d1 i) j).symm.trans
    (congrArg ((abs_ev T + map_to_real_x (-v0)) i j - ·) (Rat.cast_intCast (b i j))))).trans_le (k_leq_R_bound i j)
  have d3 : (at_5 T).map re - (2 : ℝ)⁻¹ • make_tuple (map_to_real_x (v0 + conditional_vector_map ℚ b)) d - map_to_real_x (s0 + (2 : ℚ)⁻¹ • make_tuple v0 (conditional_vector_map ℚ b)) ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ (p_ne_two_jet_integral_uniqueness 𝔨) := by
    refine Set.mem_of_eq_of_mem ?_ (Submodule.sub_mem _ (complex_scalar_real_part_in_span double_submodule_via_product 1) (Submodule.smul_mem _ (2 : ℝ)⁻¹
      (pair_op_preserves_span_extension t1.2.2.2 _ (scalar_mult_mem_closure bound_iterated) d (d1 ▸ Submodule.sub_mem _ u1 (scalar_mult_mem_closure bound_iterated)))))
    rw [one_smul, show ∀ y : neighborhood_structure r ℝ, (at_5 T + real_cast_bound_at_level y).map re = (at_5 T).map re + y from fun _ => rfl, finset_product_norm_ratio]
    simp only [rat_matrix_to_real_map_equality, map_add, map_neg, map_smul_is_smul, rational_cast_commutes, Rat.cast_inv, Rat.cast_ofNat]
    simp only [bilinear_map_equality, map_add, map_neg, LinearMap.add_apply, LinearMap.neg_apply, bracket_self_zero_bounded_integer_lifts_and_rational_submodules]
    module
  obtain ⟨l, matrix_right_inverse, matrix_left_inverse⟩ := quantize_step R_valuation_height_diophantine_approximation d3
  obtain ⟨v1, eval_fst_map⟩ : ∃ v1, v1 = v0 + conditional_vector_map ℚ b := ⟨_, rfl⟩
  obtain ⟨s1, shifted_gaussian_approximation_result_pade_approximation_main⟩ : ∃ s1, s1 = s0 + (2 : ℚ)⁻¹ • make_tuple v0 (conditional_vector_map ℚ b) + conditional_vector_map ℚ l := ⟨_, rfl⟩
  have hs1 : s1.IsSymm := shifted_gaussian_approximation_result_pade_approximation_main ▸ (hs0.add ((bracket_is_symmetric _ _ m1).smul _)).add (t1.2.1 _ matrix_right_inverse)
  have w_of_WEx_identity : six_zero_instance 1 v1 s1 * central_element g r * (six_zero_instance 1 v1 s1)⁻¹ ∈ 𝔥 := by
    have := (c1 _).1 (element_in_set_under_condition m1 w_of_EE_identity bound_iterated (Submodule.smul_mem _ (2 : ℚ) matrix_right_inverse))
    rw [conjugation_formula_zero_a double_poly_map (one_mem _) v0 hs0, Matrix.one_mul] at this
    rw [conjugation_of_generator double_poly_map v1 hs1, eval_fst_map, shifted_gaussian_approximation_result_pade_approximation_main]
    convert this using 2 <;> module
  have q_bracket_bound : ((2 * z.natAbs ^ 2 : ℕ) : ℚ) = 2 * z ^ 2 := by
    push_cast
    rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
  have q0 : 0 < 2 * z.natAbs ^ 2 := by positivity
  obtain ⟨V, inv_apply_2⟩ : ∃ V, int_matrix_to_ring_linear_map ℚ V = ((2 * z.natAbs ^ 2 : ℕ) : ℚ) • v1 := by
    refine ⟨(2 * z) • v + (2 * z ^ 2) • b, ?_⟩
    rw [map_add, map_smul, map_smul, q_bracket_bound, eval_fst_map, ev]
    show _ • conditional_vector_map ℚ v + _ • conditional_vector_map ℚ b = _
    match_scalars <;> field_simp
  obtain ⟨W, is⟩ : ∃ W, int_matrix_to_ring_linear_map ℚ W = ((2 * z.natAbs ^ 2 : ℕ) : ℚ) • s1 := by
    refine ⟨z • S + z • (bᵀ * J (Fin g) ℤ * v - vᵀ * J (Fin g) ℤ * b) + (2 * z ^ 2) • l, ?_⟩
    rw [map_add, map_add, map_smul, map_smul, map_smul, commutator_symplectic_form_identity, q_bracket_bound, shifted_gaussian_approximation_result_pade_approximation_main, twisted_eval_hom, ev, bilinear_map_equality (_ • _), map_smul,
      LinearMap.smul_apply, ← bilinear_map_equality]
    show _ • conditional_vector_map ℚ S + _ + _ • conditional_vector_map ℚ l = _
    match_scalars <;> field_simp
  generalize Fintype.card (fin_g_coproduct g × Fin r) * bound_composed (fin_g_coproduct g × Fin r) (partial_sum_mul_element (N + proper_subgroup_existence (fn N))) = good_point_struct at he d2
  generalize Fintype.card (Fin r × Fin r) * bound_composed (Fin r × Fin r) (partial_sum_mul_element (N + proper_subgroup_existence (fn N))) = M2 at he matrix_left_inverse
  have x1 : ∀ i j, |map_to_real_x v1 i j| ≤ 1 + good_point_struct := fun i j => by
    have : map_to_real_x v1 i j = abs_ev T i j - d i j := by rw [finset_product_norm_ratio, eval_fst_map, rat_matrix_to_real_map_equality, map_add]; simp
    rw [this]
    exact (abs_sub _ _).trans (add_le_add (hT.2.2.1 i j) (d2 i j))
  have c0_prime_bound : ∀ i j, |map_to_real_x s1 i j| ≤ (1 + good_point_struct + M2 + Fintype.card (fin_g_coproduct g) * (Fintype.card (fin_g_coproduct g) * ((1 + good_point_struct) * good_point_struct)) : ℕ) :=
    fun i j => by
    have h1 := abs_le.1 (matrix_left_inverse i j)
    have h2 := abs_le.1 (commutator_entry_bound x1 d2 i j)
    have h3 := abs_le.1 (hT.2.2.2 i j)
    have h4 : map_to_real_x s1 i j = map_to_real_x (s0 + (2 : ℚ)⁻¹ • make_tuple v0 (conditional_vector_map ℚ b)) i j + l i j := by rw [shifted_gaussian_approximation_result_pade_approximation_main]; simp [map_to_real_x]
    simp only [← eval_fst_map, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, map_apply] at h1
    push_cast
    rw [abs_le]
    constructor <;> linarith [good_point_struct.cast_nonneg (α := ℝ)]
  have y0_in_domain_X : ∀ Y ≤ 1 + good_point_struct + M2 + Fintype.card (fin_g_coproduct g) * (Fintype.card (fin_g_coproduct g) * ((1 + good_point_struct) * good_point_struct)),
      2 * z.natAbs ^ 2 * Y ≤ (N + 2) ^ e := fun Y hY =>
    (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left integer_matrix_one 2)) hY).trans ((Nat.le_add_right _ _).trans he)
  have hu := positive_definite_implies_invertible_det (block_matrix_property double_poly_map (one_mem _) v1 hs1)
  obtain ⟨coset_elem, abs_le_one_cases⟩ := exists_equivariant_conjugate hu 𝔩
  have W_cubed_zero := (normalizer_interaction hu abs_le_one_cases _).2 (eta2_over_eta3_cubed w_of_WEx_identity)
  obtain ⟨one_le_y_x, y2, h_zero_set_cover⟩ := par coset_elem 𝔩 𝔪 v1 s1 N hs1 abs_le_one_cases matrix_conjugate hm hN W_cubed_zero
  have def_delta_weighted_term := (Nat.le_add_left _ _).trans he
  have pm_identity := Nat.cast_ne_zero (R := ℚ).2 q0.ne'
  generalize 2 * z.natAbs ^ 2 = q at q0 pm_identity inv_apply_2 is y0_in_domain_X
  have witt_trunc_lift : (int_matrix_to_ring_linear_map ℚ W)ᵀ = int_matrix_to_ring_linear_map ℚ W := by
    rw [is]
    exact hs1.smul _
  refine ⟨q, V, W, coset_elem, q0, (mul_one q).ge.trans (y0_in_domain_X 1 (by omega)), Matrix.ext fun i j => Int.cast_injective (α := ℚ)
      (congrFun (congrFun witt_trunc_lift i) j),
    fun i j => (bounded_ratio_by_degree_k (Y := 1 + good_point_struct) inv_apply_2 (by exact_mod_cast x1) i j).trans (by exact_mod_cast y0_in_domain_X _ (by omega)),
    fun i j => (bounded_ratio_by_degree_k is c0_prime_bound i j).trans (by exact_mod_cast y0_in_domain_X _ le_rfl), ?_, W_cubed_zero, fun h => (abs_le_one_cases _).2 (analytic_zeta_polynomial_dependence_result h w_of_WEx_identity),
    bound_matrix_monotone one_le_y_x def_delta_weighted_term, bound_matrix_monotone y2 def_delta_weighted_term, bound_matrix_monotone h_zero_set_cover def_delta_weighted_term⟩
  rw [← inv_smul_smul₀ pm_identity v1, ← inv_smul_smul₀ pm_identity s1, ← inv_apply_2, ← is] at abs_le_one_cases
  exact abs_le_one_cases

end theta_series_lie_algebra.pade_approximation_main
