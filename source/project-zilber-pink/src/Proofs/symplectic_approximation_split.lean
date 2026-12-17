import Proofs.lie_weight_membership_transfer
import Proofs.special_element_closure

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.transfer_data_structure_lie_adjugation_intertwining.Q
open Matrix almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2 almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.K almost_complex_lattice_automorphic.L Filter Topology
open frobenius_lift_framework (complex_structure_matrix trace_JAJA OpSubgroupStructure map_int_to_rat)
open matrix_degree_bounded (multiplier_structure transpose_2 le_pow_base_bound)
open matrix_entrywise_analytic_complex_structure_analytic_matrices.P (symplectic_family_condition)
variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {p : ℕ}

open MvPolynomial hiding funext in
theorem function_splitting_via_height_and_symmetrization (cn : matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property) (sl : transfer_structure_congruence.SL) (witt_trunc_lift : transcendence_flatness_framework.monic_polynomial_separation) (c2 : F.main_rank_bound) : function_splitting_with_polynomial_annihilator := by
  intro D C k M κ f i _ w m h3 a y q n
  classical
  have b := (C.base M m h3).1
  obtain ⟨k', kappa_injective, w'⟩ := b.full
  obtain ⟨T, t⟩ := (finite_basis_unique_decomposition_holds D 1 M m).1
  have : ∀ z ∈ D.X, ¬ matrix_quadratic_form_bounds.valid_params_probabilistic_independence_bounds (C.θ M z) (C.θ M y) → ∃ P : MvPolynomial _ ℂ, P.IsHomogeneous 1 ∧ eval (C.θ M z) P = 0 ∧
      eval (C.θ M y) P ≠ 0 := fun z c d => by
    obtain ⟨l, e⟩ := Function.ne_iff.1 (b.model.ne z c)
    obtain ⟨j, e'⟩ := Function.ne_iff.1 (show C.θ M y ≠ (C.θ M y l / C.θ M z l) • C.θ M z from fun u =>
      d ⟨_, left_ne_zero_of_smul (u ▸ b.model.ne y q), u⟩)
    exact ⟨.C (C.θ M z l) * X j - .C (C.θ M z j) * X l, ((isHomogeneous_X _ j).C_mul _).sub ((isHomogeneous_X _ l).C_mul _),
      by simp [mul_comm], fun u => e' (by
        simp only [map_sub, map_mul, eval_C, eval_X] at u
        rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff e]
        linear_combination u)⟩
  choose! P p1 p2 two_pow_le_ack_three using this
  obtain ⟨j, g, g1, g2, eta2_over_eta3_cubed⟩ : ∃ j g, D.symplectic_change_of_basis M (k * j) g ∧ g y ≠ 0 ∧ ∀ γ ∈ D.tag_of 3, γ ∉ D.tag_of M → g (multiplicative_action_instance γ y) = 0 := by
    have u := power_of_bounded_function_q_submodule_and_formal_series ((w' _ _).2 ⟨_, IsHomogeneous.prod (T.filter fun β => transpose_2 β y ∈ D.X ∧
      ¬ matrix_quadratic_form_bounds.valid_params_probabilistic_independence_bounds (C.θ M (transpose_2 β y)) (C.θ M y)) (fun β => P (transpose_2 β y)) (fun _ => 1) fun β c => (Finset.mem_filter.1 c).2.elim
        (p1 _), fun _ _ => rfl⟩) k
    refine ⟨_, _, mul_comm _ k ▸ u, pow_ne_zero _ ((map_prod _ _ _).trans_ne (Finset.prod_ne_zero_iff.2 fun β c =>
      (Finset.mem_filter.1 c).2.elim (two_pow_le_ack_three _))), fun γ c d => ?_⟩
    obtain ⟨β, e, δ, e', r⟩ := t _ (unit_for c)
    have v : multiplicative_action_instance γ y = multiplicative_action_instance δ (transpose_2 β y) := by rw [← hom_group_action_equiv, r, hom_composition_action, hom_group_action_equiv]
    have v' : transpose_2 β y = multiplicative_action_instance (δ⁻¹ * γ) y := by rw [matrix_entrywise_analytic_complex_structure_analytic_matrices.P.action_composition_group_action_height_bounds_2, v, ← matrix_entrywise_analytic_complex_structure_analytic_matrices.P.action_composition_group_action_height_bounds_2, inv_mul_cancel, matrix_entrywise_analytic_complex_structure_analytic_matrices.P.gl_rep_one]
    have x := matrix_entrywise_analytic_complex_structure_analytic_matrices.P.group_action_preserves_subset (mem_set_iff_norm_and_coprime.1 (mul_mem (inv_mem (set_antitone_in_M h3 e')) c)).1 q
    have z : transpose_2 β y ∈ D.X ∧ ¬ matrix_quadratic_form_bounds.valid_params_probabilistic_independence_bounds (C.θ M (transpose_2 β y)) (C.θ M y) := v' ▸ ⟨x, fun o => by
      obtain ⟨ε, o, o'⟩ := (b.sep _ x y q).1 o
      exact d ((mul_mem_cancel_left (inv_mem e')).1 ((mul_mem_cancel_left o).1 (almost_complex_lattice_automorphic.galois_descent_framework.special_element_closure_congruence.of_card_le_r c2 (mul_mem (set_antitone_in_M h3 o)
        (mul_mem (inv_mem (set_antitone_in_M h3 e')) c)) q ((matrix_entrywise_analytic_complex_structure_analytic_matrices.P.action_composition_group_action_height_bounds_2 _ _ _).trans o'.symm) ▸ one_mem _)))⟩
    rw [v]
    exact ((u.2 δ e' _ z.1).trans (mul_eq_zero_of_right _ ((congrArg (· ^ k) ((map_prod _ _ _).trans
      (Finset.prod_eq_zero (Finset.mem_filter.2 ⟨e, z⟩) (z.elim (p2 _))))).trans (zero_pow w.1.ne'))))
  have coefficient_true_branch := bound_monotone_in_modulus (coordinate_projection_preserves_bound w i) h3
  have a1 := mul_add k κ j ▸ bounded_fn_mul a (power_of_bounded_function_q_submodule_and_formal_series coefficient_true_branch j)
  have a2 := mul_add k κ j ▸ bounded_fn_mul (power_of_bounded_function_q_submodule_and_formal_series coefficient_true_branch κ) g1
  obtain ⟨S, s1, -⟩ := finite_twist_orbit_existence cn sl m a1
  have n0 := mul_ne_zero (pow_ne_zero κ n) g2
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset (insert 0 (S.image fun F => (F ⟨y, q⟩ - f y * C.θ 3 y i ^ j) /
    (C.θ 3 y i ^ κ * g y)))
  have period_domain_implies_product_expansion : ∀ G, D.symplectic_change_of_basis M (k * (κ + j)) G → (∀ γ ∈ D.tag_of 3, γ ∉ D.tag_of M → e_is_idempotent (k * (κ + j)) (int_vec_to_rat γ) G y ≠ G y) →
      ∃ P : Polynomial (MvPolynomial (Fin (C.r 3)) ℂ), (∀ x ∈ D.X, C.θ 3 x i ≠ 0 →
        P.eval₂ (eval (matrix_quadratic_form_bounds.F.proportional_entries_from (C.θ 3) i x)) (G x / C.θ 3 x i ^ (κ + j)) = 0) ∧
      P.derivative.eval₂ (eval (matrix_quadratic_form_bounds.F.proportional_entries_from (C.θ 3) i y)) (G y / C.θ 3 y i ^ (κ + j)) ≠ 0 := fun G a h => by
    obtain ⟨S, s1, s2, cancellation_mod_three⟩ := finite_twist_orbit_existence cn sl m a
    obtain ⟨P, -, p1, p2, two_pow_le_ack_three⟩ := witt_trunc_lift D 3 k _ _ _ S w cancellation_mod_three
    have e : ∀ x : D.X, C.θ 3 x i ≠ 0 → P.map (eval (matrix_quadratic_form_bounds.F.proportional_entries_from (C.θ 3) i x)) =
        ∏ F ∈ S, (.X - .C (F x / C.θ 3 x i ^ (κ + j))) := fun x u => Polynomial.funext fun Y => by
      refine mul_left_cancel₀ (pow_ne_zero S.card (pow_ne_zero (κ + j) u)) (Eq.trans ?_ ((two_pow_le_ack_three x (C.θ 3 x i ^ (κ + j) * Y)).trans ?_))
      · rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range, Finset.mul_sum, ← p1]
        refine Finset.sum_congr rfl fun l o => ?_
        rw [show eval (C.θ 3 x) (P.coeff l) = _ from (congrArg (eval · _) (funext fun c =>
          (mul_div_cancel₀ _ u).symm)).trans (locally_val_equals_ratio (p2 l) (C.θ 3 x i) (matrix_quadratic_form_bounds.F.proportional_entries_from (C.θ 3) i x)),
          ← pow_sub_mul_pow _ (Finset.mem_range_succ_iff.1 o), pow_mul]
        ring
      · rw [Polynomial.eval_prod, ← Finset.prod_const, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun F _ => by simp [mul_sub, mul_div_cancel₀ _ (pow_ne_zero (κ + j) u)]
    refine ⟨P, fun x o u => by
      rw [← Polynomial.eval_map, e ⟨x, o⟩ u, Polynomial.eval_prod]; exact Finset.prod_eq_zero s2 (by
        rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]; exact sub_self _), ?_⟩
    rw [← Polynomial.eval_map, ← Polynomial.derivative_map, e ⟨y, q⟩ n, ← Finset.mul_prod_erase S _ s2]
    simp only [Polynomial.derivative_mul, Polynomial.derivative_X_sub_C, one_mul, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_prod]
    refine ((congrArg _ (mul_eq_zero_of_left (sub_self _) _)).trans (add_zero _)).trans_ne
      (Finset.prod_ne_zero_iff.2 fun F o u => ?_)
    obtain ⟨γ, c, rfl⟩ := (s1 F).1 (Finset.mem_of_mem_erase o)
    refine h γ c (fun d => Finset.ne_of_mem_erase o (funext fun x => ?_))
      ((div_left_inj' (pow_ne_zero _ n)).1 (sub_eq_zero.1 u).symm)
    show e_is_idempotent _ _ G x = G x
    rw [e_is_idempotent, hom_group_action_equiv, a.2 γ d _ x.2, eq_int_cast_map, mul_div_cancel_left₀ _ (pow_ne_zero _ (eq_int_cast_map γ ▸ (nonvanishing_and_multiplicativity cn (unit_for d) x.2).1))]
  have a3 : ∀ d : ℂ, D.symplectic_change_of_basis M (k * (κ + j)) fun x => d * (f x * C.θ 3 x i ^ j) + c * (C.θ 3 x i ^ κ * g x) := fun d =>
    ⟨(symplectic_family_condition D).add_mem ((symplectic_family_condition D).smul_mem a1.1 d) ((symplectic_family_condition D).smul_mem a2.1 c), fun γ o x u => by
      linear_combination d * a1.2 γ o x u + c * a2.2 γ o x u⟩
  refine ⟨j, fun b x => cond b 1 0 * (f x * C.θ 3 x i ^ j) + c * (C.θ 3 x i ^ κ * g x), fun x _ => by simp, fun b =>
    ⟨a3 _, period_domain_implies_product_expansion _ (a3 _) fun γ o u z => hc ?_⟩⟩
  simp only [e_is_idempotent, hom_group_action_equiv, eta2_over_eta3_cubed γ o u, mul_zero, add_zero] at z
  cases b
  · exact Finset.mem_insert.2 (.inl ((mul_eq_zero.1 (by simpa only [cond, zero_mul, zero_div, zero_add] using z.symm)).resolve_right n0))
  · refine Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨_, (s1 _).2 ⟨γ, o, rfl⟩, (div_eq_iff n0).2 ?_⟩)
    simp only [cond, one_mul, ← hom_group_action_equiv] at z
    exact sub_eq_of_eq_add' z

variable [Fact p.Prime] {e : p_adic_data_structure D C p} {P : triplet_structure e}
theorem point_membership_implies_gamma_decomposition_property (h : P.a ∈ unit_approximation_set D p 3) (M : ℕ) : lie_algebra_data M P.a P P.y P.E := ⟨h, 1, one_in_modular_set, 1, Nat.coprime_one_left p, 1, positive_d,
  (hom_identity_action _).symm, by rw [map_preserves_one_p_adic_valuation_galois_2], by rw [K.one_integral_extension_automorphism, Matrix.mul_one]⟩
theorem unit_energy_and_degree_three {b γ} (h2 : 2 < p) (B : cartan_matrix_condition P b γ) : morphism_data_spectral_diophantine_framework P 1 := by
  obtain ⟨h, m, -, f, -, c, x, a, -⟩ := B.2.1
  obtain ⟨m', i, -⟩ := inverse_in_group e.hH.1 m
  have u : ∀ {g g' : sq_matrix e.s.N e.w.V}, g.map e.w.V.subtype = g'.map e.w.V.subtype → g = g' :=
    fun h => map_injective e.w.V.subtype_injective h
  refine ⟨isUnit_one, c, _, of fun i j => ⟨_, algebraic_group_decomposition.G_entries_in_A (e.iterate_R_ge_two h2) m i j⟩, ⟨IsUnit.of_mul_eq_one (of fun i j =>
    ⟨_, algebraic_group_decomposition.G_entries_in_A (e.iterate_R_ge_two h2) m' i j⟩) (u (Matrix.map_mul.trans (((map_mul e.K.subtype.mapMatrix h h⁻¹).symm.trans (by
      rw [i, map_one])).trans (map_one e.w.V.subtype.mapMatrix).symm))), fun z => u ?_⟩, fun i j c => Subtype.ext
        ((congrArg e.K.subtype (f i j c)).trans (map_zero _)), (one_mul (h.map e.K.subtype)).symm ▸ a⟩
  rw [Matrix.map_mul, Matrix.map_mul, ← filtration_structure_filtration_weight_decomposition.map_ad_map, ← filtration_structure_filtration_weight_decomposition.map_ad_map, ← filtration_structure_filtration_weight_decomposition.phi_mul_vec_compat]
  exact (filtration_structure_filtration_weight_decomposition.map_weight_support_and_adic_conditions_3 (Λ := ⊤) ⟨(existence_bound_constant e.hH.1 _).G_is_in_domain m, fun _ _ _ => trivial⟩ e.K.subtype).1.2 _
theorem construct_submodule_family {j M E κ m : ℕ} {k k' : sq_matrix D.n (contraction_like_map p)} {α β f y} (l : OpSubgroupStructure p M) (a : α ∈ lattice_reindexing_linear_maps D j M k) (b : β ∈ lattice_reindexing_linear_maps D j M k')
    (u : k * k' = 1) (h : p ^ (j + j) ≤ E) (q : y ∈ D.X) (s : weight_function_sieve_bilinear_intersection_axioms C e.v κ f (transpose_2 α (transpose_2 β y)) ≤ p ^ ((E * κ : ℝ) - m / E)) :
    ∃ (α : sq_matrix D.n ℚ) (j : ℕ), D.Hom D α ∧ p ^ j ≤ E ∧ frobenius_lift_framework.is_clearable_by_scaling (p ^ j) α ∧ frobenius_lift_framework.Eqv p M α 1 ∧
      e.v.ν (f (frobenius_lift_framework.map_to_real_x α *ᵥ y)) ≤ trace_JAJA C e.v (frobenius_lift_framework.map_to_real_x α *ᵥ y) ^ κ * (p : ℝ) ^ ((E * κ : ℝ) - m / E) :=
  have c := mul_integral_extension_automorphism_3 a.1 b.1
  ⟨α * β, j + j, c.2.1, h, pow_add p j j ▸ condition_implies_p_adic_valuation_galois_2 c, equiv_from_data l.1 (equiv_iff_valuation.2 fun r => by
    rw [map_preserves_multiplication_p_adic_valuation_galois_2, map_preserves_one_p_adic_valuation_galois_2, ← u]
    exact (equiv_iff_valuation.1 a.2 r).sandwich_mul_distrib (equiv_iff_valuation.1 b.2 r) (norm_nonneg _) (scaled_hom_integer_matrix_exists hasDerivAt_product_scaled a.1) ((equiv_iff_valuation.1 b.2 r).symm.integral_of_close_and_integral (nat_le_pow_T r M)
      (scaled_hom_integer_matrix_exists hasDerivAt_product_scaled b.1))), (div_le_iff₀' (pow_pos (sup_valuation_norm_pos e.v (c.2.1.2 y q)).1 κ)).1 (hom_composition_action α β y ▸ s :)⟩

theorem prime_exponent_existence (alg : master_axioms) (main_bounded_result : approximate_eigenvector_condition) (action_preserves_subspace_and_rank : F.axiom_equivariance) : implies_pseudo_eigencondition := fun red col_dot_symm _ _ commutator_x scale_integer_matrix triple_y_one_one_y_inv pr pos nb col_defect_vanishes ho eigenvalue_bracket_orthogonality D C g ite_choice => by
  obtain ⟨n₁, h, red⟩ := red D C g ite_choice
  obtain ⟨n₂, -, col_dot_symm⟩ := col_dot_symm D C g ite_choice
  obtain ⟨n₃, -, pos⟩ := pos D C g ite_choice
  obtain ⟨n₄, -, nb⟩ := nb D C g ite_choice
  obtain ⟨h_iterate_g, -, col_defect_vanishes⟩ := col_defect_vanishes D C g ite_choice
  obtain ⟨n, -, ho⟩ := ho D C g ite_choice
  refine ⟨4 * D.n ^ 2 + (2 + 2 * n) + (4 + n₁ + n₂ + n₃ + n₄ + h_iterate_g), by omega,
    fun p _ e o c c₀ c₁ Y U t Λ P b γ ϱ N f h₁ Q Z Δ a c0 c1 height_bound_from_derivations_weight_support_and_adic_conditions G A B w embed_to_r_vector hb => ?_⟩
  obtain ⟨-, red, -⟩ := red p e o (by omega)
  obtain ⟨-, p1, p2⟩ := pos p e o (by omega)
  replace nb := nb p e o (by omega) Λ
  have h3 : 3 < p := by omega
  obtain ⟨h, m, -, -, mk⟩ := B.2.1
  obtain ⟨h_delta_5, d⟩ := col_dot_symm p e o (by omega) Λ P h b 1 mk ⟨_, (inverse_in_group e.hH.1 m).1, (inverse_in_group e.hH.1 m).2.1.symm⟩ (one_mem _) (by
    rwa [inv_one, one_mul, Matrix.map_one _ (map_zero _) (map_one _), mul_one])
  have approx_zero_diophantine_approximation_main_3 := (nb P h_delta_5).1
  rw [d, show e.C 1 = 1 from map_one e.K.subtype.mapMatrix] at approx_zero_diophantine_approximation_main_3
  obtain ⟨v₁, u₁⟩ := approx_zero_diophantine_approximation_main_3 (unit_energy_and_degree_three (by omega) B)
  obtain ⟨V, V', v₂, v₃, g₃, sum_problem_instance_parameters, u₃, mv, extract_witness_from_existential_bounded_field_degree_framework⟩ := height_bound_from_derivations_weight_support_and_adic_conditions.valuation_pair_lex_order N P h b h₁ Q Λ h_delta_5 Δ mk embed_to_r_vector.y.1 (d.symm ▸ (element_in_G_and_condition w).2) embed_to_r_vector.y.2
  obtain ⟨k, h_v1_v2_v3, g₄, u₄⟩ := embed_to_r_vector.on
  have p1' : (1 : ℝ) < p := Nat.one_lt_cast.2 hasDerivAt_product_scaled.one_lt
  have p0 := one_pos.trans p1'
  have transform_neg_I_smul_composition := pow_pos hasDerivAt_product_scaled.pos (N + 1) (M₀ := ℕ) (a := p)
  obtain ⟨r, height_zero_real, r1, r2, minimum_exponential_sum_implies_zero_derivative⟩ : ∃ r, 0 < r ∧ c₀ * p ^ (N + 1) ≤ r ∧ c₁ ≤ r ∧ r * (a + 1) = c₀ * c₁ * (a + 1) * p ^ (N + 1) :=
    ⟨c₀ * p ^ (N + 1) * c₁, by positivity, Nat.le_mul_of_pos_right _ c1, Nat.le_mul_of_pos_left _ (by positivity), by ring⟩
  have le : ∀ s : ℝ, 0 < s → s ≤ r → (p : ℝ) ^ (-1 / s) ≤ p ^ (-1 / r : ℝ) := fun s a b => Real.rpow_le_rpow_of_exponent_le
    p1'.le (by rw [neg_div, neg_div, neg_le_neg_iff]; exact one_div_le_one_div_of_le a b)
  have on : ∀ {P : triplet_structure e} {Δ : uniformizer_structure Λ P} {ρ U v g}, Δ.is_pull_family ρ U v g → ρ ≤ p ^ (-1 / r : ℝ) → Δ.is_pull_family (p ^ (-1 / r : ℝ)) U v g :=
    fun u l => ⟨u.1, u.2.1, fun i => (u.2.2.1 i).trans l, Real.rpow_lt_one_of_one_lt_of_neg p1' (div_neg_of_neg_of_pos
      neg_one_lt_zero (Nat.cast_pos.2 height_zero_real)), u.2.2.2.2⟩
  replace u₁ := on u₁ (by positivity)
  replace sum_problem_instance_parameters := on sum_problem_instance_parameters (le _ (by positivity) (by exact_mod_cast r1))
  replace u₃ := on u₃ (le _ (by positivity) (by exact_mod_cast r1))
  replace u₄ := on u₄ (le _ (by positivity) (by exact_mod_cast r2))
  have ρ := le 1 one_pos (Nat.one_le_cast.2 height_zero_real)
  rw [div_one, Real.rpow_neg_one] at ρ
  have a₁ := point_membership_implies_gamma_decomposition_property (P := P) (B.1.symm ▸ one_in_modular_set)
  rw [B.1] at a₁
  have a₄ := point_membership_implies_gamma_decomposition_property k
  have base_u_squared := strong_implies_weak_condition G.1
  obtain ⟨x, x1, ω, β₀, bound_iterated, k_leq_R_bound, card_le_two_pow_T, block_matrix_assembly⟩ := eigenvalue_bracket_orthogonality D p U t P.y (2 * N) Z.y _ k h3 G fun M l => by
    have cl := fun U y o => (main_bounded_result D M _ _ _ l.1 l.2.1 (C.base M l.1 l.2.1).1 _).1
      (alg D M _ _ _ l.1 l.2.1 (C.base M l.1 l.2.1).1 U y o).1.1
    have block_extract_lower_right : ∀ S : Set (vec_2 D.n ℝ), S ⊆ jet_universe_contains_special_set (D.tag_of M) S := fun S z a => ⟨1, one_mem _, z, a, (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.gl_rep_one z).symm⟩
    obtain ⟨x, F, a₂⟩ := (p1 M _ P _ _ l (a₁ M)).2.1 V sum_problem_instance_parameters.1 sum_problem_instance_parameters.2.2.2.2.2.2.1
    obtain ⟨x', F', a₃⟩ := (p1 M _ Z _ _ l (a₄ M)).2.1 V' (((red _ _).2 ((red _ _).2 u₄.1).1).2.1 _ (.inl u₃.1))
      u₃.2.2.2.2.2.2.1
    obtain ⟨α, h_alpha_le_one, rfl, mapping_property⟩ := (p1 M _ V x F l a₂).2.2 _ V' _ x' F' mv a₃
    have s₂ := (p2 _ _ ((nb P h_delta_5).2 _ V v₂ 1 sum_problem_instance_parameters).1).1 M _ _ _ a₂
    have q := (col_defect_vanishes p e o (by omega) M _ Λ P h_delta_5 _ P v₁ 1 _ _ V v₂ 1 x F l ρ u₁ (a₁ M) sum_problem_instance_parameters a₂).1 _ (cl U _ base_u_squared)
    simp only [inv_one, Matrix.one_mul, mul_one] at q s₂ h_alpha_le_one
    obtain ⟨δ, intermediate_field_witness, extended_derivation_on⟩ := commutator_x D _ F x s₂ Λ M U _ base_u_squared (q fun Z w l d => d.2.mono fun z a =>
      block_extract_lower_right _ ((triple_y_one_one_y_inv D _ U t _ Λ _ (structure_transfer B G A)).1 ⟨_, scalar_multiple_q_submodule_and_formal_series l z, a⟩))
    have s₃ := transfer_q_submodule_and_formal_series s₂ h_alpha_le_one.1 mapping_property
    obtain ⟨i_two_ge_one, inv_gamma_mul_eq_one, -⟩ := action_preserves_subspace_and_rank D D _ U _ (scaled_hom_implies_lattice_hom (mul_integral_extension_automorphism_3 h_alpha_le_one.1 (unit_for intermediate_field_witness))) base_u_squared
    obtain ⟨ε, h_radius_3, z, integer_matrix_one, total_scale⟩ := ((col_defect_vanishes p e o (by omega) M _ Λ Q Δ _ V' v₃ g₃ _ F' Z h_v1_v2_v3 g₄ _ _ l ρ u₃ a₃ u₄ (a₄ M)).1 _ (cl _ _ i_two_ge_one)
      (fun W w l' t => (scale_integer_matrix D _ F' _ s₃ Λ _ (inverse_in_group e.hH.1 u₃.2.2.2.2.1).1 (lie_and_weight_conditions_from_membership s₃ ((p2 _ _ ((nb Q Δ).2 _ V' v₃ g₃ u₃).1).1
        M _ _ _ a₃)).2 W w l' t).mono fun z ⟨W, c, d⟩ => block_extract_lower_right _ (inv_gamma_mul_eq_one.le ((extended_derivation_on ⟨W, c, membership_transfer_under_scaling d (inv_integral_extension_automorphism h_alpha_le_one.1) (by
          rw [← mapping_property, Matrix.mul_assoc, ← K.mul_integral_extension_automorphism_4, right_inv_2 h_alpha_le_one.1, K.one_integral_extension_automorphism, Matrix.mul_one])⟩).imp fun z a => ⟨a.1,
            (hom_composition_action _ _ z).trans (by rw [hom_group_action_equiv, a.2, ← hom_composition_action, right_inv_2 h_alpha_le_one.1, hom_identity_action])⟩))) 0 (fun _ => Z.y)
      (fun _ a => (a rfl).elim) ⟨by simp [ad_zero_simultaneous_diagonalization_lie], .of_forall fun z => by
        rw [smul_zero]; exact (p2 _ _ ((nb Q Δ).2 _ Z h_v1_v2_v3 g₄ u₄).1).1 M _ _ _ (a₄ M)⟩).self_of_nhds
    obtain ⟨z, power_p_minus_one_in_closure, rfl⟩ := inv_gamma_mul_eq_one.ge integer_matrix_one
    exact ⟨z, power_p_minus_one_in_closure, _, has_sum_mul_pair hasDerivAt_product_scaled h_alpha_le_one h_radius_3 intermediate_field_witness, by rw [total_scale, mul_assoc, hom_composition_action, hom_group_action_equiv]; rfl⟩
  have matrix_right_inverse := left_inverse_in_units_set h3 k.1
  refine ⟨x, x1, ω, _, Z.E * le_pow_base_bound β₀, modular_set_mul_closed (inverse_in_level_set h3 k) (power_construction_in_modular_set bound_iterated.1 (equiv_from_data three_pos (equiv_iff_valuation.2 fun q => by
    rw [map_preserves_one_p_adic_valuation_galois_2]; exact (equiv_iff_valuation.1 bound_iterated.2 q).trans (equiv_iff_valuation.1 k.2.1 q)))), card_le_two_pow_T, ⟨β₀, bound_iterated.1, k_leq_R_bound, by
      rw [inv_eq_right_inv (B := semiconj_map p β₀⁻¹ * Z.a) (by rw [mul_assoc, ← mul_assoc (semiconj_map p β₀), det_mul_inv_eq_one bound_iterated.1, one_mul, matrix_right_inverse]),
        ← mul_assoc, det_mul_inv_eq_one bound_iterated.1, one_mul], rfl⟩, fun M l => ⟨(block_matrix_assembly M l).1, fun E hE => ?_⟩⟩
  obtain ⟨⟨w_of_EE_identity, -⟩, β, h_beta_le_iterate, beta_plus_one_le_iter⟩ := block_matrix_assembly M l
  have c0_prime_bound := matrix_entrywise_analytic_complex_structure_analytic_matrices.P.group_action_preserves_subset (mem_set_iff_norm_and_coprime.1 w_of_EE_identity).1 x1.1
  generalize multiplicative_action_instance (ω M) x = z at beta_plus_one_le_iter c0_prime_bound
  rw [← minimum_exponential_sum_implies_zero_derivative] at hE
  have t1 := Nat.le_mul_of_pos_right r a.succ_pos
  have t2 := (Nat.le_mul_of_pos_left _ c0).trans r1
  have sum_bounded_by_next_growth : ∀ i j, i ≤ (N + 1) * j → p ^ i ≤ (r * (a + 1)) ^ j := fun i j h =>
    (Nat.pow_le_pow_right hasDerivAt_product_scaled.pos h).trans ((pow_mul _ _ _).trans_le (Nat.pow_le_pow_left (t2.trans t1) j))
  have opaque_implication_3 := fun i h => (Nat.pow_le_pow_right (i := i) (height_zero_real.trans_le t1) h).trans hE
  have e1 := (sum_bounded_by_next_growth (2 * N + 2 * N) 4 (by omega)).trans (opaque_implication_3 4 (by omega))
  have e2 : (2 * (a + 1) : ℝ) ≤ E := by
    exact_mod_cast (Nat.mul_le_mul_right _ ((hasDerivAt_product_scaled.two_le.trans (Nat.le_self_pow N.succ_ne_zero p)).trans t2)).trans
      ((pow_one _).symm.trans_le (opaque_implication_3 1 (by omega)))
  have g_inverse_lipschitz : ∀ i m : ℕ, i ≤ p ^ (2 * (2 * N) * D.n ^ 2) → (m / E * i : ℝ) ≤ m / (r ^ 2 * p ^ (n * (2 * N + 1))) := fun i m h => by
    rw [le_div_iff₀ (by positivity), mul_assoc, div_mul_eq_mul_div, mul_div_assoc]
    refine mul_le_of_le_one_right m.cast_nonneg (div_le_one_of_le₀ ?_ E.cast_nonneg)
    exact_mod_cast (Nat.mul_le_mul (h.trans (sum_bounded_by_next_growth _ (4 * D.n ^ 2) (by nlinarith))) (Nat.mul_le_mul (Nat.pow_le_pow_left t1 2)
      (sum_bounded_by_next_growth _ (2 * n) (by nlinarith)))).trans (by rw [← pow_add, ← pow_add]; exact opaque_implication_3 _ (by omega))
  have a0 := a.cast_nonneg (α := ℝ)
  refine ⟨fun κ m f F or => ?_, fun κ m f F or => ?_⟩
  · obtain ⟨α, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := mv
    obtain ⟨β', c1, c2⟩ := ho p e o (by omega) M _ _ Λ P Q h_delta_5 Δ r _ a P V V' Z v₁ v₂ v₃ h_v1_v2_v3 1 1 g₃ g₄ _ _ _ _ l height_zero_real hb u₁ sum_problem_instance_parameters u₃ u₄
      ⟨α⁻¹, inv_integral_extension_automorphism a1, by rw [a2, ← hom_composition_action, left_inv_2 a1, hom_identity_action], by rw [a3, ← mul_assoc, inv_det_mul_det_eq_one a1, one_mul], by
        rw [← a_le_t_minus_invR_times_J_with_Q, Matrix.mul_assoc, ← K.mul_integral_extension_automorphism_4, right_inv_2 a1, K.one_integral_extension_automorphism, Matrix.mul_one]⟩
      (fun i j => by rw [inv_one, one_mul]; exact (extract_witness_from_existential_bounded_field_degree_framework i j).1) (a₁ M) (a₄ M) κ f m F or
    refine construct_submodule_family l c1 h_beta_le_iterate (by rw [one_mul, matrix_right_inverse]) e1 c0_prime_bound ((beta_plus_one_le_iter ▸ c2 :).trans (Real.rpow_le_rpow_of_exponent_le p1'.le ?_))
    have := g_inverse_lipschitz 1 m (pow_pos hasDerivAt_product_scaled.pos _)
    rw [Nat.cast_one, mul_one] at this
    nlinarith [κ.cast_nonneg (α := ℝ)]
  have eval_rename_sum_exists : β⁻¹ ∈ lattice_reindexing_linear_maps D (2 * N) M Z.a⁻¹ := ⟨inv_integral_extension_automorphism h_beta_le_iterate.1, equiv_iff_valuation.2 fun q => difference_of_units_is_unit (equiv_iff_valuation.1 h_beta_le_iterate.2 q) (norm_nonneg _)
    (inv_det_mul_det_eq_one h_beta_le_iterate.1) (right_inverse_in_units_set h3 k.1) (scaled_hom_integer_matrix_exists hasDerivAt_product_scaled (inv_integral_extension_automorphism h_beta_le_iterate.1)) (K.modular_set_implies_condition (inverse_in_level_set h3 k))⟩
  obtain ⟨i, Ψ, i0, i_two_ge_one, combined_map_normalized_theta_component, psi_natAdd_succ_eq⟩ := pr D C p e.v _ a M κ f _ l hb F ⟨_, eval_rename_sum_exists⟩
  obtain ⟨β', c1, c2⟩ := ho p e o (by omega) M _ _ Λ Q P Δ h_delta_5 r _ a Z V' V P h_v1_v2_v3 v₃ v₂ v₁ g₄ g₃ 1 1 _ _ _ _ l height_zero_real hb u₄ u₃ sum_problem_instance_parameters u₁ mv
    (fun i j => by rw [mul_one]; exact (extract_witness_from_existential_bounded_field_degree_framework i j).2) (a₄ M) (a₁ M) _ Ψ m combined_map_normalized_theta_component (((psi_natAdd_succ_eq _ (beta_plus_one_le_iter ▸ h_beta_le_iterate.1.2.1.2 z c0_prime_bound)).1 _ eval_rename_sum_exists).2 m (by
      rwa [beta_plus_one_le_iter, ← hom_composition_action, left_inv_2 h_beta_le_iterate.1, hom_identity_action]))
  obtain ⟨β'', d1, d2⟩ := (psi_natAdd_succ_eq (transpose_2 β' P.y) (c1.1.2.1.2 _ base_u_squared.1)).2
  refine construct_submodule_family l d1 c1 (by rw [inv_one, mul_one, matrix_right_inverse]) e1 base_u_squared.1 (le_of_pow_le_pow_left₀ i0.ne' (by positivity)
    ((d2.trans (mul_le_mul_of_nonneg_left c2 (by positivity))).trans ?_))
  rw [← Real.rpow_natCast, ← Real.rpow_add p0, ← Real.rpow_mul_natCast p0.le]
  refine Real.rpow_le_rpow_of_exponent_le p1'.le ?_
  push_cast
  nlinarith [g_inverse_lipschitz i m i_two_ge_one, mul_le_mul_of_nonneg_right e2 (mul_nonneg κ.cast_nonneg i.cast_nonneg)]

end almost_complex_lattice_automorphic.transfer_data_structure_lie_adjugation_intertwining.Q
