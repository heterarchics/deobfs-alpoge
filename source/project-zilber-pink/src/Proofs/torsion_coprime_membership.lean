import Proofs.automorphic_form_conditions_2
import Proofs.galois_analytic_approximation

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.galois_stability_and_bound_framework.sl2_triple_quadratic_forms
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.good_tuple_structure_polynomial_representation_and_determinant_solvers Set Pointwise fast_growing_bounds_algebraic.B.separating_model_data
attribute [local instance] admissible_from_relation

theorem compatible_structure_canonical_family (lv : almost_complex_lattice_automorphic.F.theta_abelian_variety_heights) (theta_specialization : analytic_torsor_property) (fr : realization_and_frame_condition) (subgroup_finiteness_property_base : B.efficient_domain_existence) (fiber_norm_scaling : B.normal_subgroup_invariance) : self_referential_minimal_divisor_alt :=
    fun D M s r θ ζ b₀ b C C' κ M0 block_matrix_type monomial_to_poly ge hb kappa_witness fs hC Γ fintype_index V matrix_map_subtype r' Θ δ d e K e0 fg _ co matrix_map_K_to_C => by
  classical
  have g1 : Γ ≤ D.tag_of 1 := fun γ g => congruent_implies_filtration_one lv (fintype_index.1 γ g)
  obtain ⟨Λ, l1, choice_q_H_pi_bound, m_divisible_by_three, choice_cp_log_q_bound⟩ := prod_card_bound (Λ := D.tag_of M) g1 (fun _ u => congruent_implies_filtration_one lv (gamma_in_level3_implies_L_property lv u)) (p_adic_norm_formula lv)
  obtain ⟨T, t1, t2⟩ := fintype_index.2
  obtain ⟨-, T', nz_witness, h_t_prop_2⟩ := fast_growing_bounds_algebraic.F.index (D := D) lv M0
  obtain ⟨N, U, n1, shift_two, degree_triple, square_cubic_bound, triple_product_cubic_bound⟩ := index_type_constructor (H := D.tag_of 1) (fun γ g => t2 γ (gamma_in_level3_implies_L_property lv g)) fun γ g => h_t_prop_2 γ (gamma_in_level3_implies_L_property lv g)
  have i : witt_eval2_map_commute D.L D.y₀ N b := ⟨fun γ g => fintype_index.1 γ (n1 g), U, square_cubic_bound.trans ((Nat.factorial_le (Nat.mul_le_mul t1 nz_witness)).trans (by omega)),
    fun γ g => triple_product_cubic_bound γ (congruent_implies_filtration_one lv g)⟩
  obtain ⟨P, -, p⟩ := finite_tiling_existence lv theta_specialization subgroup_finiteness_property_base fiber_norm_scaling i fintype_index n1 degree_triple
  obtain ⟨Q, q_bracket_bound, q⟩ := finite_tiling_existence lv theta_specialization subgroup_finiteness_property_base fiber_norm_scaling i (R := s) ⟨fun γ g => gamma_in_level3_implies_L_property lv (m_divisible_by_three g), T, t1, fun γ g => (t2 γ g).imp fun _ u => ⟨u.1, l1 u.2⟩⟩
    (n1.trans l1) degree_triple
  obtain ⟨ι, _, o, one_le_I_one, -, one_le_two_pow_nat, positive_definite_preserved_by, k_times_Co_le⟩ := finite_coset_representatives_connected_decomposition_group_action (Λ := D.tag_of M) fun γ g => t2 γ (gamma_in_level3_implies_L_property lv g)
  obtain ⟨k, matrix_right_inverse, matrix_left_inverse⟩ := co.form
  obtain ⟨k₀, -, -, unit_shift_lemma, -⟩ := monomial_to_poly.form
  have kf : ∀ i, involutive_structure D.L D.y₀ N (s * δ) (o i • V) := fun i =>
    (q.preserves_mem (q.c.km (Nat.mul_le_mul_right δ matrix_right_inverse) (symmetric_relation_swap (fun i => f_eval_valuation_le_one (le_inf n1 shift_two) (matrix_left_inverse i)) matrix_map_K_to_C))).1 _ (choice_q_H_pi_bound (one_le_two_pow_nat i))
  have gl_inverse_right_action := p.inv matrix_map_subtype
  have scaled_sequence_is_cauchy : ∀ m, galois_span Λ (mwise_intersection_union (o · • V) m) ⊆ mwise_intersection_union (o · • V) m := by
    rintro m _ ⟨μ, u, x, h, rfl⟩
    refine mwise_intersection_union_relation_transfer (fun i i' => (o i')⁻¹ * (μ * o i) ∈ Γ) (fun i w => ?_) (fun i₁ i₂ i' a c => k_times_Co_le _ _ ?_) h
    · obtain ⟨β, a, γ, c, z⟩ := choice_cp_log_q_bound _ (mul_mem u (choice_q_H_pi_bound (one_le_two_pow_nat i)))
      obtain ⟨i', v⟩ := positive_definite_preserved_by β a
      have v' : (o i')⁻¹ * (μ * o i) ∈ Γ := by rw [z, ← mul_assoc]; exact mul_mem v c
      exact ⟨i', v', by rw [← sub_smul_eq_map_diag gl_inverse_right_action v', mul_smul]; exact smul_mem_smul_set w⟩
    · simpa [mul_assoc] using mul_mem (inv_mem a) c
  have few_optimal_unfold := fun m (h : m ∈ Finset.Icc 1 s) =>
    have metric_det_is_unit : involutive_structure D.L D.y₀ Λ (b ^ 3 * δ) (mwise_intersection_union (o · • V) m) := (scaled_sequence_is_cauchy m).antisymm subset_group_action_span ▸ q.c'.km (by
      rw [Finset.card_powersetCard, pow_succ b 2, mul_assoc, ← mul_assoc _ s]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _ ((Nat.choose_le_two_pow _ _).trans
        (Nat.pow_le_pow_right two_pos (one_le_I_one.trans t1)))).trans (by omega)))) (q.preserves_mem (union_bound fr (Finset.univ.powersetCard m) fun B u =>
          q.finite_intersection_property kf ((Finset.mem_Icc.1 h).1.trans_eq (Finset.mem_powersetCard.1 u).2.symm))).2
    fs Λ choice_q_H_pi_bound m_divisible_by_three _ _ d e K e0 fg metric_det_is_unit fun σ f x h => by
      have combined_left_adjustment : x ∈ D.X := metric_det_is_unit.elim fun _ z => (z.2.le h).1
      have m := fun i => group_action_preserves_subset lv (inv_mem (one_le_two_pow_nat i)) combined_left_adjustment
      obtain ⟨x', x1, c0_prime_bound, -⟩ := co.rat σ f x combined_left_adjustment
      refine ⟨x', mwise_intersection_union_relation_transfer (fun i i' => (σ ∘ ·) '' span_membership_set D.L D.y₀ Θ {multiplicative_action_instance (o i)⁻¹ x} = span_membership_set D.L D.y₀ Θ {multiplicative_action_instance (o i')⁻¹ x'}) (fun i w => ?_)
        (fun i₁ i₂ i' a c => ?_) h, c0_prime_bound⟩
      · obtain ⟨y', one_le_y_x, y2, h_zero_set_cover⟩ := co.rat σ f _ (m i)
        obtain ⟨β, a, rfl⟩ := monomial_to_poly.sep y' one_le_y_x x' x1 (y2.symm.trans ((congrArg _ (orbit_equality_under_gamma lv unit_shift_lemma le_rfl (inv_mem (one_le_two_pow_nat i)) x)).trans c0_prime_bound))
        obtain ⟨i', c⟩ := positive_definite_preserved_by β a
        refine ⟨i', h_zero_set_cover.trans ?_, ?_⟩
        · rw [← action_composition_group_action_height_bounds_2]
          exact (orbit_equality_under_gamma lv matrix_left_inverse inf_le_right (Subgroup.mem_inf.2 ⟨c, mul_mem (inv_mem (one_le_two_pow_nat i')) a⟩) y').symm
        · rw [← sub_smul_eq_map_diag gl_inverse_right_action c]
          exact smul_mem_smul_set (galois_invariance_automorphic_form_conditions_and_orbit_bounds matrix_map_K_to_C f (mem_smul_set_iff_inv_smul_mem.1 w) one_le_y_x h_zero_set_cover)
      obtain ⟨ε, a1, a2⟩ := co.sep _ (m i₁) _ (m i₂) (image_injective.2 σ.injective.comp_left (a.trans c.symm))
      rw [Subgroup.mem_inf] at a1
      have : o i₂ * (ε * (o i₁)⁻¹) = 1 := congrArg Subtype.val (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.of_card_le_r lv block_matrix_type combined_left_adjustment ⟨_, mul_mem (one_le_two_pow_nat i₂) (mul_mem a1.2 (inv_mem (one_le_two_pow_nat i₁)))⟩ (by
        rw [action_composition_group_action_height_bounds_2, action_composition_group_action_height_bounds_2, ← a2]; exact smul_inv_smul (o i₂) x))
      exact (k_times_Co_le _ _ (by rw [inv_eq_of_mul_eq_one_right this, inv_mul_cancel_right]; exact a1.1)).symm
  obtain ⟨i₀, z⟩ := positive_definite_preserved_by 1 (one_mem _)
  have a := fun W (w : W ∈ {W | is_maximal_irreducible_in D.L D.y₀ Γ V W}) => (p.lift matrix_map_subtype w).imp fun y u => And.intro u.1.1 (And.intro u.2
    ((q.opt (y := y) kf i₀ (((one_smul _ V).symm.trans (sub_smul_eq_map_diag gl_inverse_right_action z)) ▸ u.1) scaled_sequence_is_cauchy).imp fun m v =>
      And.intro (Finset.mem_Icc.2 ⟨v.1, v.2.1.trans (one_le_I_one.trans t1)⟩) v.2.2))
  have bound_iterated : 1 ≤ b := by have := Nat.factorial_pos (s * M ^ D.n ^ 2); omega
  have k_leq_R_bound : s ≤ b := (Nat.le_mul_of_pos_left s (Nat.two_pow_pos s)).trans (by omega)
  have c1 : ∀ e, (b : ℝ) ^ 2 * C (b ^ 3 * δ) e ≤ C' δ e := fun e => by exact_mod_cast hC δ e
  have c2 : (1 : ℝ) ≤ b := by exact_mod_cast bound_iterated
  have abs_le_one_cases : 0 ≤ C (b ^ 3 * δ) e * (d : ℝ) ^ (1 / (e : ℝ)) := by positivity
  have main_result_step_three := (mul_assoc _ _ _).ge.trans (mul_le_mul_of_nonneg_right (c1 e) (Real.rpow_nonneg d.cast_nonneg (1 / (e : ℝ))))
  obtain ⟨f1, f2⟩ := q.finsupp_of_tuple a fun m h => ⟨(few_optimal_unfold m h).1, Nat.le_floor (few_optimal_unfold m h).2.1⟩
  refine ⟨f1, le_trans ?_ main_result_step_three, fun W w => ?_⟩
  · refine (Nat.cast_le.2 (f2.trans (Nat.mul_le_mul k_leq_R_bound (Nat.mul_le_mul_right _ q_bracket_bound)))).trans ?_
    rw [← mul_assoc, ← pow_two, Nat.cast_mul, Nat.cast_pow]
    exact mul_le_mul_of_nonneg_left (Nat.floor_le abs_le_one_cases) (by positivity)
  obtain ⟨y, u, rfl, m, h, w'⟩ := a W w
  obtain ⟨⟨_, ⟨𝒢, integer_matrix_one, rfl⟩, total_scale⟩, _, s1, A, a1, a2, rfl⟩ := (few_optimal_unfold m h).2.2 _ w'
  obtain ⟨-, -, at_5, -, le⟩ := subgroup_finiteness_property_base D N (arithmetic_condition_from_level_orbit_closure_and_subspace_codimension i)
  obtain ⟨S₀, s0⟩ := le y u
  obtain ⟨_, _, -, x, ne, -⟩ := u.2.1.mono (subset_group_action_span.trans s1.1.2)
  obtain ⟨t, sum_bounded_by_next_growth, rfl⟩ := q.transpose_2 (at_5 _ s0.1.1) (at_5 _ ⟨_, a2, ⟨x, ne⟩, rfl⟩) (((q.orbit_is_least_element u s0).unique s1).trans (hull_idempotent_subset (n1.trans l1) _).symm)
  obtain ⟨t', u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero⟩ := bounded_inverse_existence lv ge fintype_index (m_divisible_by_three (q.t t sum_bounded_by_next_growth))
  refine ⟨⟨_, ⟨𝒢, fun P m => ⟨(integer_matrix_one P m).1.trans ((le_mul_of_one_le_left abs_le_one_cases (one_le_pow₀ c2)).trans main_result_step_three), (integer_matrix_one P m).2⟩, rfl⟩,
    q.comp p u l1 (fun Y c g => ?_) total_scale⟩, _, p.orbit_is_least_element u s0, ?_⟩
  · rintro _ ⟨μ, v₀, x, j, rfl⟩
    obtain ⟨β, v, γ, v', rfl⟩ := choice_cp_log_q_bound μ v₀
    have := g (p.inv c ⟨γ, v', x, j, rfl⟩)
    rw [mul_smul]
    exact ⟨group_action_preserves_subset lv v this.1, fun P m x w => this.2 P m x ((orbit_equality_under_gamma lv unit_shift_lemma le_rfl v _).le w)⟩
  refine Eq.subst (motive := lattice_invariant_set D.L D.y₀ Γ _) ((orbit_invariant triple_product_of_t_minus_one_is_zero).symm.trans ((congrArg (galois_span Γ) (smul_smul (t * t'⁻¹) t' _)).trans ?_))
    (span_image_bound lv u1 double_submodule_via_product a1 a2 ?_)
  · rw [inv_mul_cancel_right]
    exact ((congrArg (jet_universe_contains_special_set Γ) (image_measure_invariance degree_triple (m_divisible_by_three (q.t t sum_bounded_by_next_growth)) _)).trans (hull_idempotent_subset n1 _)).symm
  have n : D.n * (D.n * b₀ + 1) ^ s ≤ (b ^ 2) ^ κ := by
    refine le_trans ?_ ((Nat.le_self_pow two_ne_zero b).trans (Nat.le_self_pow kappa_witness.ne' _))
    exact (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) s)).trans ((pow_succ' (D.n * b₀ + D.n + 1) s).ge.trans (by omega))
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (show _ ≤ ((b : ℝ) ^ 2) ^ κ by exact_mod_cast n) (by positivity)).trans ?_
  rw [← mul_pow, ← mul_assoc]
  exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right (c1 1) d.cast_nonneg) κ
end fast_growing_bounds_algebraic.galois_stability_and_bound_framework.sl2_triple_quadratic_forms
