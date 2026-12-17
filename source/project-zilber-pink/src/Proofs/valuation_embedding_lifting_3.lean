import Proofs.opaque_relation_indices

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.pade_approximation_main.valuation_embedding_lifting
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.algebraic_group_decomposition filtration_structure_module_map_teichmuller_2 filtration_structure_module_map_teichmuller_2.K filtration_structure_module_map_teichmuller_2.A Complex
open almost_complex_lattice_automorphic.LT.A hiding le_pow_base_bound one_integral_extension_automorphism mul_integral_extension_automorphism_4 map_q_matrix_injective 
open frobenius_lift_framework (graded_structure)
open differential_order (prod_pow_units diagonal_torus_element_root_group_frobenius)
open matrix_degree_bounded (le_pow_base_bound transpose_2 multiplier_structure renaming_disjoint_prop)
open fast_growing_bounds_algebraic.algebraic_group_decomposition (tower_base_case_bounds exists_bound_for_factorial_invertibility exists_bound_for_two_properties reduce_mod_p_from_bounded_denominators inverse_matrix_localization_bound exists_separating_weight_vector exists_nonvanishing_exponent_vector Q_bounded_denominators inverse_Q_bounded_denominators projection_bounded_denominators)
theorem _root_.fast_growing_bounds_algebraic.algebraic_group_decomposition.etale_and_subring (w : loc_global_hypotheses) : fast_growing_bounds_algebraic.algebraic_group_decomposition.bounded_prime_existence (fast_growing_bounds_algebraic.algebraic_group_decomposition.product_dimension_structure · 32) existence_of_special_element_F rfl := fun D C g ite_choice R₀ norm_bound_hyp => by
  have hT := tower_base_case_bounds norm_bound_hyp.1
  choose b hb using g.hH.1.base.1
  have u1 : ∀ (t : Fin g.l → _) Q Q', (intertwining_matrix_structure_valuation_embedding_lifting g.H g.H₀ Q ∧ ∀ j, Q (b j) (t j) = 1) → (intertwining_matrix_structure_valuation_embedding_lifting g.H g.H₀ Q' ∧ ∀ j, Q' (b j) (t j) = 1) → Q = Q' :=
    fun t Q Q' a a' => a.1.is_lift_unique a'.1 hb a.2 a'.2
  have double_submodule_via_product : ∀ (t : Fin g.l → _) Q (σ : fixed_weight_structure), (intertwining_matrix_structure_valuation_embedding_lifting g.H g.H₀ Q ∧ ∀ j, Q (b j) (t j) = 1) → intertwining_matrix_structure_valuation_embedding_lifting g.H g.H₀ (Q.map σ) ∧ ∀ j, Q.map σ (b j) (t j) = 1 :=
    fun t Q σ a => ⟨a.1.map σ, fun j => (congrArg σ (a.2 j)).trans (map_one σ)⟩
  obtain ⟨c₁, _, h₁⟩ := reduce_mod_p_from_bounded_denominators w (fun (t : Fin g.l → _) Q => intertwining_matrix_structure_valuation_embedding_lifting g.H g.H₀ Q ∧ ∀ j, Q (b j) (t j) = 1) fun t Q a =>
    Q_bounded_denominators norm_bound_hyp.weight_function_sieve_bilinear_intersection_axioms norm_bound_hyp.2.2.1 hT.1 a.1 hb a.2
  obtain ⟨c₂, _, h₂⟩ := reduce_mod_p_from_bounded_denominators w (fun (t : Fin g.l → _) (S : Matrix (Fin D.n) (Fin g.s.N) ℂ) =>
      ∃ Q, (intertwining_matrix_structure_valuation_embedding_lifting g.H g.H₀ Q ∧ ∀ j, Q (b j) (t j) = 1) ∧ Q * S = 1 ∧ local_chart_structure_nonvanishing_interpolation g.H₀.L (S * Q))
    fun t S ⟨Q, a, c, d⟩ => inverse_Q_bounded_denominators norm_bound_hyp.2.2.1 hT.1 a.1 (Q_bounded_denominators norm_bound_hyp.weight_function_sieve_bilinear_intersection_axioms norm_bound_hyp.2.2.1 hT.1 a.1 hb a.2) c d
  obtain ⟨c₃, _ : c₃ ≤ fast_growing_bounds_algebraic.algebraic_group_decomposition.product_dimension_structure R₀ 31, -, h₃⟩ := fast_growing_bounds_algebraic.algebraic_group_decomposition.norm_bound_via_real_span w D C g ite_choice R₀ norm_bound_hyp
  refine ⟨c₁ + c₂ + c₃ + 1, by beta_reduce; omega, by omega, ?_⟩
  clear hT norm_bound_hyp
  refine And.right (a := True) ⟨trivial, fun p _ e u l => ?_⟩
  have s : good_tuple_structure_polynomial_representation_and_determinant_solvers e := ⟨w, all_data_admit_good_polynomial_valuation_embedding_lifting_3 D C e.tolocal_data_structure_weight_decomposition_proximity, (h₃ p e u (by omega)).1⟩
  subst u
  obtain ⟨-, -, -, -, ⟨i, ci, -⟩, -⟩ := e.M_of.gamma_component_divisibility
  obtain ⟨a, ha, x, E, on⟩ := e.full_system_cond.cover 1 D.y₀ (Nat.coprime_one_left p) ⟨i, ci⟩
  obtain ⟨g, g1, f, q, t, ht⟩ := s.d.product_sum_eval diagonalization_by_weight_action_algebraic_group_decomposition_2 ((frame_iff_frame_at_point (s := e.toapprox_condition_A)).1 (a.fr x _ E on).2.1) hb
  obtain ⟨Q, hQ⟩ := h₁ p e.toLoc (by omega) t _ ⟨q, ht⟩
  obtain ⟨S', e1, cd⟩ := q.main_result
  obtain ⟨S, rfl⟩ := h₂ p e.toLoc (by omega) t S' ⟨_, ⟨q, ht⟩, e1, cd⟩
  obtain ⟨P, P', p1, p2⟩ := s.P
  have hF : matrix_to_complex e (Q * P') = g * E := by rw [transform_mul_action, p2, show matrix_to_complex e Q = _ from hQ, Matrix.mul_assoc, s.d.r, Matrix.mul_one]
  have sF := u1 t _ _ (double_submodule_via_product t _ e.v.σ ⟨q, ht⟩) ⟨q, ht⟩
  obtain ⟨g', g2, e2⟩ := differential_order.G_has_inverses (H_satisfies_conditions e.hH.1).1.tohypothesis_structure_nonzero_weights g1
  have hE : E = g' * matrix_to_complex e (Q * P') := by rw [hF, ← Matrix.mul_assoc, mul_eq_one_comm.1 e2, Matrix.one_mul]
  rw [← hF] at f q e1 cd sF
  refine ⟨Q * P', ?_⟩
  clear hF hQ ht h₁ h₂ h₃ u1 double_submodule_via_product
  generalize Q * P' = F at *
  obtain ⟨V, index_map_apply⟩ := q.index_map_apply
  obtain ⟨dl, ν', u', height_bound_transfer_abstract, mu⟩ := s.filter_mul_step f q index_map_apply
  refine ⟨⟨frame_iff_frame_at_point.2 f, matrix_map_injective ?_, fun a m => s.d.e_mul_vx_in_eigenspace q (M.maps_into (coe_mem_real_span m))⟩, ⟨P * S, matrix_map_injective ?_, fun d α hk => ?_⟩, fun L a' m x y E' o => ?_, dl,
    fun N τ ⟨h, t, hk, m, z⟩ => ?_, fun N ν extract_witness_from_existential_bounded_field_degree_framework => ?_⟩
  · rw [Matrix.map_mul, s.reindexed_product_function.1] at sF
    rw [← Matrix.mul_one (matrix_to_complex e F), ← s.d.r, ← Matrix.mul_assoc, ← sF, Matrix.mul_assoc, s.d.r, Matrix.mul_one]
    exact Matrix.ext fun i j => embedding_frobenius_equivariance _ _
  · rw [transform_mul_action, transform_mul_action, p1, ← Matrix.mul_assoc]
    exact e1.trans (Matrix.map_one _ (map_zero (twist_map e.toLoc)) (map_one (twist_map e.toLoc))).symm
  · have c := cd.matrix_conjugate s.d.homogenize_with_none s.d.r
    rw [mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, s.d.r, Matrix.mul_one, ← Matrix.mul_assoc] at c
    rw [transform_mul_action, transform_mul_action, p1]
    rw [Matrix.mul_assoc] at e1
    change Commute _ (e.P₀ * S.map (twist_map e.toLoc) * matrix_to_complex e F)
    generalize e.P₀ * S.map (twist_map e.toLoc) = T at *
    have k : ∀ d β, multiplier_structure D D d β → T * matrix_to_complex e F * le_pow_base_bound β * (T * matrix_to_complex e F) = T * matrix_to_complex e F * le_pow_base_bound β := fun d β hk => ext_iff_mulVec.2 fun x => by
      have := (f.ker _).2 (annihilator_preserved_under_exponential hk ((f.ker ((T * matrix_to_complex e F) *ᵥ x - x)).1 (by
        rw [mulVec_sub, mulVec_mulVec, ← Matrix.mul_assoc, e1, Matrix.one_mul, sub_self])))
      rw [mulVec_sub, mulVec_sub, sub_eq_zero] at this
      simp only [← mulVec_mulVec] at this ⊢
      rw [this]
    have matrix_right_inverse := k _ _ (norm_one_is_unit one_pos)
    have matrix_left_inverse := k _ _ hk
    have unit_shift_lemma := k _ _ (inv_integral_extension_automorphism hk)
    rw [one_integral_extension_automorphism, mul_one] at matrix_right_inverse
    generalize T * matrix_to_complex e F = π at *
    have := local_chart_structure_nonvanishing_interpolation.integrable_zero_2 (M_nonsingular D.mem) (fun y => (c.matrix_conjugate (k_implies_diagonal_condition hk) (unit_mul_inv_eq_one_sieve_and_relation_foundation hk) y).sub_left (c y)) (by
      linear_combination (norm := noncomm_ring) le_pow_base_bound α * π * norm_of_unit_mul_inv_eq_one hk * π * le_pow_base_bound α⁻¹ + le_pow_base_bound α * matrix_right_inverse * le_pow_base_bound α⁻¹ - le_pow_base_bound α * unit_shift_lemma - matrix_left_inverse * le_pow_base_bound α⁻¹ - π * unit_mul_inv_eq_one_sieve_and_relation_foundation hk + matrix_right_inverse)
    change le_pow_base_bound α * π = π * le_pow_base_bound α
    linear_combination (norm := noncomm_ring) this * le_pow_base_bound α - le_pow_base_bound α * π * norm_of_unit_mul_inv_eq_one hk
  · obtain ⟨g₂, double_poly_map, rfl⟩ := e.full_system_cond.property_downward _ _ a ha a' m _ _ _ _ _ _ on o
    exact ⟨_, mul_mem double_poly_map g2, by rw [Matrix.mul_assoc, ← hE]⟩
  · obtain ⟨ν, u, dg⟩ := s.digit_weighted_with_piecewise_gamma hk t.2.1
    have extract_witness_from_existential_bounded_field_degree_framework : ∀ i, |e.H.wt i ⬝ᵥ V *ᵥ ν| ≤ N := fun i => let ⟨j, a⟩ := q.row i; index_map_apply.dot_product a ν ▸ s.extract_witness_from_existential_bounded_field_degree_framework dg hk j
    obtain ⟨t', t1, t2⟩ := dg.fin index_map_apply s.d.un height_bound_transfer_abstract mu extract_witness_from_existential_bounded_field_degree_framework
    exact ⟨s.identity_lift_in_equivalence_class dg t (M.span_equals ▸ m) z, _, t', t1, extract_witness_from_existential_bounded_field_degree_framework, t2⟩
  · obtain ⟨w_measure, rfl, z, y, co, z'⟩ := q.lift index_map_apply ν
    have m := (s.d.eval_shift_hom _).2 (neg_mem co.1)
    obtain ⟨τ, t⟩ := e.M_of.zero_t _ (M.span_equals ▸ m) fun x l o a => by
      obtain ⟨j, r⟩ := Function.ne_iff.1 (show e.P₀⁻¹ *ᵥ x ≠ 0 from fun r => o (by rw [← s.d.int_to_real_add_hom x, r, mulVec_zero]))
      have := congrFun (congrArg (e.P₀⁻¹ *ᵥ ·) a) j
      simp only [← b_eq_ad_mul_vec, s.d.homogenize_with_none.action_preserves_membership s.d.r _ _, s.d.tower_10_pow_100, bilinear_on_kernel (neg_mem co.1), mulVec_smul, Pi.smul_apply, smul_eq_mul] at this
      exact ⟨_, by rw [← mul_right_cancel₀ r this, map_neg, co.2, ← Int.cast_neg]⟩
    obtain ⟨j, hk⟩ := t.1
    obtain ⟨ν, u, dg⟩ := s.digit_weighted_with_piecewise_gamma hk t.2.1
    obtain rfl : ν = w_measure := weight_dot_product_injective s.d.σ fun j => (s.val dg t m (by rw [s.d.tower_10_pow_100, map_neg, co.2, ← Int.cast_neg])).trans (neg_neg _)
    obtain ⟨t', t1, t2⟩ := dg.fin index_map_apply s.d.un height_bound_transfer_abstract mu extract_witness_from_existential_bounded_field_degree_framework
    refine ⟨τ, t', t1, ⟨_, t, s.mul_preservation dg hk fun j => ?_, M.span_equals ▸ m, fun x a => ?_⟩, t2⟩
    · by_cases! o : ∃ i, (matrix_to_complex e F * e.P₀) i j ≠ 0
      · exact o.elim fun i a => index_map_apply.dot_product a ν ▸ extract_witness_from_existential_bounded_field_degree_framework i
      · rw [z j (funext fun i => by simpa using o i)]; simp
    · rw [← s.d.int_to_real_add_hom x, ← b_eq_ad_mul_vec, ← s.d.homogenize_with_none, map_neg, LinearMap.neg_apply, z' _ (by rw [← mulVec_mulVec, s.d.int_to_real_add_hom, (f.ker x).2 a]), neg_zero, mulVec_zero]
end almost_complex_lattice_automorphic.pade_approximation_main.valuation_embedding_lifting
namespace almost_complex_lattice_automorphic.pade_approximation_main.valuation_embedding_lifting
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.algebraic_group_decomposition filtration_structure_module_map_teichmuller_2 filtration_structure_module_map_teichmuller_2.K filtration_structure_module_map_teichmuller_2.A Complex IsLocalRing Filter
open almost_complex_lattice_automorphic.LT.A hiding le_pow_base_bound one_integral_extension_automorphism mul_integral_extension_automorphism_4 map_q_matrix_injective 
open frobenius_lift_framework (graded_structure)
open differential_order (prod_pow_units diagonal_torus_element_root_group_frobenius)
open matrix_degree_bounded (le_pow_base_bound transpose_2 multiplier_structure renaming_disjoint_prop)
open fast_growing_bounds_algebraic.algebraic_group_decomposition (tower_base_case_bounds exists_bound_for_factorial_invertibility exists_bound_for_two_properties reduce_mod_p_from_bounded_denominators inverse_matrix_localization_bound exists_separating_weight_vector exists_nonvanishing_exponent_vector Q_bounded_denominators inverse_Q_bounded_denominators projection_bounded_denominators)
theorem _root_.fast_growing_bounds_algebraic.algebraic_group_decomposition.unnamed_valuation_embedding_lifting_3 (w : loc_global_hypotheses) : fast_growing_bounds_algebraic.algebraic_group_decomposition.bounded_prime_existence (fast_growing_bounds_algebraic.algebraic_group_decomposition.product_dimension_structure · 33) global_element_property rfl := fun D C g ite_choice R₀ norm_bound_hyp => by
  have hT := tower_base_case_bounds norm_bound_hyp.1
  have option_degree_weight := congruence_adic_lifting.trivial_proposition_congruence_adic_lifting w
  have conditional_select := congruence_adic_lifting.galois_fixed_matrix_factorization_from_countable_subfield a_le_t_minus_invR_times_J_t_eq_one
  have property_embedding_monotone_in_R := valuation_embedding_lifting.ite_choice
  have rk := property_from_f_structure a_le_t_minus_invR_times_J_t_eq_one
  classical
  have d := all_data_admit_good_polynomial_valuation_embedding_lifting_3 D C g
  choose! op m ν hc using fun o (f : g.H₀.wt o ≠ 0) => d.σ.sub_module_action_property f
  choose h hh using fun o => weight_condition_existence d.σ (ν o)
  obtain ⟨c₁, _, h₁⟩ := reduce_mod_p_from_bounded_denominators w (fun (J : Finset _) π => local_chart_structure_nonvanishing_interpolation g.H.L π ∧ ∀ i, g.H.wt i ≠ 0 → π *ᵥ prime_bound i = if i ∈ J then prime_bound i else 0)
    fun J π a => projection_bounded_denominators norm_bound_hyp.weight_function_sieve_bilinear_intersection_axioms hT.1 g.hH.1 a.1 a.2
  obtain ⟨c₂, _ : c₂ ≤ fast_growing_bounds_algebraic.algebraic_group_decomposition.product_dimension_structure R₀ 31, -, h₂⟩ := fast_growing_bounds_algebraic.algebraic_group_decomposition.norm_bound_via_real_span w D C g ite_choice R₀ norm_bound_hyp
  obtain ⟨c₃, _ : c₃ ≤ fast_growing_bounds_algebraic.algebraic_group_decomposition.product_dimension_structure R₀ 32, -, h₃⟩ := fast_growing_bounds_algebraic.algebraic_group_decomposition.p_adic_norm_formula w D C g ite_choice R₀ norm_bound_hyp
  obtain ⟨ν₁, c₄, _, h₄⟩ := exists_nonvanishing_exponent_vector norm_bound_hyp.2.2.1 hT.1 d.σ hc
  obtain ⟨h_witness_32, _, -, h₅, -⟩ := exists_bound_for_factorial_invertibility d.σ norm_bound_hyp.2.2.1 hT.1
  refine ⟨c₁ + c₂ + c₃ + c₄ + h_witness_32 + 8, by beta_reduce; omega, by omega, ?_⟩
  clear hT norm_bound_hyp
  refine And.right (a := True) ⟨trivial, fun p _ e u l F etale_and_subring i f theta_specialization => ?_⟩
  obtain ⟨a1, a2⟩ := h₂ p e u (by omega)
  have nm : seminorm_structure e := h₃ p e u (by omega)
  subst u
  have t : good_tuple_structure_polynomial_representation_and_determinant_solvers e := ⟨w, d, a1⟩
  replace d := t.d
  replace h₄ := fun a b => h₄ a b _ p e.v.hp.1 (by omega) (prime_maps_to_zero_residue w e.toLoc)
  have fr := (frame_iff_frame_at_point (s := e.toapprox_condition_A)).1 etale_and_subring.fr.1
  have q := d.frame_implies_compatibility fr etale_and_subring.fr.2.2
  obtain ⟨V, index_map_apply⟩ := q.index_map_apply
  obtain ⟨k, a₀⟩ := q.row i
  have f₀ := q.char_zero_cancellation a₀ f
  obtain ⟨s, r, global_lift_condition, galois_span⟩ := d.jet_universe_contains_special_set (fun o f => (property_embedding_monotone_in_R D _ _ _ _ ite_choice d o f).2) ⟨d.σ, hc, hh, by simp, by simp⟩ f₀
  obtain ⟨⟨σ₁, implies_E⟩, W, w_of_EE_identity, w_of_WEx_identity, W_cubed_zero⟩ := property_embedding_monotone_in_R D _ _ _ _ ite_choice d k f₀
  obtain ⟨k₁, r₁⟩ := d.exists_equivalence_x σ₁ k
  have f₁ := (d.sj σ₁).nonzero_weight_reflects_from_H0 r₁ f₀
  obtain ⟨T, bilinear_rank, hT⟩ := rk D _ _ _ _ s op m ν h k₁ d r f₁ (fun z => implies_E (by rw [d.nonzero_entry_gives_eigenvector_relation r₁ f₀, map_smul, z, smul_zero])) fun a =>
    (galois_span a).trans ⟨fun ⟨_, u⟩ => ⟨_, d.relation_transitivity_transition_matrix_eigenspace u (d.relation_symmetry_transition_matrix_eigenspace r₁ f₀) f₁⟩, fun ⟨_, u⟩ => ⟨_, d.relation_transitivity_transition_matrix_eigenspace u r₁ f₀⟩⟩
  obtain ⟨π, cd, h_valuation_lt_one, h_pi_prop, h_frob_complement⟩ := existence_of_commuting_projection (determinant_nat_abs e.hH.1) (W := W.map (matrix_to_complex e F).mulVecLin) (by
    rintro x _ ⟨y, u, rfl⟩
    obtain ⟨x, rfl⟩ := fr.surjectivity_alpha x
    exact ⟨_, w_of_EE_identity x y u, fr.lm x y⟩)
  obtain ⟨π, rfl⟩ := h₁ p e.toLoc (by omega) (Finset.univ.filter fun j => π *ᵥ prime_bound j = prime_bound j) π ⟨cd, fun j u => by
    split_ifs with a
    · exact (Finset.mem_filter.1 a).2
    have b := h_pi_prop _ (h_valuation_lt_one (prime_bound j))
    conv_lhs at b => rw [cd.vec_single_of_vanishing e.hH.1 u, mulVec_smul]
    exact by_contra fun z => a (Finset.mem_filter.2 ⟨Finset.mem_univ _, by
      rw [cd.vec_single_of_vanishing e.hH.1 u, smul_left_injective ℂ z (b.trans (one_smul _ _).symm), one_smul]⟩)⟩
  have perm_cond_apply : ∀ j a, twist_map e.toLoc ((π *ᵥ Pi.single j 1) a) = (π.map (twist_map e.toLoc) *ᵥ prime_bound j) a := fun j a => by simp
  have A_factorial_bound : idempotent_projection_properties e.H π i := ⟨matrix_map_injective ((transform_mul_action _ _).trans (ext_iff_mulVec.2 fun x => (mulVec_mulVec _ _ _).symm.trans (h_pi_prop _ (h_valuation_lt_one x)))),
    fun y => matrix_map_injective (by
      rw [transform_mul_action, transform_mul_action, show matrix_to_complex e (ad e.H.L e.W y) = ad e.H.L ℂ (twist_map e.toLoc ∘ y) from Matrix.ext fun a b =>
        show twist_map e.toLoc _ = _ by simp [ad, Matrix.sum_apply]]
      exact (cd _).eq), funext fun a => twist_map_injective e.toLoc (by
        rw [perm_cond_apply, h_pi_prop _ ((Submodule.smul_mem_iff _ a₀).1 ⟨_, w_of_WEx_identity, (mulVec_mulVec _ _ _).trans (q.vec_single_of_vanishing a₀ f)⟩)]
        by_cases b : a = i <;> simp [b])⟩
  obtain ⟨h_q, integer_matrix_one, total_scale⟩ := (option_degree_weight.2 p e.toLoc (by omega)).2.2
  obtain ⟨two, iterated_power_tower_bounded_height_finiteness⟩ := (residue_ne_zero_iff_isUnit (2 : e.W)).1 (by
    simpa [map_ofNat] using char_p_nonzero_int_mod_p e.v.hp.1 (prime_maps_to_zero_residue w e.toLoc) two_ne_zero (by omega))
  have int_to_real_matrix_map : ∀ (j : ℤ), residue e.W (two ^ j).1 = 2 ^ j ∧ e.sigma_on_W (two ^ j).1 = (two ^ j).1 := fun j =>
    ⟨by rw [← map_ofNat (residue e.W) 2, ← iterated_power_tower_bounded_height_finiteness]; exact (congrArg Units.val (map_zpow (Units.map (residue e.W : e.W →* ResidueField e.W)) two j)).trans
          (Units.val_zpow_eq_zpow_val _ _),
      congrArg Units.val ((map_zpow (Units.map (e.sigma_on_W : e.W →* e.W)) two j).trans (congrArg (· ^ j) (Units.ext (by simp [iterated_power_tower_bounded_height_finiteness, map_ofNat]))))⟩
  obtain ⟨y, Y_main, g, g1, ζ, ε, one_le_y_x, y2, e1, e2⟩ := t.one_point_case_split_teichmuller_lift_aggregation r galois_span global_lift_condition option_degree_weight (by omega) (fun o u => (h₅ (r.matrix_block_embedding o (r.scaling_factor_existence o u))).trans_lt (by omega))
    (fun o => if o = k then h_q else two ^ (e.H₀.wt o ⬝ᵥ ν₁)) (fun o => if o = k then -1 else 1) (fun o u => by
      split_ifs
      · exact ⟨by simpa using integer_matrix_one, fun z => ((total_scale 4 fun a => by have := Int.le_of_dvd four_pos a; omega).map (residue e.W)).ne_zero (by
          simp [zpow_ofNat, z])⟩
      have : e2_matrix_product e.H₀ ν (o, op o, ∅, 1) = (4 : ℤ) • e.H₀.wt o := by rw [e2_matrix_product, (r.matrix_block_embedding o (r.scaling_factor_existence o u)).neg_2, Finset.sum_empty]; module
      exact ⟨by simpa using (int_to_real_matrix_map _).2, fun z => h₄ _ (this ▸ smul_ne_zero four_ne_zero (r.scaling_factor_existence o u)) (by
        rw [← z, (int_to_real_matrix_map _).1, ← zpow_natCast, ← _root_.zpow_mul, mul_comm]; exact congrArg _ (this ▸ smul_dotProduct _ _ _))⟩) a2
  obtain ⟨θ₁, u₁, -, bound_iterated, k_leq_R_bound, card_le_two_pow_T, block_matrix_assembly, le_two_pow_T, -⟩ := t.coefficient_true_branch r galois_span global_lift_condition hT nm (w_measure := (2 : ℤ) • ν₁ - ∑ o ∈ s, (e.H₀.wt o ⬝ᵥ ν₁) • ν o) (fun a σ u => by
    obtain ⟨o, v, b⟩ := (galois_span a).2 ⟨σ, u⟩
    have : e.H₀.wt o ⬝ᵥ ((2 : ℤ) • ν₁ - ∑ o ∈ s, (e.H₀.wt o ⬝ᵥ ν₁) • ν o) = 0 := by
      rw [dotProduct_sub, dotProduct_sum, Finset.sum_eq_single_of_mem o v fun o' a b => by rw [dotProduct_smul, r.dot_product v a b.symm, smul_zero],
        dotProduct_smul, dotProduct_smul, (r.matrix_block_embedding o (r.scaling_factor_existence o v)).two, smul_eq_mul, smul_eq_mul, mul_comm, sub_self]
    rcases b with rfl | rfl
    exacts [this, by rw [(r.matrix_block_embedding o (r.scaling_factor_existence o v)).neg_2, neg_dotProduct, this, neg_zero]]) (b := two) (by simp [iterated_power_tower_bounded_height_finiteness, map_ofNat])
  obtain ⟨s1, s2, cancellation_mod_three⟩ := inst_mem_setOf w e.toLoc r global_lift_condition (by omega) h₄ (ε := ε) (ζ := ζ) k_leq_R_bound (fun v => ((residue_eq_iff_congruent_mod_p w e.toLoc).2 (card_le_two_pow_T v)).trans (int_to_real_matrix_map _).1) block_matrix_assembly total_scale
    (fun o u b => by simpa [b, (int_to_real_matrix_map _).1] using e1 o u) (by simpa using e1 k global_lift_condition)
  have γ := (H_satisfies_conditions d.σ).1
  obtain ⟨g', g2, gg⟩ := differential_order.U_has_inverses γ.tohypothesis_structure_nonzero_weights g1
  have le : U e.H₀ e.w.V.toSubring {v | ∃ a σ, respects_quadratic_scaling e.P₀ σ a k ∧ e.H₀.wt a = v} ≤ G e.H₀ ⊤ e.w.V.toSubring :=
    upper_monotone_in_level fun i a _ _ c => root_elem_in_group_G a (AddSubgroup.mem_top _) c
  have lm := d.homogenize_with_none.mul (bilinear_intertwine_iff_adjoint.2 (γ.G_is_in_domain (le g1)).2)
  have pp : e.P₀ * g * (g' * e.P₀⁻¹) = 1 := differential_order.product_of_inverses d.r gg
  have h_idempotent_5 := mul_eq_one_comm.1 pp
  have submonoid_element_is_nonsingular := fun σ => proportional_entries_from r lm pp (fun o => Units.map (twist_map e.toLoc : e.W →* ℂ) (ζ o)) fun o u => by simpa using e2 σ o u
  rw [show diagonal _ = matrix_to_complex e (diagonal_torus_element_root_group_frobenius e.H₀ fun j => ∏ o ∈ s, ζ o ^ ν o j) by
    rw [frobenius_commutes_with_construction, diagonal_torus_element_root_group_frobenius]; simp only [map_prod, map_zpow, character_product_evaluation_formula]] at submonoid_element_is_nonsingular
  have ra' : ∀ σ : fixed_weight_structure, (e.P₀ * g * matrix_to_complex e (diagonal_torus_element_root_group_frobenius e.H₀ (u₁ * fun j => ∏ o ∈ s, ζ o ^ ν o j)) * (g' * e.P₀⁻¹)).map σ =
      e.P₀ * g * matrix_to_complex e (diagonal_torus_element_root_group_frobenius e.H₀ (u₁ * fun j => ∏ o ∈ s, ζ o ^ ν o j)) * (g' * e.P₀⁻¹) := fun σ => by
    rw [← differential_order.diagonal_mul_2, transform_mul_action, ← mul_assoc (_ * g), mul_assoc _ g, ← (le_two_pow_T g g1).eq, ← mul_assoc e.P₀, ← bound_iterated, mul_assoc (le_pow_base_bound θ₁), mul_assoc (le_pow_base_bound θ₁),
      mul_assoc (le_pow_base_bound θ₁), Matrix.map_mul, submonoid_element_is_nonsingular, show (le_pow_base_bound θ₁).map σ = le_pow_base_bound θ₁ from Matrix.ext fun i j => map_ratCast σ (θ₁ i j)]
  generalize (u₁ * fun j => ∏ o ∈ s, ζ o ^ ν o j) = u at *
  have c := t.matrix_eq_entrywise (A := e.w.V.toSubring) (embedding_image_in_valuation_ring e.toLoc)
  have inv_gamma_mul_eq_one : IsUnit (2 : e.w.V.toSubring) := map_ofNat e.ι 2 ▸ (iterated_power_tower_bounded_height_finiteness ▸ two.isUnit).map e.ι
  have en : ∀ u i j, (e.P₀ * g * matrix_to_complex e (diagonal_torus_element_root_group_frobenius e.H₀ u) * (g' * e.P₀⁻¹)) i j ∈ e.w.V.toSubring := fun u =>
    matrix_mul_subring (matrix_mul_subring (matrix_mul_subring c.1 (G_entries_in_A inv_gamma_mul_eq_one (le g1))) fun _ _ => embedding_image_in_valuation_ring e.toLoc _) (matrix_mul_subring (G_entries_in_A inv_gamma_mul_eq_one (le g2)) c.2)
  obtain ⟨θ', t1, t2, sum_bounded_by_next_growth⟩ := conditional_select D p e.w _ _ y Y_main e.v.hp.1 (bilinear_intertwine_iff_adjoint.1 ((lm.mul (bilinear_intertwine_iff_adjoint.2 (frobenius_commutes_with_construction e.H₀ u ▸ differential_order.diagonal_is_weyl_group_element _))).mul (lm.action_preserves_membership pp))) (by
    rw [mul_assoc, mul_assoc, mul_assoc (_ * g), ← mul_assoc (g' * _), h_idempotent_5, one_mul, ← mul_assoc (matrix_to_complex e _), ← transform_mul_action, differential_order.diagonal_inv,
      show matrix_to_complex e (1 : sq_matrix D.n e.W) = 1 from map_one (twist_map e.toLoc).mapMatrix, one_mul, pp]) ra' (by
    rw [one_le_y_x, mulVec_mulVec _ e.P₀, ← mulVec_mulVec _ _ (g' * _), mulVec_mulVec _ (g' * _), h_idempotent_5, one_mulVec, ← mulVec_mulVec, frobenius_commutes_with_construction,
      unit_action_trivial_on_fixed_points (d.action_preserves_C (M.maps_into e.tower_one_lower_bound.1.2.2))]) fun i j => ⟨en u i j, en u⁻¹ i j⟩
  obtain ⟨g₀, eta2_over_eta3_cubed, analytic_zeta_polynomial_dependence_result⟩ := q.weighted_product_sum (upper_monotone_in_level (fun i a b _ _ => root_elem_in_unipotent a b (Subring.mem_top _)) g2)
  have integer_null_vector_existence_result : g₀ * matrix_to_complex e F = matrix_to_complex e F * (e.P₀ * (g' * e.P₀⁻¹)) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, analytic_zeta_polynomial_dependence_result, Matrix.mul_assoc, Matrix.mul_assoc, d.r, Matrix.mul_one]
  have trace_sequence : ∀ u, matrix_to_complex e F * e.P₀ * matrix_to_complex e (diagonal_torus_element_root_group_frobenius e.H₀ u) = matrix_to_complex e (diagonal_torus_element_root_group_frobenius e.H fun k => prod_pow_units u (V k)) * (matrix_to_complex e F * e.P₀) := fun u => by
    rw [frobenius_commutes_with_construction, frobenius_commutes_with_construction, index_map_apply.diagonal_torus_element_root_group_frobenius]
    exact congrArg (diagonal_torus_element_root_group_frobenius e.H · * _) (funext fun k => Units.ext (commutes_with_ring_hom_valuation_embedding_lifting_2 _ _ _).symm)
  obtain ⟨i', m', ν', ci⟩ := e.hH.1.sub_module_action_property f
  clear h₁ h₂ h₃ h₄ a1 a2 e1 e2 submonoid_element_is_nonsingular ra' en c bound_iterated k_leq_R_bound card_le_two_pow_T block_matrix_assembly le_two_pow_T int_to_real_matrix_map hc hh
  refine ⟨T, θ', fun j => (prod_pow_units u (e.H.wt j ᵥ* V)).1, π, y, ⟨Y_main, toR_mem_span_toR.2 fun φ => ?_⟩, g₀, eta2_over_eta3_cubed, bilinear_rank, A_factorial_bound, ⟨t2, sum_bounded_by_next_growth, frame_iff_frame_at_point.2 (fr.matrix_conjugate ((H_satisfies_conditions e.hH.1).1.G_is_in_domain eta2_over_eta3_cubed)
    (bilinear_intertwine_iff_adjoint.1 (lm.mul (d.homogenize_with_none.action_preserves_membership d.r))) (by rw [mul_assoc, ← mul_assoc _ e.P₀, d.p_lifts_to_ring, one_mul, pp]) (by simp only [one_le_y_x, ← mulVec_mulVec]) integer_null_vector_existence_result), ?_,
      fun a b ne => ?_, fun a z => by simp [z, differential_order.prod_pow_units_at_zero_equals_one], fun a => ?_⟩, ⟨i, A_factorial_bound, by simpa only [← index_map_apply i k a₀] using cancellation_mod_three⟩, fun ν₂ b proj_second_component block_extract_lower_right => ?_⟩
  · convert lie_algebra_galois_descent.1 (hT ▸ y2) (φ.comp (reLm.restrictScalars ℚ)) using 1
    exact funext fun j => by simp [unit_conjugate]
  · rw [integer_null_vector_existence_result, t1, Matrix.mul_assoc, mul_assoc, mul_assoc (_ * g), ← mul_assoc (g' * _), h_idempotent_5, one_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, trace_sequence]
    simp only [diagonal_torus_element_root_group_frobenius, unit_product_matrix_commute, Matrix.mul_assoc]
  · obtain ⟨a', x1⟩ := q.row a
    obtain ⟨b', c0_prime_bound⟩ := q.row b
    simpa only [← index_map_apply _ _ x1, ← index_map_apply _ _ c0_prime_bound] using s2 a' b' fun z => ne (q.weight_preservation_under_Q x1 c0_prime_bound z)
  · obtain ⟨b, x1⟩ := e.hH.1.std_transform_preserves_range ci ⟨a, rfl⟩
    refine ⟨b, ?_, Fin.ext (Int.natCast_inj.1 ?_)⟩
    · beta_reduce
      rw [s1, x1, reflection_map_apply_x, sub_vecMul, smul_vecMul, ← index_map_apply i k a₀, ← dotProduct_mulVec, q.block_to_move_alt index_map_apply a₀ ci (r.matrix_block_embedding k f₀)]
    · rw [← e.hH.2.2, ← e.hH.2.2, x1, reduce_dot_product, theta_specialization, mul_zero, sub_zero]
  obtain ⟨w_measure, rfl, x1, -⟩ := q.lift index_map_apply ν₂
  obtain ⟨θ, v, v1, v2, v3, bound_g_by_beta_J, -, height_one_spectrum_at_five, v6, colon_bound_2⟩ := t.coefficient_true_branch r galois_span global_lift_condition hT nm (w_measure := w_measure) (fun a σ u => by
    have x0 := (index_map_apply.dot_product a₀ w_measure).trans proj_second_component.1
    rcases W_cubed_zero σ with ⟨o, z, c0_prime_bound, n0_times_c0_cubed_bound⟩ | c0_prime_bound
    · obtain rfl := d.relation_index_uniqueness u (d.v_implies_w_condition n0_times_c0_cubed_bound) f₀
      exact c0_prime_bound.elim (fun c0_prime_bound => c0_prime_bound ▸ x0) fun c0_prime_bound => by rw [differential_order.weight_dot_product_negation c0_prime_bound, x0, neg_zero]
    by_cases! o : ∃ j, (matrix_to_complex e F * e.P₀) j a ≠ 0
    · obtain ⟨j, o⟩ := o
      refine (index_map_apply.dot_product o w_measure).trans (proj_second_component.2 j (funext fun b => twist_map_injective e.toLoc ((perm_cond_apply j b).trans ((congrFun (h_frob_complement _ ?_) b).trans (map_zero _).symm))))
      rintro _ ⟨z, n0_times_c0_cubed_bound, rfl⟩
      have := fr.lm (S σ (e.P₀ *ᵥ prime_bound k)) z
      rw [c0_prime_bound z n0_times_c0_cubed_bound, mulVec_zero, d.nonzero_entry_gives_eigenvector_relation u f₀, mulVec_smul, mulVec_mulVec, q.vec_single_of_vanishing o (q.nonzero_weight_reflects_from_H0 o ((d.sj σ).nonzero_weight_reflects_from_H0 u f₀)), smul_smul, map_smul,
        LinearMap.smul_apply] at this
      exact (smul_eq_zero.1 this.symm).resolve_left (mul_ne_zero u o)
    · exact x1 a (funext fun j => by simpa using o j)) block_extract_lower_right
  refine ⟨θ, _, poly_size_bound (u := fun k => prod_pow_units v (V k)) fun k => fixed_by_ring_hom v3 _, v1, ?_, fun a a' => ?_, map_q_matrix_injective ?_, v6, colon_bound_2⟩
  · rw [← Matrix.mul_one (_ * le_pow_base_bound θ), ← d.r, ← Matrix.mul_assoc, Matrix.mul_assoc _ (le_pow_base_bound θ), v2, ← Matrix.mul_assoc, trace_sequence, transform_mul_action, Matrix.mul_assoc,
      Matrix.mul_assoc, d.r, Matrix.mul_one]
  · rw [diagonal_torus_element_root_group_frobenius, graded_structure.nat_poly_bound_growth_bound_predicates, diagonal_sub, diagonal_apply, pow_one, Ideal.mem_span_singleton]
    split_ifs
    exacts [by rw [unit_product_matrix_commute, dotProduct_mulVec]; exact bound_g_by_beta_J _, dvd_zero _]
  · have c0_prime_bound : le_pow_base_bound θ = e.P₀ * matrix_to_complex e (diagonal_torus_element_root_group_frobenius e.H₀ v) * e.P₀⁻¹ := by rw [← v2, mul_assoc, d.r, mul_one]
    have n0_times_c0_cubed_bound : Commute (matrix_to_complex e (diagonal_torus_element_root_group_frobenius e.H₀ v)) (matrix_to_complex e (diagonal_torus_element_root_group_frobenius e.H₀ u)) := by
      change _ * _ = _ * _
      rw [← transform_mul_action, ← transform_mul_action, differential_order.diagonal_mul_2, differential_order.diagonal_mul_2, mul_comm]
    have delta_le_v0_times_two_pow_T := (((height_one_spectrum_at_five g g1).mul_right n0_times_c0_cubed_bound).mul_right (height_one_spectrum_at_five g' g2)).eq
    rw [mul_integral_extension_automorphism_4, mul_integral_extension_automorphism_4, t1, c0_prime_bound]
    linear_combination (norm := noncomm_ring) e.P₀ * delta_le_v0_times_two_pow_T * e.P₀⁻¹            + e.P₀ * matrix_to_complex e (diagonal_torus_element_root_group_frobenius e.H₀ v) * d.p_lifts_to_ring * g * matrix_to_complex e (diagonal_torus_element_root_group_frobenius e.H₀ u) * g' * e.P₀⁻¹ -
      e.P₀ * g * matrix_to_complex e (diagonal_torus_element_root_group_frobenius e.H₀ u) * g' * d.p_lifts_to_ring * matrix_to_complex e (diagonal_torus_element_root_group_frobenius e.H₀ v) * e.P₀⁻¹
end almost_complex_lattice_automorphic.pade_approximation_main.valuation_embedding_lifting
