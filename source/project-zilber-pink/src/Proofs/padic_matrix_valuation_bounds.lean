import Proofs.padic_approximation_lift

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.Y
open Matrix K A MvPowerSeries IsLocalRing
open filtration_structure_filtration_weight_decomposition (map_weight_support_and_adic_conditions_3 action_inverse_id bounded_det_F bounded_mul_F one_weight_support_and_adic_conditions quotient_ker_map_first relation_mul_limit_integral_valuation product_inverse_in_S inv_map_ring_hom map_weight_support_and_adic_conditions_4)
open modulus_exponent_shifted hiding constraint_relaxation
open matrix_degree_bounded (multiplier_structure transpose_2 le_pow_base_bound refined_local_solution_data)
variable {D : data_bundle_almost_complex_lattice_automorphic} {𝒞 : D.galois_descent_data_approximation_admissibility} {p N : ℕ} [Fact p.Prime] {e : p_adic_data_structure D 𝒞 p} {P Q P' Q' : triplet_structure e} {r : PerfectoidData e.toLoc} {Λ : algebraic_group_decomposition.lie_algebra_basis_structure e.l}
theorem extract_witness_from_existential_bounded_field_degree_framework {g : sq_matrix e.s.N ℂ} {T : sq_matrix e.s.N e.w.V} (q : matrix_map_subtype e T = (p : ℂ) ^ N • g) (i j) : e.v.ν (g i j) ≤ p ^ N := by
  have := v_invariant_under_proj (T i j)
  rwa [show (T i j : ℂ) = p ^ N * g i j from congrFun₂ q i j, map_mul, map_pow, e.v.hp.2, inv_pow,
    inv_mul_le_iff₀ (pow_pos (Nat.cast_pos.2 (hasDerivAt_product_scaled (p := p)).pos) _), mul_one] at this
theorem factorization_exponent_stability_result {n : ℕ} (n0 : 0 < n) : ∃ t : e.w.V, t ^ n = p ∧ t ≠ 0 ∧ e.v.ν t < 1 ∧ e.v.ν t = (p : ℝ) ^ (-1 / n : ℝ) ∧
    ∀ d < n, (p : ℝ)⁻¹ < e.v.ν t ^ d := by
  obtain ⟨t, q⟩ := IsAlgClosed.exists_pow_nat_eq (p : ℂ) n0
  have u : e.v.ν t ^ n = (p : ℝ)⁻¹ := by rw [← map_pow, q, e.v.hp.2]
  have l : e.v.ν t < 1 := (pow_lt_one_iff_of_nonneg (e.v.ν.nonneg t) n0.ne').1 (u ▸ poly_q_is (e := e.toLoc))
  have z : t ≠ 0 := fun z => (hasDerivAt_product_scaled (p := p)).ne_zero (Nat.cast_eq_zero.1 (by rw [← q, z, zero_pow n0.ne']))
  refine ⟨⟨t, (e.valuation_power_set_bound t).2 l.le⟩, Subtype.ext (by simpa using q), fun w => z (congrArg Subtype.val w), l, ?_,
    fun d c => u ▸ pow_lt_pow_right_of_lt_one₀ (e.v.ν.pos z) l c⟩
  rw [div_eq_mul_inv, Real.rpow_mul (Nat.cast_nonneg p), Real.rpow_neg_one, ← u, Real.pow_rpow_inv_natCast (e.v.ν.nonneg t) n0.ne']
theorem index_type_constructor (E : comprehensive_algebraic_structure e) (embed_to_r_vector : power_series_ring_properties) {combined_p_adic_implicit_function_existence : p_adic_implicit_function_existence} (eval_theta : prop_forall_lambda_zero combined_p_adic_implicit_function_existence e.toLoc) {main_result_sieve_and_relation_foundation : over_morphism_lift_property} (fd : prop_at_zero_p_adic_approximation_main_3 main_result_sieve_and_relation_foundation e) {lift_to_base_relation : approximation_from_pair_property} (rc : prop_at_zero_p_adic_approximation_main_3 lift_to_base_relation e) {valuation_pair_lex_order : local_solution_existence_property}
    (reflection_fixes_v : prop_at_zero_p_adic_approximation_main_3 valuation_pair_lex_order e) {prove_x : base_change_and_descent_property} (conditional_select : prop_at_zero_p_adic_approximation_main_3 prove_x e) {modified_derivative_sequence : p_adic_solution_uniqueness} (nb : prop_forall_lambda_zero modified_derivative_sequence e.toLoc) (implies_E : almost_complex_lattice_automorphic.E.is_constructible_curve D) (ψ : main_inductive_structure_p_adic_valuation_galois_2 e) (𝔟 : local_data_structure_p_adic_valuation_galois_2 r N)
    (st : 𝔟.good_tuple_structure_polynomial_representation_and_determinant_solvers P' Q') (bound_upper_root_height_bounds_3 : P'.a ∈ unit_approximation_set D p 3) (h_frame_k_eq : Q'.a ∈ unit_approximation_set D p 3) (Δ : uniformizer_structure Λ P) (Δ' : uniformizer_structure Λ Q) (subtype_mem_t : approximable_by_witness P P') (rational_linear_combination_map : approximable_by_witness Q Q')
    (pr : Pair p e.H e.μ Λ r.φ₁ (2 * N) 𝔟.G (𝔟.G'.map (r.φ₁ ^ N : _ →+* _)) (exponent_q_P r.φ₁ 𝔟.G 𝔟.Γ N)) (minimal_idem_struct : minimal_idempotent_structure (2 * N) Λ (exponent_q_P r.φ₁ 𝔟.G 𝔟.Γ N))
    {ξ : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds Δ.m e.W →+* diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 1 e.W} {index_map_2 : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds Δ'.m e.W →+* diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 1 e.W} {κ κ'} (a : weight_condition_and_lattice_diff e.H Λ κ) (a' : weight_condition_and_lattice_diff e.H Λ κ') (f' : strict_weight_vanishing e.H e.μ κ')
    (h_minimal_idempotent : minimal_idempotent_structure 0 Λ κ) (alt_structure : minimal_idempotent_structure 0 Λ κ') (m : cell_lifting_data (Ideal.span {(p : e.W)}) constantCoeff (constantCoeff.comp ξ))
    (m' : cell_lifting_data (Ideal.span {(p : e.W)}) constantCoeff (constantCoeff.comp index_map_2)) (t : rep_compatible_with_ring_map Δ.c r P' 𝔟.h 𝔟.G (ξ.comp Δ.F) (κ * Δ.k.map ξ))
    (t' : rep_compatible_with_ring_map Δ'.c r Q' (e.iterated_twist 𝔟.b N 𝔟.h') (𝔟.G'.map (r.φ₁ ^ N : _ →+* _)) (index_map_2.comp Δ'.F) (κ' * Δ'.k.map index_map_2)) {j n : ℕ}
    (proj_omega_action : r.cross_term_type Λ j (exponent_q_P r.φ₁ 𝔟.G 𝔟.Γ N)) (l : 2 * j < n) (mono : Monotone r.A) (mem : ∀ d s, r.ι s ∈ r.A d) {u π : r.A (2 * j)}
    (hu : u.1 = p * r.τ⁻¹.1 ^ (2 * j)) (hπ : π.1 = p * r.τ⁻¹.1 ^ j) (pd : subspace_data_structure p (Ideal.span {u}) π)
    (a2_2 : ∀ t : e.w.V, e.v.ν t.1 < 1 → (p : ℝ)⁻¹ < e.v.ν t.1 ^ (2 * j) → ∃ ev, r.set_indicator_representation (2 * j) t ev) :
    ∃ U U' ev eval2_vanishing_specialized g, Δ.is_pull_family (p ^ (-1 / n : ℝ)) U ev 1 ∧ Δ'.is_pull_family (p ^ (-1 / n : ℝ)) U' eval2_vanishing_specialized g ∧ projector_pair_structure (p ^ (2 * N)) U U' ∧
      ∀ i j, e.v.ν (g i j) ≤ p ^ (2 * N) ∧ e.v.ν (g⁻¹ i j) ≤ p ^ (2 * N) := by
  have h3 := E.p_gt_three
  obtain ⟨s, s1, s0, s2, cancellation_mod_three, existence_bound_nat_param⟩ := factorization_exponent_stability_result (e := e) (Nat.zero_lt_of_lt l)
  obtain ⟨ev, v⟩ := a2_2 s s2 (existence_bound_nat_param _ l)
  rw [← cancellation_mod_three]
  have sp : s ∣ p := s1 ▸ dvd_pow_self s (Nat.zero_lt_of_lt l).ne'
  have submatrix_2 : s ∈ maximalIdeal e.w.V := (e.w.V.valuation_lt_one_iff _).2 (e.toLoc.lower_tail_sup.2 s2)
  obtain ⟨i, hi⟩ : ∃ i : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 1 e.W →+* r.A (2 * j), (r.A (2 * j)).subtype.comp i = r.ι := ⟨r.ι.codRestrict _ (mem _), rfl⟩
  have inv_apply_2 : ∀ x, i x = ⟨r.ι x, mem _ x⟩ := fun x => Subtype.ext (RingHom.congr_fun hi x)
  have iX : ∀ b, ev (i (X b)) = s := fun b => by
    rw [Subsingleton.elim b 0, inv_apply_2, ← v.2.2.2 (r.nat_poly_bound_growth_bound_predicates.2.2 ▸ mem _ _)]; exact congrArg ev (Subtype.ext r.nat_poly_bound_growth_bound_predicates.2.2.symm)
  have iC : (ev.comp i).comp C = e.ι := RingHom.ext fun x => (congrArg ev (inv_apply_2 _)).trans (v.2.2.1 x _)
  have n : cell_lifting_data (Ideal.span {s}) (e.ι.comp constantCoeff) (ev.comp i) := Z_satisfies_relation embed_to_r_vector hasDerivAt_product_scaled E.p_in_weight_set (lift_p_exists E) iC.symm (fun b => by simp)
    fun b => (iX b).symm ▸ Ideal.mem_span_singleton_self s
  have local_def : specialization_property_p_adic_approximation_main (ev.comp i) := ⟨fun b => (iX b).symm ▸ submatrix_2, e.K.subtype, iC.symm ▸ rfl⟩
  have h_prob_measure : π.1 * r.τ.1 ^ j = p := by rw [hπ, mul_assoc, ← mul_pow, Units.inv_mul, one_pow, mul_one]
  have n' : ev π ∈ Ideal.span {s} := Ideal.mem_span_singleton.2 ((mul_dvd_mul_iff_right (pow_ne_zero j s0)).1 (by
    rw [← pow_succ', ← iX 0, ← map_pow ev _ j, ← map_mul, show π * i (X 0) ^ j = p from Subtype.ext (by
      rw [inv_apply_2]; exact (congrArg (π.1 * · ^ j) r.nat_poly_bound_growth_bound_predicates.2.2.symm).trans h_prob_measure),
      map_natCast, iX, ← s1]
    exact pow_dvd_pow s (by omega)))
  have map_ofReal_formula : ∀ {P : triplet_structure e} (Δ : uniformizer_structure Λ P), Δ.c ∈ e.𝒜 3 ∧ weight_condition_and_lattice_diff e.H ⊤ Δ.k := fun Δ =>
    ⟨Δ.inverse_transition_map.2.elim fun _ w => w.2.1, Δ.iso.1, fun _ _ _ => trivial⟩
  obtain ⟨Z, integer_matrix_one, total_scale, power_p_minus_one_in_closure⟩ := id proj_omega_action
  obtain ⟨ring_hom_comp, Y, product_height, ty, fl⟩ := existence_of_lift_p_adic_approximation_main (E.K Λ) Δ'.ok.1 pd (i.comp index_map_2) (Z := fun b => ⟨_, mono (by omega) (power_p_minus_one_in_closure b)⟩) (map_weight_support_and_adic_conditions_3 a' i) (quotient_ker_map_first f' i)
    (fun b w => integer_matrix_one b fun z => w (Subtype.ext (by simp [z]))) (Γ := (exponent_q_P r.φ₁ 𝔟.G 𝔟.Γ N).map i) fun b b' w => Subtype.ext ((by
      rw [Matrix.map_mul, ((E.K Λ).h_mu_property _ _ pd.2.2.1 pd.2.2.2.1).ex_base_change]
      convert total_scale
      · exact funext fun b => (mul_assoc π.1 _ _).symm.trans (congrArg (· * Z b) h_prob_measure)
      · rw [← hi]; rfl : strict_weight_vanishing e.H e.μ (Matrix.map (_ * _) (r.A (2 * j)).subtype)) b b' w)
  obtain ⟨one_le_y_x, y2, -⟩ := ((E.K Λ).ty _ _ _ Δ'.ok.1 _ _ _ _ _ pd product_height).2 Y ty
  have ty' := pull (E.K Λ) Δ'.ok.1 (E.K ⊤) (integral_at_top (map_ofReal_formula Δ').1) (map_ofReal_formula Δ').2 (local_symbol_condition E nb Δ' _) pd product_height ty
  have lv := fun M q U U' F F' => threshold_time (M := M) E embed_to_r_vector eval_theta fd rc reflection_fixes_v conditional_select ψ 𝔟 q st bound_upper_root_height_bounds_3 h_frame_k_eq (map_ofReal_formula Δ).1 (map_ofReal_formula Δ').1 ⟨⟨existence_of_good_chart_and_polynomials pr.wn.1, existence_of_good_chart_and_polynomials pr.wn.2⟩, top_monotone_p_adic_approximation_main_4 pr.up, pr.mapped_G_satisfies_condition⟩
    t t' ⟨Z, fun b w => ⟨(integer_matrix_one b w).1, trivial⟩, total_scale, power_p_minus_one_in_closure⟩ le_rfl hi hu hπ pd (fun w => product_height (Δ'.F w)) (fun _ => taylor_eval_irrelevant_extra_data ty' _ _)
      (U := U) (U' := U') (F := F) (F' := F') (s := s) (ev := ev)
  obtain ⟨Γ', h_gamma_prime⟩ := pr.up.2.1
  generalize exponent_q_P r.φ₁ 𝔟.G 𝔟.Γ N = Γ at *
  obtain ⟨g₀, g_at_base, q0⟩ := (minimal_idem_struct.mul h_minimal_idempotent) _ local_def
  obtain ⟨g₂, g2, pm_identity⟩ := alt_structure _ local_def
  rw [pow_zero, one_smul] at pm_identity
  have g1 := mul_mem (mul_mem (expression_in_G_top E (map_weight_support_and_adic_conditions_3 one_le_y_x ev) fun b b' => (Ideal.span_singleton_le_iff_mem _).2 submatrix_2 (by
    obtain ⟨w, z⟩ := Ideal.mem_span_singleton'.1 (y2 b b')
    rw [← identity_map_ofReal ev, ← Matrix.map_sub _ (map_sub ev), map_apply, ← z, map_mul]
    exact Ideal.mul_mem_left _ _ n')) (pred_pseudoinverse e.hH.1 g2).1) g_at_base
  have q_bracket_bound : matrix_map_subtype e ((Y * (κ'.map i)⁻¹ * (Γ * κ).map i).map ev) = (p : ℂ) ^ (2 * N) • (matrix_map_subtype e (Y.map ev) * g₂⁻¹ * g₀) := by
    rw [Matrix.map_mul, Matrix.map_mul, map_mul, map_mul, ← Matrix.mul_smul, ← pm_identity, inv_map_ring_hom (bounded_det_F (map_weight_support_and_adic_conditions_3 a' i))]
    exact congrArg₂ (_ * · * ·) (inv_map_ring_hom (bounded_det_F (map_weight_support_and_adic_conditions_3 (map_weight_support_and_adic_conditions_3 a' i) ev)) _) q0
  generalize matrix_map_subtype e (Y.map ev) * g₂⁻¹ * g₀ = g at g1 q_bracket_bound
  have unit_determinant_in_group := (isUnit_iff_isUnit_det _).1 (pred_pseudoinverse e.hH.1 g1).2.1
  have n0 : (p : ℂ) ^ (2 * N) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (hasDerivAt_product_scaled (p := p)).ne_zero)
  have ev_negation_identity : matrix_map_subtype e (((κ⁻¹ * Γ').map i * (κ'.map i * Y⁻¹)).map ev) = (p : ℂ) ^ (2 * N) • g⁻¹ := by
    rw [← nonsing_inv_mul_cancel_left _ (matrix_map_subtype e _) unit_determinant_in_group, ← Matrix.mul_one (_ • _), Matrix.smul_mul, ← Matrix.mul_smul]
    refine congrArg _ (smul_right_injective _ n0 ?_)
    simp only
    rw [← Matrix.smul_mul, ← q_bracket_bound, ← map_mul, ← Matrix.map_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.map _ _), ← Matrix.map_mul,
      Matrix.mul_assoc Γ, mul_nonsing_inv_cancel_left _ _ (bounded_det_F a), h_gamma_prime, smul_map_commute, identity_map_ofReal, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
      Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ (bounded_det_F (map_weight_support_and_adic_conditions_3 a' i)), ratio_of_values_A1 one_le_y_x, smul_map_commute, identity_map_ofReal, smul_smul, ← pow_add, ← two_mul]
    exact (smul_map_commute _ _ _).trans (by rw [identity_map_ofReal]; simp)
  have e2 : (Δ'.k.map ring_hom_comp)⁻¹ * Y * Δ'.k.map (i.comp index_map_2) * ((κ' * Δ'.k.map index_map_2)⁻¹ * Γ * (κ * Δ.k.map ξ)).map i =
      (Δ'.k.map ring_hom_comp)⁻¹ * (Y * (κ'.map i)⁻¹ * Γ.map i * (κ * Δ.k.map ξ).map i) := by
    simp only [Matrix.mul_inv_rev, Matrix.map_mul, Matrix.mul_assoc, inv_map_ring_hom (bounded_det_F a'), inv_map_ring_hom (bounded_det_F (map_weight_support_and_adic_conditions_3 (map_ofReal_formula Δ').2 index_map_2))]
    rw [show (Δ'.k.map index_map_2).map i = Δ'.k.map (i.comp index_map_2) from rfl, mul_nonsing_inv_cancel_left _ _ (bounded_det_F (map_weight_support_and_adic_conditions_3 (map_ofReal_formula Δ').2 _))]
  rw [e2] at lv
  have pm : e.ι p ∈ Ideal.span {s} := map_natCast e.ι p ▸ Ideal.mem_span_singleton.2 sp
  have n₂ : cell_lifting_data (Ideal.span {s}) (e.ι.comp (constantCoeff.comp index_map_2)) (ev.comp ring_hom_comp) := congruent_trans (fun w => n (index_map_2 w)) (relation_respects_ideal_map ev product_height n')
  have c1 := valuation_bound_and_embedding E s2 sp (ε := ev.comp (i.comp ξ)) (congruent_trans (relation_respects_ideal_map e.ι m pm) fun w => n (ξ w))
  have c2 := valuation_bound_and_embedding E s2 sp (congruent_trans (relation_respects_ideal_map e.ι m' pm) n₂)
  obtain ⟨⟨_, -, -, f1, -⟩, E₀, orthogonal_pair_l, w₀⟩ := t
  obtain ⟨E₁, o₁, w₁⟩ := t'.2
  obtain ⟨U, r1, u1⟩ := relation_closeness_transfer h3 (P := P') (relation_forward_direction (map_ofReal_formula Δ).1 (by rw [← w₀]; exact eq_refl_idempotent_eigenvalue_bounds) bound_upper_root_height_bounds_3 orthogonal_pair_l) (x' := ev.comp (i.comp (ξ.comp Δ.F)))
    (valuation_lt_one_iff_idempotent_eigenvalue_bounds.1 (valuation_bound_from_congruence s2 fun w => n (ξ (Δ.F w)))) (1 * matrix_map_subtype e (Δ.k.map (ev.comp (i.comp ξ))))
  obtain ⟨U', r2, double_submodule_via_product⟩ := relation_closeness_transfer h3 (P := Q') (relation_forward_direction (map_ofReal_formula Δ').1 (by rw [← w₁]; exact eq_refl_idempotent_eigenvalue_bounds) h_frame_k_eq o₁) (x' := ev.comp (ring_hom_comp.comp Δ'.F))
    (valuation_lt_one_iff_idempotent_eigenvalue_bounds.1 (valuation_bound_from_congruence s2 fun w => n₂ (Δ'.F w))) (g⁻¹ * matrix_map_subtype e (Δ'.k.map (ev.comp ring_hom_comp)))
  obtain ⟨y, b, F, e1, matrix_right_inverse, one_le_I_one⟩ := relation_backward_direction u1
  obtain ⟨y', b', F', h_finrank_sum_eq, matrix_left_inverse, one_le_two_pow_nat⟩ := relation_backward_direction double_submodule_via_product
  replace lv := fun M q => lv M q _ _ _ _ (relation_mul_limit_integral_valuation (product_inverse_in_S (quotient_ker_map_first Δ'.iso.2.1 _) (bounded_det_F (map_weight_support_and_adic_conditions_3 (map_ofReal_formula Δ').2 _))) (relation_mul_limit_integral_valuation fl (quotient_ker_map_first f1 i))) v n n'
    (rel_implies r1 e1) (rel_implies r2 h_finrank_sum_eq) matrix_right_inverse matrix_left_inverse one_le_I_one one_le_two_pow_nat
  obtain ⟨α, hk, def_delta_applied_term, -, w⟩ := lv 1 (Nat.coprime_one_left p)
  refine ⟨_, _, _, _, g⁻¹, ⟨equiv_transitive_idempotent_eigenvalue_bounds h3 subtype_mem_t (rel_implies r1 e1), c1.1, c1.2, s2, one_mem _, unique_representation_of_bounded_integer_structure u1 e1⟩,
    ⟨equiv_transitive_idempotent_eigenvalue_bounds h3 rational_linear_combination_map (rel_implies r2 h_finrank_sum_eq), c2.1, c2.2, s2, (pred_pseudoinverse e.hH.1 g1).1, unique_representation_of_bounded_integer_structure double_submodule_via_product h_finrank_sum_eq⟩, ⟨α, hk, def_delta_applied_term, congruence_implies_equality h3 fun M _ q => ?_,
      smul_right_injective _ n0 ?_⟩, fun b b' => ⟨extract_witness_from_existential_bounded_field_degree_framework ev_negation_identity b b', (nonsing_inv_nonsing_inv _ unit_determinant_in_group).symm ▸ extract_witness_from_existential_bounded_field_degree_framework q_bracket_bound b b'⟩⟩
  · obtain ⟨β, -, -, cg, w'⟩ := lv M q
    rw [coset_representative_unique implies_E (Δ'.c.fr _ _ _ one_le_two_pow_nat).2.1 (smul_right_injective _ n0 (w.trans w'.symm))]
    exact relation_M_symmetric (rel_divisor_down (mul_dvd_mul_left 3 (dvd_pow_self M two_ne_zero)) cg)
  simp only
  rw [Matrix.mul_assoc, ← Matrix.mul_smul, w, Matrix.map_mul (L := κ), ← Matrix.mul_assoc _ (κ.map i), Matrix.mul_assoc _ (Γ.map i),
    ← Matrix.map_mul (L := Γ), ← Matrix.mul_assoc, Matrix.mul_assoc g⁻¹, ← map_mul,
    show Δ'.k.map (ev.comp ring_hom_comp) = (Δ'.k.map ring_hom_comp).map ev from rfl, ← Matrix.map_mul,
    mul_nonsing_inv_cancel_left _ _ (bounded_det_F (map_weight_support_and_adic_conditions_3 (map_ofReal_formula Δ').2 _)), Matrix.map_mul, map_mul, q_bracket_bound, Matrix.smul_mul, Matrix.mul_smul,
    nonsing_inv_mul_cancel_left _ _ unit_determinant_in_group, Matrix.smul_mul, Matrix.one_mul]
  rfl
theorem bounded_inverse_property_under_hypotheses (ty : existence_uniqueness_of_solutions) (nat : intertwiner_compatibility) (gl_int_to_matrix_R : parametric_solver_property) (fb : frobenius_lift_theta_axioms_bundle) (property_N : algebraic_group_decomposition.structural_axioms) (leaf_2 : loc_global_hypotheses) (red : self_referential_property) (embed_to_r_vector : power_series_ring_properties) (combined_p_adic_implicit_function_existence : p_adic_implicit_function_existence) (modified_derivative_sequence : p_adic_solution_uniqueness)
    (trivial_implication_to : pair_induction_condition) (perturbed_matrix : trace_norm_inequality) (den : uniform_bound_condition) (main_structural_result_adic_completeness_and_polynomial_factorization : filtration_pair_condition) (approximation_main_estimate : auxiliary_field_reduction) (main_result_sieve_and_relation_foundation : over_morphism_lift_property) (prove_x : base_change_and_descent_property) (lift_to_base_relation : approximation_from_pair_property) (valuation_pair_lex_order : local_solution_existence_property) (co_exp_ad_eq_xi : period_axiom)
    (good_prong_implies_main_result : solution_independence_property) : bounded_inverse_property := fun D 𝒞 g ite_choice => by
  obtain ⟨c0, -, perturbed_matrix⟩ := perturbed_matrix g.toapprox_condition_A
  obtain ⟨c1, -, den⟩ := den c0 g.toapprox_condition_A
  obtain ⟨c2, -, E⟩ := eval_poly_mv_at ty nat gl_int_to_matrix_R fb property_N leaf_2 red D 𝒞 g ite_choice
  obtain ⟨abs_le_one_cases, -, fiber_norm_scaling⟩ := coherence_axiom_holds ty nat gl_int_to_matrix_R fb property_N leaf_2 red D 𝒞 g ite_choice
  obtain ⟨main_result_step_three, -, eval_theta⟩ := combined_p_adic_implicit_function_existence _ _ g.H g.hH.1
  obtain ⟨linear_bound_coefficient, -, nb⟩ := modified_derivative_sequence _ _ g.H g.hH.1
  obtain ⟨main_result_final, -, trivial_implication_to⟩ := trivial_implication_to _ _ g.H g.hH.1
  obtain ⟨main_classification_result, -, main_structural_result_adic_completeness_and_polynomial_factorization⟩ := main_structural_result_adic_completeness_and_polynomial_factorization g.toapprox_condition_A
  obtain ⟨secondary_classification_result, -, fd⟩ := main_result_sieve_and_relation_foundation D 𝒞 g ite_choice
  obtain ⟨combined_symplectic_specialization_result, -, conditional_select⟩ := prove_x D 𝒞 g ite_choice
  obtain ⟨action_preserves_C, -, rc⟩ := lift_to_base_relation D 𝒞 g ite_choice
  obtain ⟨tuple_x, -, reflection_fixes_v⟩ := valuation_pair_lex_order D 𝒞 g ite_choice
  obtain ⟨cd, -, co_exp_ad_eq_xi⟩ := co_exp_ad_eq_xi D 𝒞 g ite_choice
  obtain ⟨ce, -, good_prong_implies_main_result⟩ := good_prong_implies_main_result D 𝒞 g ite_choice
  obtain ⟨c, hc⟩ : ∃ c, c = c0 + c1 + c2 + abs_le_one_cases + main_result_step_three + linear_bound_coefficient + main_result_final + main_classification_result + secondary_classification_result + combined_symplectic_specialization_result + action_preserves_C + tuple_x + cd + ce + 1 := ⟨_, rfl⟩
  refine ⟨c, by omega, ?_⟩
  rintro p _ e rfl l r ψ N P h b h' Q Λ Δ Δ' m ⟨𝔞, P₁, Q₁, n1, shift_two, ⟨h₂, mQ⟩, sl, st⟩ x x'
  replace E := E p e rfl (by omega)
  obtain ⟨witt_trunc_lift, fiber_norm_scaling⟩ := fiber_norm_scaling p e rfl (by omega)
  replace witt_trunc_lift := fun P Q n => (witt_trunc_lift P Q n).1
  replace eval_theta : prop_forall_lambda_zero combined_p_adic_implicit_function_existence e.toLoc := fun Λ => eval_theta Λ p e.μ hasDerivAt_product_scaled (by omega) (modulus_exponent_shifted.power_bounds e.toapprox_condition_A)
  replace nb : prop_forall_lambda_zero modified_derivative_sequence e.toLoc := fun Λ => nb Λ p e.μ hasDerivAt_product_scaled (by omega) (modulus_exponent_shifted.power_bounds e.toapprox_condition_A)
  replace trivial_implication_to := trivial_implication_to Λ p e.μ hasDerivAt_product_scaled (by omega) (modulus_exponent_shifted.power_bounds e.toapprox_condition_A)
  obtain ⟨⟨k₁, matrix_right_inverse, -, m1⟩, ⟨k₂, matrix_left_inverse, -, double_poly_map⟩, -⟩ := id st
  obtain ⟨rfl, s1⟩ := ((fiber_norm_scaling _ _ _ m).2.2.2.2.1 _ _ _ m1).1 n1
  obtain ⟨-, s2⟩ := ((fiber_norm_scaling _ _ _ double_poly_map).2.2.2.2.1 _ _ _ mQ).1 shift_two
  obtain ⟨a1, -, a3⟩ := perturbed_matrix p e.toLoc rfl (by omega) r Λ 𝔞.b
  obtain ⟨k₃, unit_shift_lemma, _, w'⟩ := a1 h' x'
  obtain ⟨-, cancellation_mod_three, w⟩ := inverse_transition_map E embed_to_r_vector witt_trunc_lift Δ m
  have existence_bound_nat_param : e.equivalence_mod_G 𝔞.h' (h' * k₃) := relation_transitive_p_adic_approximation_main (relation_symmetric_p_adic_approximation_main sl) ⟨k₃, algebraic_group_decomposition.G_monotone_in_Lambda le_top unit_shift_lemma, rfl⟩
  obtain ⟨G, G', Γ, option_elim_int, d1, d2⟩ := a3 N _ _ _ _ x w w' (weight_function_sieve_bilinear_intersection_axioms E 𝔞.ok (relation_transitive_p_adic_approximation_main (relation_transitive_p_adic_approximation_main (relation_symmetric_p_adic_approximation_main cancellation_mod_three) s1) (relation_symmetric_p_adic_approximation_main ⟨k₁, matrix_right_inverse, rfl⟩)) existence_bound_nat_param)
  obtain ⟨j, proj_omega_action, commutator_maps_B_to_L⟩ := den p e.toLoc rfl (by omega) r Λ N _ _ _ _ _ _ option_elim_int
  obtain ⟨_, _, γ, w, w', q, prod_to_first_component_eval, ar, -⟩ := id option_elim_int
  obtain ⟨pr, rfl, rfl, -⟩ := (trivial_implication_to _ _ N _ _ _ E.p_in_weight_set prod_to_first_component_eval).2.2 1 _ _ _ _ r.nat_poly_bound_growth_bound_predicates.1 ar
  have h_annihilator_2 := (trivial_implication_to _ _ N _ _ _ (embed_to_r_vector p 1 _ _ hasDerivAt_product_scaled E.p_in_weight_set (lift_p_exists E)).2.2.1 pr).1
  have w₃ := Galois_action_preserves_structure (N := N) (b_in_G_top x) w'
  rw [factorial_power_bound_inductive_growth_and_conjugacy_bounds _ (iterate_ring_hom_compatibility (unit_conjugate embed_to_r_vector hasDerivAt_product_scaled r.nat_poly_bound_growth_bound_predicates.1) N)] at w₃
  obtain ⟨ξ, κ, P', bound_iterated, -, card_le_two_pow_T, block_matrix_assembly, le_two_pow_T, poly_struct_invariance, p_adic_quotient_comp, t⟩ := refined_decomposition_existence (r := r) E embed_to_r_vector nb eval_theta witt_trunc_lift Δ m cancellation_mod_three pr.wn.1 w
  obtain ⟨index_map_2, κ', Q', f1, f2, l_fixes_vector_c, bracket_mul_vec_commute_phi, bracket_c_a_zero, G_property_6, G_property_7, t'⟩ := refined_decomposition_existence (r := r) E embed_to_r_vector nb eval_theta witt_trunc_lift Δ' mQ
    (relation_transitive_p_adic_approximation_main (relation_transitive_p_adic_approximation_main (relation_symmetric_p_adic_approximation_main s2) (relation_symmetric_p_adic_approximation_main ⟨k₂, matrix_left_inverse, rfl⟩)) (relation_congruence_p_adic_approximation_main existence_bound_nat_param)) h_annihilator_2.wn.2 w₃
  obtain ⟨𝔟, e1, e2, g_inverse_lipschitz, st'⟩ := co_exp_ad_eq_xi p e rfl (by omega) r ψ N 𝔞 _ _ P' Q' _ _ _ st (E.trans (witt_trunc_lift _ _ n1) le_two_pow_T) (E.trans shift_two bracket_c_a_zero) p_adic_quotient_comp
    (Galois_element_top w') existence_bound_nat_param G_property_7
  obtain ⟨mono, mem, -, ad⟩ := main_structural_result_adic_completeness_and_polynomial_factorization p e.toLoc rfl (by omega) r
  obtain ⟨u, π, hu, hπ, pd, a2_2, -⟩ := ad (2 * j) j le_rfl
  obtain ⟨_, _, _, _, β, -, a2, -, -, -, -, a7⟩ := ar
  have minimal_idem_struct := (main_result_bound E embed_to_r_vector (a2 β (by simp)).1 (by rw [(a2 β (by simp)).2, map_one]; exact one_mem _)).mul (divisibility_from_p_power (N := N) (γ := γ)
    (mul_mem (pred_pseudoinverse e.hH.1 w'.1).1 w.1) (by rw [← Matrix.mul_smul, ← q, nonsing_inv_mul_cancel_left _ _ (unit_determinant_in_group w'.1)]; rfl))
  rw [← a7, zero_add] at minimal_idem_struct
  have := index_type_constructor (main_result_sieve_and_relation_foundation := main_result_sieve_and_relation_foundation) (lift_to_base_relation := lift_to_base_relation) (valuation_pair_lex_order := valuation_pair_lex_order) (prove_x := prove_x) (n := c * p ^ (N + 1)) E embed_to_r_vector eval_theta (fd p e rfl (by omega))
    (rc p e rfl (by omega)) (reflection_fixes_v p e rfl (by omega)) (conditional_select p e rfl (by omega)) nb (approximation_main_estimate D _ ite_choice e.tower_one_lower_bound).1 ψ ⟨_, _, _, _, _, _, local_condition_top option_elim_int⟩
    (good_prong_implies_main_result p e rfl (by omega) r ψ N 𝔟 _ _ _ e1 e2 g_inverse_lipschitz st') poly_struct_invariance G_property_6 Δ Δ' le_two_pow_T.1 bracket_c_a_zero.1 h_annihilator_2 ((existence_trivial_level_one E embed_to_r_vector (b_in_G_top x) pr.wn.1 w).exponent_q_P r.nat_poly_bound_growth_bound_predicates.1 minimal_idem_struct)
    bound_iterated f1 f2 card_le_two_pow_T l_fixes_vector_c block_matrix_assembly bracket_mul_vec_commute_phi t t' proj_omega_action (by
      have := commutator_maps_B_to_L d1 d2
      have : c1 * p ^ N < c * p ^ N := Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos (hasDerivAt_product_scaled (p := p)).pos N)
      have := Nat.mul_le_mul_left (c * p ^ N) (hasDerivAt_product_scaled (p := p)).two_le
      rw [pow_succ, ← mul_assoc]; omega) mono mem hu hπ pd a2_2
  rwa [Nat.cast_mul, Nat.cast_pow] at this

end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.Y
