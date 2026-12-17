import Proofs.diophantine_approximation_transfer_2
import Proofs.bounded_degree_factorization

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace almost_complex_lattice_automorphic.valuation_integrality_spectral.B
open Matrix NumberField Module L weight_decomposition_proximity.padic_centralizer_bound
open frobenius_lift_framework (rule_entry map_int_to_rat is_clearable_by_scaling OpSubgroupStructure)
open E (vector_field_and_frame_conditions valuation_det_bounds theta_linear_map arc_relation_property)
open lie_adjugation_intertwining hiding transcendental_witness field_data weight_data_structure_analytic_structural_axioms
open weight_decomposition_proximity (Val lifting_condition_integrality_embedding_bounded transcendental_witness p_adic_val)
open matrix_determinant_diophantine_approximation (map_ofReal_formula)
open Filter Topology
variable {S : zeta_measure_structure}
theorem main_existence_theorem_congruence_subgroup_bounds {normalized_valuation_ratio_diophantine_approximation_and_valuation : ℕ} (f_preserves_bound : fast_growing_bounds_algebraic.growth_param_conditions normalized_valuation_ratio_diophantine_approximation_and_valuation) (field_descent_valuation_3 : F.field_descent_valuation) (max_bound_bounded_arithmetic_instances_3_2 : spectrum_cardinality_limit_preservation_lie_adjugation_intertwining) (twisted_coeval_term : gaussian_lipschitz_bound) (log : p_adic_log_spectrum_bound) (centralizer_idempotent_decomp : centralizer_and_idempotent_decomposition) (existence_of_l_adic_element_result : existence_of_l_adic_element) (bounded_search_existence : refinement_existence) (lifting_with_ring_hom : separable_element_valuation_bound_valuation_integrality_spectral)
    (inv_fun_decode_roundtrip : Ext S → height_comparison_inequality_valuation_integrality_spectral S) (x : Ext S) (rk : p_adic_membership_claim S) {D U₀} (s : Top.good_subspace_with_prime_rank D U₀) {r₀ : ℕ} [Fact r₀.Prime] (r2 : 2 < r₀)
    (tower_one_lower_bound : ∀ y ∈ D.X, y ∈ real_span_lie U₀ → uniform_diophantine_structural_data.theta_function_properties_trace_identities_and_valuation_bounds D r₀ y) {c c' ζ} (_ : c' ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation) (span_of_algebra_map_image : fast_growing_bounds_algebraic.bounded_field_degree_framework.algebraic_zeta_property S D r₀ c c' ζ) (h_mu_property : ∃ c ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation, fast_growing_bounds_algebraic.gl_scaling_invariance.loc_main_torsion_witness_extraction S D c)
    (id : ∃ c ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation, fast_growing_bounds_algebraic.gl_scaling_invariance.bounded_denominator_implies_witness D c) : ∃ c ≤ fast_growing_bounds_algebraic.A 12 normalized_valuation_ratio_diophantine_approximation_and_valuation, fast_growing_bounds_algebraic.gl_scaling_invariance.good_subspace_norm_power_decay S D U₀ c r₀ ζ := by
  obtain ⟨c0, az, span_of_algebra_map_image⟩ := span_of_algebra_map_image
  obtain ⟨c₁, _, h_mu_property⟩ := h_mu_property
  obtain ⟨c₂, _, id⟩ := id
  refine ⟨c₁ + (c' + 3).factorial + 1 + (c' + c' + 1 + 1 + 1) * c₂, by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound, by omega, az, fun y hy k η R hi hh hz => ?_⟩
  obtain ⟨r, height_zero_real, r1, h_mu_property⟩ := h_mu_property y k η hi hh
  have c0_prime_bound : (2 : ℝ) ≤ finrank ℚ k + η + 2 := by have := hh.1; simp; positivity
  refine ⟨r * (c' + 3).factorial, by positivity, ?_, fun p w σ i k_leq_R_bound block_matrix_assembly card_le_two_pow_T m top => ?_⟩
  · rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    exact (big_O_add c0_prime_bound r1 ((Real.log_le_self (by positivity)).trans (nat_cast_le_X_pow c0_prime_bound _))).trans (pow_le_pow_right₀ (by linarith) (Nat.le_add_right _ _))
  have two_pow_le_ack_three := factorial_divisibility_implies_bound w card_le_two_pow_T (dvd_mul_left _ _)
  obtain ⟨γ, mk⟩ := R.ex σ
  obtain ⟨E, f, z, ω, 𝔱, δ₀, δ, span_of_algebra_map_image, -, ce, -⟩ := span_of_algebra_map_image p w y γ k_leq_R_bound (tower_one_lower_bound y hi.1 hy) ((K_R_membership_criterion (R := R) (by omega) mk).1 m) (by omega)
    (block_matrix_assembly ▸ fixing_subgroup_membership.1 σ.2 _ hz) (h_mu_property p w (mt (·.mul_right _) card_le_two_pow_T) (block_matrix_assembly ▸ fixing_subgroup_membership.1 σ.2)) (block_matrix_assembly ▸ mk)
  obtain ⟨θ, e1, e2, g_inverse_lipschitz, ⟨N, n1, j, shift_two⟩, N', degree_triple, square_cubic_bound, triple_product_cubic_bound⟩ := ce x.ar.1
  obtain ⟨f_i_nonzero, -, d1, d2, ⟨_, -, d3⟩, -⟩ := span_of_algebra_map_image.frob
  have frobenius_lift_degree_bound_result : map_to_real_x δ *ᵥ z = z := real_span_le_iff (W := (map_to_real_x δ).mulVecLin.eqLocus .id).2 (fun a h => (coe_matrix_vecMul_commute δ a).trans (congrArg int_to_rat_coe (d2 a h))) span_of_algebra_map_image.tor.1.2.2
  obtain ⟨sep, d, d0, dl, id⟩ := id z span_of_algebra_map_image.tor.1.1 θ N N' (p ^ j) g_inverse_lipschitz.1 (Algebra.commute_of_mem_adjoin_singleton_of_commute
    (adjoin_map_mem_subalgebra (Rat.castHom ℝ) e1) ((ad_intertwining_map (Rat.castHom ℝ) d1.1 z).trans (congrArg (ad D.L ℝ · * _) frobenius_lift_degree_bound_result)).symm).eq.symm
    (fun ω h => (Algebra.commute_of_mem_adjoin_singleton_of_commute e1 ((centralizer_idempotent_decomp D).1 𝔱 δ (Submodule.ext fun b =>
      mem_iff_ad_zero.trans (span_of_algebra_map_image.tor.2.1 b).symm) ⟨(isUnit_iff_isUnit_det _).2 d3.2.1.isUnit, d1.1⟩ d2 ω h).symm).eq.symm) shift_two square_cubic_bound triple_product_cubic_bound
  have t := existence_of_l_adic_element_result D _ k y R _ p w r₀ γ c E f z ω 𝔱 δ₀ δ (by omega) mk span_of_algebra_map_image
  obtain ⟨W', -, W_Ex_zero_if_EE_eigen, h_val_eq_max, extended_weight_root_height_bounds_3, -⟩ := t 3 (by omega)
  refine ⟨d, (dl.trans ?_).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left _ _)), d0, fun l _ v a o theta_log_map => ?_⟩
  · have p2 : (2 : ℝ) ≤ p := by exact_mod_cast (by omega : 2 ≤ p)
    exact_mod_cast big_O_pow (big_O_add p2 (big_O_add p2 (show (N : ℝ) ≤ p ^ c' by exact_mod_cast n1) (show (N' : ℝ) ≤ p ^ c' by exact_mod_cast degree_triple))
      (p2.trans_eq (pow_one _).symm)) c₂
  obtain ⟨W, -, w_of_EE_identity, w_of_WEx_identity, W_cubed_zero, -⟩ := t l o
  have u := w_of_EE_identity.1.1.map v.κ.mapMatrix
  obtain ⟨A, a1, a2⟩ : ∃ A ∈ Algebra.adjoin ℂ {map_ofReal_formula θ}, SemiconjBy (W.map v.κ) A (ad D.L ℂ (v.κ ∘ a)) := by
    obtain ⟨a, q, -, log_cubed_bound, rfl⟩ := factorization_under_powered_representation log theta_log_map (mul_pos c0 f_i_nonzero)
    rw [← map_ad_map, ad_smul_linear_bilinear_symplectic_bounds]
    refine semiconjby_adjoin_extension ?_ _ (adjoin_map_mem_subalgebra v.κ (Subalgebra.smul_mem _ ((log _ _ l _ ⟨_, D.mem⟩ (preserves_mem R l _)).2 a log_cubed_bound).1 q))
    rintro _ rfl
    refine ⟨map_ofReal_formula δ ^ f, pow_mem (adjoin_map_mem_subalgebra (Rat.castHom ℂ) e2) f, ?_⟩
    rw [← rational_matrix_embedding_compatibility v.κ, ← Matrix.map_pow, map_pow]
    exact SemiconjBy.map W_cubed_zero v.κ.mapMatrix
  refine ⟨fun π m e => ?_, fun U ex => lifting_with_ring_hom D U y _ (bounded_search_existence D U y ex.1).1 (generalized_eigenspace_commutation.2 (Submodule.span_mono (Set.image_mono (lip_value_monotonicity field_descent_valuation_3 ex.1 ex.2.1))
    (generalized_eigenspace_commutation.1 (mem_ad_stabilizer_iff.2 (adjoin_element_preserves_invariant_subspace (valuation_comap_le (abs_bound R mk) (x.span_of_algebra_map_image.2.2.2.2.1 D σ y γ _ mk (projection_satisfies_relation hi.1)) v.κ) (map_ad_map v.κ a ▸ adjoin_map_mem_subalgebra v.κ
      ((log _ _ l _ ⟨_, D.mem⟩ (preserves_mem R l σ)).2 a theta_log_map).1)))))) (minpoly_separable_under_semiconjugacy (sep.map (f := Rat.castHom ℂ)) ((aeval_map_ring_homomorphism (Rat.castHom ℂ) θ _).symm.trans
        (by rw [minpoly.aeval]; simp)) a1 u a2) fun ε e b q => (spectrum_bound_for_perturbed_ad max_bound_bounded_arithmetic_instances_3_2 log centralizer_idempotent_decomp v e (fun τ => inv_fun_decode_roundtrip x D U₀ s y hy k η R i σ hi hh top l v ε τ e)
          (rk D y k U hi ex l) theta_log_map b q).trans ?_⟩
  · obtain ⟨π', m', e'⟩ := semiconjby_adjoin_extension (W := W.map v.κ) (𝒜 := integrality_transfer_through_injective_map D (map_ofReal_formula θ)) (by
      rintro _ (rfl | ⟨ω, h, rfl⟩)
      exacts [⟨A, Algebra.adjoin_mono (by simp) a1, a2⟩, ⟨_, Algebra.subset_adjoin (.inr ⟨ω, h, rfl⟩), (commute_w_map v.κ w_of_WEx_identity ω h).symm⟩]) π m
    have := (lifting_condition_integrality_embedding_bounded.mul (A := W.map v.κ) (fun a b => (v.nm _).trans_le (w_of_EE_identity.2.1 a b)) (id v.toVal (by
      rw [← map_natCast v.κ, v.nm]; exact Padic.norm_natCast_eq_one_iff.2 (((Nat.coprime_primes Fact.out w.hp.1).2 o).pow_right j)) π' m'
      (u.mul_left_cancel ((e'.mul_right e').eq.trans (by rw [e]; exact e'.eq.symm)))) one_pos.le one_pos.le).mul (B := W⁻¹.map v.κ)
      (fun a b => (v.nm _).trans_le (w_of_EE_identity.2.2 a b)) (by positivity) one_pos.le
    rwa [mul_one, mul_one, mul_smul_comm, e'.eq, smul_mul_assoc, mul_assoc, ← Matrix.map_mul,
      mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 w_of_EE_identity.1.1), Matrix.map_one _ (map_zero _) (map_one _), mul_one] at this
  obtain ⟨m, o, -, h⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (K_R_index_bound R (pow_pos (Fact.out : l.Prime).pos 2)).1 (σ ^ (c * f))
  have o' := mul_pos (mul_pos c0 f_i_nonzero) o
  rw [← pow_mul] at h
  rw [← rho_power_invariance i twisted_coeval_term log (show σ ∈ K R (3 ^ 2) from top.1) e o', rho_power_evaluation_formula i centralizer_idempotent_decomp W_Ex_zero_if_EE_eigen h_val_eq_max extended_weight_root_height_bounds_3 e, ← rho_power_evaluation_formula v.κ centralizer_idempotent_decomp w_of_EE_identity w_of_WEx_identity W_cubed_zero e]
  obtain ⟨a', q, q0, log_cubed_bound, e'⟩ := factorization_under_powered_representation log theta_log_map o'
  refine spectrum_bound_via_adjoint D.mem (map_ad_map v.κ a ▸ adjoin_map_mem_subalgebra v.κ (Algebra.adjoin_le ?_ (rho_l_sigma_in_adjoin log h log_cubed_bound))) (ad_intertwining_map _ (preserves_mem R l _).1.2)
    ((preserves_mem R l _).1.1.map v.κ.mapMatrix) e.1 (e.2.1 _)
  rintro _ rfl
  rw [← (inv_smul_eq_iff₀ q0).2 e', ad_smul_linear_bilinear_symplectic_bounds]
  exact Subalgebra.smul_mem _ (Algebra.self_mem_adjoin_singleton _ _) _
end almost_complex_lattice_automorphic.valuation_integrality_spectral.B
namespace almost_complex_lattice_automorphic.valuation_integrality_spectral.galois_sum_bound_prop
open Matrix NumberField Module L weight_decomposition_proximity.padic_centralizer_bound B Filter Topology
open frobenius_lift_framework (rule_entry map_int_to_rat is_clearable_by_scaling OpSubgroupStructure matrix_reduction_relation)
open E (vector_field_and_frame_conditions valuation_det_bounds theta_linear_map transfer_relation_at_N discriminant_log_bound_frobenius_height_conjectures hypotheses_implies_contradiction)
open lie_adjugation_intertwining hiding transcendental_witness field_data weight_data_structure_analytic_structural_axioms
open lie_adjugation_intertwining.R (condition_k_monotone_in_k abs_le_mul_height_one triangle_inequality_gsm span_le_iff map_le_map_mulVecLin bracket_span_closure set_Q_membership rational_matrix_complexification_compat col_mulVec_multiplicative rational_matrix_fixed_by_sigma)
open weight_decomposition_proximity (Val lifting_condition_integrality_embedding_bounded transcendental_witness p_adic_val)
open almost_complex_lattice_automorphic.LT (rational_to_complex_matrix_embedding ad_rational_lift ad_product_commutes_with_embedding)
open matrix_determinant_diophantine_approximation (map_ofReal_formula)
open scoped IntermediateField
variable {S : zeta_measure_structure}
theorem secondary_existence_theorem {normalized_valuation_ratio_diophantine_approximation_and_valuation : ℕ} (f_preserves_bound : fast_growing_bounds_algebraic.growth_param_conditions normalized_valuation_ratio_diophantine_approximation_and_valuation) (z_in_valuation_subring : kernel_decomposition_property) (t_is_divisible_by_p : adic_convergence_implies_property) (log : p_adic_log_spectrum_bound) (galois_discriminant_cond : galois_discriminant_condition) (bounded_search_existence : refinement_existence) (one_point_to_k : weight_decomposition_proximity.uniform_bounded_prime_existence) (ty : eigenspace_decomposition_condition) {D U₀}
    (gen : ∃ c ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation, fast_growing_bounds_algebraic.gl_scaling_invariance.algebraically_closed_subvariety_witness D c) {r₀ : ℕ} [Fact r₀.Prime] (_ : r₀ ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation) (r2 : 2 < r₀) (tower_one_lower_bound : ∀ y ∈ D.X, y ∈ real_span_lie U₀ → uniform_diophantine_structural_data.theta_function_properties_trace_identities_and_valuation_bounds D r₀ y)
    {c c' mm} (_ : c' ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation) (span_of_algebra_map_image : fast_growing_bounds_algebraic.bounded_field_degree_framework.extract_S_D_r0_with_Lie_conditions S D r₀ c c' mm) : ∃ c ≤ fast_growing_bounds_algebraic.A 9 normalized_valuation_ratio_diophantine_approximation_and_valuation, fast_growing_bounds_algebraic.gl_scaling_invariance.extract_field_extension S D U₀ mm c r₀ := by
  obtain ⟨-, span_of_algebra_map_image⟩ := span_of_algebra_map_image
  obtain ⟨b, _, combined_gauge_map⟩ := gen
  obtain ⟨w⟩ := (one_point_to_k r₀).1
  refine ⟨(1 + (1 * b + 1) + 1) * c' + 6 * r₀ + 1, by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound, by omega, fun y hy k η U t B i o g => ?_⟩
  intro X
  have m := (ty D U y g.energy_minus_max_def.1).1
  obtain ⟨g1, ⟨N, n1, shift_two⟩, -⟩ := combined_gauge_map y U t B g m
  have n0 := shift_two.1
  obtain ⟨r, k₁, _, height_zero_real, left_right_mul, derive_transcendence_axioms_from_chain, seminorm_vanishes_on_j, h⟩ := span_of_algebra_map_image y k η _ t ((B + 1) * N) (tower_one_lower_bound y i.1 hy) i o g1 (bounded_integer_bound (by positivity) (B + 1) (by simp) fun a =>
    (shift_two.2 a).imp fun b h => ⟨((B : ℤ) + 1) • b, funext fun _ => by simp [cast_vec_int_to_rat], h⟩) fun j => (g.linear_form_in_ideal.2.1 j).trans (by
      exact_mod_cast (Nat.le_succ B).trans (Nat.le_mul_of_pos_right _ n0))
  have eta_pos := o.1
  have d0 : (0 : ℝ) ≤ finrank ℚ k := Nat.cast_nonneg _
  have e_base_sequence : (0 : ℝ) ≤ B := B.cast_nonneg
  have c0_prime_bound : ∀ p : ℝ, 0 ≤ p → 2 ≤ X + p := fun p q => by simp only [X]; linarith
  have hX : ∀ p : ℝ, 0 ≤ p → (finrank ℚ k + η + ((B + 1) * N : ℕ) + 2 + p) ^ c' ≤ (X + p) ^ ((1 + (1 * b + 1) + 1) * c') := fun p q =>
    big_O_pow (le_of_eq_of_le (by push_cast; ring) (big_O_add (c0_prime_bound p q) (poly_q_is (a := finrank ℚ k + η + 2 + p) (by simp only [X]; linarith)) (big_O_mul (c0_prime_bound p q)
      (le_trans (a := (N : ℝ)) (by exact_mod_cast n1) (big_O_pow (poly_q_is (a := B + 2) (by simp only [X]; linarith)) b))
        (poly_q_is (a := B + 1) (by simp only [X]; linarith))))) c'
  have x0 := c0_prime_bound 0 le_rfl
  have h0 := hX 0 le_rfl
  rw [add_zero] at x0
  rw [add_zero, add_zero] at h0
  refine ⟨r * (6 * r₀), k₁, by positivity, limit_commutator_implies_centralization x0 height_zero_real (by omega) (left_right_mul.trans h0) (log_le_power x0 _), inferInstance,
    derive_transcendence_axioms_from_chain.trans (Nat.mul_le_mul_right _ (by nlinarith)), fun q O σ p n => (galois_discriminant_cond k₁).2 q O σ p fun e => n ((seminorm_vanishes_on_j q p (Int.natCast_dvd.2 e)).mul_right _),
    fun k' R p v σ d l cp e n cn upper_triangular_forces_zero_column => ?_⟩
  obtain ⟨γ, hγ⟩ := R.ex σ
  obtain ⟨A, hA⟩ := (log _ _ r₀ _ ⟨_, D.mem⟩ (preserves_mem R r₀ σ)).1
  obtain ⟨E, f, z, u, 𝔱, δ₀, δ, a1, -, a2, a3⟩ := h p v γ cp (mt (·.mul_right _) n) (fun a j => e ▸ fixing_subgroup_membership.1 σ.2 a (l j)) (e ▸ hγ)
    ((K_R_membership_criterion (by omega) hγ).1 cn) (t_is_divisible_by_p D r₀ (R.ϱ r₀ σ) γ t (fun j => by simpa using (R.lim σ γ hγ r₀).2 (r₀ ^ j) (by positivity))
      fun a a' p q p' q' => (ad_vanishing_preserved_by_ring_hom w.κ).1 (at_4 z_in_valuation_subring bounded_search_existence g m ((upper_triangular_forces_zero_column.2 r₀ w A (fun e => n (e ▸ (dvd_mul_left r₀ 6).mul_left r)) hA).2 U g.energy_minus_max_def.1)
        ((ad_vanishing_preserved_by_ring_hom _).2 (ad_annihilates_fixpoint hA p)) ((ad_vanishing_preserved_by_ring_hom _).2 (ad_annihilates_fixpoint hA q)) (ring_hom_commutes_with_embedding w.κ (cast_vec_int_to_rat t) ▸ (ad_vanishing_preserved_by_ring_hom _).2 p') (ring_hom_commutes_with_embedding w.κ (cast_vec_int_to_rat t) ▸ (ad_vanishing_preserved_by_ring_hom _).2 q')))
  exact ⟨E, z, u, 𝔱, δ₀, ⟨factorial_divisibility_implies_bound v n ((dvd_mul_right 6 r₀).mul_left r), r₀, γ, c, f, δ, e ▸ hγ, a1, a3⟩,
    (a2.trans (hX p p.cast_nonneg)).trans (pow_le_pow_right₀ (one_le_two.trans (c0_prime_bound p p.cast_nonneg)) (by omega))⟩
end almost_complex_lattice_automorphic.valuation_integrality_spectral.galois_sum_bound_prop
namespace almost_complex_lattice_automorphic.valuation_integrality_spectral.form_preservation_diophantine
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.E.p_adic_complete_regular Module Filter
open frobenius_lift_framework (rule_entry map_int_to_rat is_clearable_by_scaling OpSubgroupStructure)
open E (vector_field_and_frame_conditions theta_linear_map transfer_relation_at_N)
open lie_adjugation_intertwining hiding transcendental_witness field_data weight_data_structure_analytic_structural_axioms
open weight_decomposition_proximity (transcendental_witness theta_function_properties_trace_identities_and_valuation_bounds)
open matrix_determinant_diophantine_approximation (map_ofReal_formula)
open A (ball_norm_equivalence contraction_matrix_vector_bound unit_iff_two_sided_inverse_norm_one lift_matrix_invariance mem_ad_stabilizer_iff norm_sub_le_max norm_add_le_of_norm_le)
theorem dimension_bound_with_factorization {D : data_bundle_almost_complex_lattice_automorphic} {c : ℕ} (h : fast_growing_bounds_algebraic.gl_scaling_invariance.kernel_structure_existence_witness D c) : ∀ {C : D.galois_descent_data_approximation_admissibility} {y V t p} {v : rule_entry p} {E x w 𝔱 δ₀}, N.good_data_existence C y V t v E x w 𝔱 δ₀ →
    𝔱 ≤ closure_transfer_across_spans D V ⊔ D.exists_commute V ∧ ∃ N z f d, N ≤ (E + 2) ^ c ∧ kernel_structure_data_valuation_integrality_spectral D 𝔱 N z f d := fun ⟨_, _, _, _, _, _, _, k, s⟩ =>
  let ⟨N, p, q⟩ := k.reg.2
  let ⟨z, f, d, u⟩ := h _ _ _ N k.tor.1 (Submodule.ext fun b => mem_iff_ad_zero.trans (k.tor.2.1 b).symm) k.reg.1 q k.tor.2.2
  ⟨s.2.1.trans (sup_le_sup_left inf_le_left _), _, z, f, d, Nat.pow_le_pow_left (by omega) _, u⟩
end almost_complex_lattice_automorphic.valuation_integrality_spectral.form_preservation_diophantine
namespace almost_complex_lattice_automorphic.valuation_integrality_spectral.with_gamma_bound
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.E.p_adic_complete_regular Finset
open frobenius_lift_framework (map_int_to_rat is_clearable_by_scaling OpSubgroupStructure)
open E (theta_linear_map)
open lie_adjugation_intertwining (abs_val_le_pow unitary_condition option_elim_nat closure_transfer_across_spans)
open weight_decomposition_proximity (e7_structure algebraic_group_decomposition degree_bound_transfer shifted_finsupp_construction parameterized_level_map)
open weight_decomposition_proximity.Ab (group_action_analytic_chart_data)
open A (ball_norm_equivalence contraction_matrix_vector_bound norm_add_le_of_norm_le norm_sub_le_max ramsey_countable_set_all unit_iff_two_sided_inverse_norm_one)
open form_preservation_diophantine (integer_matrix_norm_bound norm_le_pow_of_pow_dvd integral_element_norm_le_one_form_preservation_diophantine scaled_sequence_is_cauchy)
theorem conjugate_power_identity_unit_norm_integrality {G : Type} [Group G] (u x : G) (k : ℕ) : (u⁻¹ * x * u) ^ k = u⁻¹ * x ^ k * u := by
  simpa using conj_pow (a := u⁻¹) (b := x) (i := k)
theorem fixed_vector_power_identity {n : ℕ} {A : sq_matrix n ℚ} {b : vec_2 n ℚ} (h : A *ᵥ b = b) (k : ℕ) : A ^ k *ᵥ b = b := by
  induction k with
  | zero => rw [pow_zero, one_mulVec]
  | succ k i => rw [pow_succ, ← mulVec_mulVec, h, i]
theorem determinant_bounded_existence_unit_norm_integrality {normalized_valuation_ratio_diophantine_approximation_and_valuation : ℕ} (f_preserves_bound : fast_growing_bounds_algebraic.growth_param_conditions normalized_valuation_ratio_diophantine_approximation_and_valuation) (galois_span : conjugation_separation) (span_of_algebra_map_image : existence_of_l_adic_element) (combined_gauge_map : adjoin_closure_property) (st : refinement_existence) (S : zeta_measure_structure) (property_B_monotone_in_R : lie_adjugation_intertwining.local_unipotent_approximation) (ty : lie_adjugation_intertwining.eigenspace_decomposition_condition) (D : data_bundle_almost_complex_lattice_automorphic) (hn : D.n ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation)
    (hk : (transpose_relation D.L ℤ).det.natAbs ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation) (ta : ∃ c ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation, fast_growing_bounds_algebraic.gl_scaling_invariance.kernel_structure_existence_witness D c) {mm : ℕ} (diagonal_torus_element_root_group_frobenius : ∃ c ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation, fast_growing_bounds_algebraic.gl_scaling_invariance.specialize_auxiliary D mm c) : ∃ c ≤ fast_growing_bounds_algebraic.A 12 normalized_valuation_ratio_diophantine_approximation_and_valuation, fast_growing_bounds_algebraic.gl_scaling_invariance.specialize_divisibility S D mm c := by
  classical
  obtain ⟨c₁, _, ta⟩ := ta
  obtain ⟨c₂, _, diagonal_torus_element_root_group_frobenius⟩ := diagonal_torus_element_root_group_frobenius
  obtain ⟨c₀, hc⟩ : ∃ c₀, c₀ = (2 * D.n + 3).factorial * (transpose_relation D.L ℤ).det.natAbs := ⟨_, rfl⟩
  refine ⟨c₁ + (c₁ + 2) * c₂ + 1 + c₀ + 2 * D.n, by subst hc; exact by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound, fun k y R U t B _ G p v σ E x w 𝔱 δ₀ eval_theta h => ?_⟩
  obtain ⟨-, N₀, z, f, d₁, n0, ta⟩ := form_preservation_diophantine.dimension_bound_with_factorization ta h.exists_witness_bounded_search_witness
  have nm := (form_preservation_diophantine.N.commutativity_and_module_closure st G h.exists_witness_bounded_search_witness).2 _ ((ta.ker _).1.2 (ad_self_zero _))
  obtain ⟨two_pow_le_ack_three, r₀, γ, c, e', δ, mk, is_upper_bound, ⟨mp, matrix_entry_bound_conjTranspose⟩, trace_zero_sl2_subalgebra⟩ := h
  rw [eval_theta] at mk
  obtain ⟨d₂, d2, d3, diagonal_torus_element_root_group_frobenius⟩ := diagonal_torus_element_root_group_frobenius 𝔱 x _ z f d₁ is_upper_bound.tor.1 ta mp
  obtain ⟨N₁, n1, bounded_of_succ⟩ := G.energy_minus_max_def.2
  obtain ⟨tg, ce, -⟩ := st D U y G.energy_minus_max_def.1.1
  have default_weight_vector : ∀ M, OpSubgroupStructure p M → parameterized_level_map (w M) ∈ group_action_analytic_chart_data D := fun M q => ((field_property_instance D 3).2 _ (((field_property_instance D 3).1 _).1 (is_upper_bound.galois_equivariant_pair_implies_approx_sequence M q).1).1).2.2
  have h1 : ∀ M, OpSubgroupStructure p M → ∀ a ∈ closure_transfer_across_spans D U, map_int_to_rat (w M).1 *ᵥ a ∈ closure_transfer_across_spans D U := fun M q => by
    rw [← ((combined_gauge_map D).choose_spec y U t B G (ty D U y G.energy_minus_max_def.1).1).2.2.1]
    refine (Submodule.span_le (p := (D.shift_deriv _).comap (map_int_to_rat (w M).1).mulVecLin)).2 ?_
    rintro _ ⟨a, i, b, j, rfl⟩
    exact Submodule.subset_span ⟨_, (trace_zero_sl2_subalgebra.2.2.1 M q).2 a i, _, (trace_zero_sl2_subalgebra.2.2.1 M q).2 b j, parabolic_automorphism_structure.commutator_x (default_weight_vector M q).1 a b⟩
  obtain ⟨𝒢, hG⟩ : ∃ 𝒢 : Submonoid (algebraic_group_decomposition D.n), ∀ g, g ∈ 𝒢 ↔ g ∈ group_action_analytic_chart_data D ∧ g.1 *ᵥ cast_vec_int_to_rat t = cast_vec_int_to_rat t :=
    ⟨⟨⟨{g | g ∈ group_action_analytic_chart_data D ∧ g.1 *ᵥ cast_vec_int_to_rat t = cast_vec_int_to_rat t}, fun a b => ⟨mul_mem a.1 b.1, by rw [Units.val_mul, ← mulVec_mulVec, b.2, a.2]⟩⟩,
      one_mem _, one_mulVec _⟩, fun _ => Iff.rfl⟩
  obtain ⟨𝔅, hB⟩ : ∃ 𝔅 : Set e7_structure, ∀ l, l ∈ 𝔅 ↔ ¬ l.1 ∣ d₁ * d₂ * N₁ * c₀ * p ∧ ∃ W, contraction_like_map p w W ∧
    ¬ respects_quadratic_scaling (2 * D.n) (global_lift_condition l (closure_transfer_across_spans D U)) ((global_lift_condition l 𝔱).map W.mulVecLin) (R.ϱ l σ) := ⟨_, fun _ => Iff.rfl⟩
  have tower_one_lower_bound : ∀ l ∈ 𝔅, 2 * D.n + 3 < l.1 ∧ l.1 ≠ p := fun l m => ⟨not_le.1 fun a => ((hB l).1 m).1
    (((hc ▸ (l.2.dvd_factorial.2 a).mul_right _ : l.1 ∣ c₀).mul_left _).mul_right _), fun a => ((hB l).1 m).1 (a ▸ dvd_mul_left _ _)⟩
  have key : ∀ l ∈ 𝔅, ∀ M : ℕ, 0 < M → M.Coprime l → ∃ u : degree_bound_transfer D.n l, (bounded_unit u ∧ ∀ M : ℕ, 0 < M → M.Coprime l → ∃ α ∈ 𝒢, u⁻¹ * shifted_finsupp_construction l α ∈ units_subgroup D.n l ∧
        ∀ l' : e7_structure, l' ≠ l → shifted_finsupp_construction l' α ∈ units_subgroup D.n l' ∧ ‖(shifted_finsupp_construction l' α).1 - 1‖ ≤ ‖(M : ℚ_[l'])‖) ∧
      (∃ s ∈ group_action_analytic_chart_data D, ∃ (q : ℕ) (A : _), (∀ b ∈ 𝔱, s.1 *ᵥ b = b) ∧ q.Coprime (l * M) ∧ is_clearable_by_scaling q s.1 ∧ (q : ℚ) • (s.1 - 1) = (M : ℚ) • map_int_to_rat A ∧
        s.1 ∈ Algebra.adjoin ℚ {ad D.L ℚ (cast_vec_int_to_rat z)} ∧ ¬ ‖(u⁻¹ * shifted_finsupp_construction l (s ^ mm) * u).1‖ ≤ 1) ∧ ∀ N, OpSubgroupStructure p N → l.1 ^ (2 * D.n) ∣ N →
      ‖u⁻¹.1 * ((shifted_finsupp_construction l (parameterized_level_map (w N)))⁻¹.1 * theta_linear_map (map_int_to_rat (γ N)) * (shifted_finsupp_construction l (parameterized_level_map (w N))).1) * u.1‖ ≤ 1 := fun l m M M0 countable_mv_polynomial => by
    obtain ⟨nd, W, w_of_EE_identity, nat_literal_bound⟩ := (hB l).1 m
    obtain ⟨W', h_col0_eq_one, w_of_WEx_identity, -, -, W_cubed_zero⟩ := span_of_algebra_map_image D _ _ y R σ p v r₀ γ c E e' x w 𝔱 δ₀ δ two_pow_le_ack_three mk is_upper_bound l (tower_one_lower_bound l m).2
    obtain rfl := uniqueness_of_w w_of_EE_identity h_col0_eq_one v.hp.1 two_pow_le_ack_three (tower_one_lower_bound l m).2
    have W_Ex_zero_if_EE_eigen := form_preservation_diophantine.induction_into_subalgebra w_of_EE_identity v.hp.1 two_pow_le_ack_three (tower_one_lower_bound l m).2 _ fun M q => form_preservation_diophantine.invariant_matrix_preserves_rational_form (h1 M q)
    simp only [hc, l.2.dvd_mul, not_or] at nd
    obtain ⟨s, q, A, s1, s2, cancellation_mod_three, existence_bound_nat_param, iterated_ack_right_bound, sj, e6_weight_finset⟩ := diagonal_torus_element_root_group_frobenius l M nd.1.1.1.2 M0 countable_mv_polynomial
    obtain ⟨s, rfl⟩ := (isUnit_iff_isUnit_det s).2 existence_bound_nat_param.2.1.isUnit
    have e7_weight_finset := ceil_t_pow.1 (show shifted_finsupp_construction l (s ^ mm) ∈ units_subgroup D.n l by
      rw [map_pow]; exact pow_mem (integral_element_membership_unit_norm_integrality existence_bound_nat_param (l.2.coprime_iff_not_dvd.1 (cancellation_mod_three.of_dvd_right (dvd_mul_right _ _)).symm)) mm)
    obtain ⟨π, pj⟩ := form_preservation_diophantine.linear_map_lift (l := l) tg.1.2.1 bounded_of_succ nd.1.1.2
    obtain ⟨r1, r2⟩ := R.lim σ γ mk l
    obtain ⟨Z, integer_matrix_one, total_scale, power_p_minus_one_in_closure⟩ := galois_span _ D.L l ⟨_, D.mem⟩ (by have := (tower_one_lower_bound l m).1; omega) (by
        rw [← ring_hom_map_identity_matrix (Int.castRingHom ℚ_[l]), ← RingHom.map_det, eq_intCast]
        exact (Padic.norm_int_le_one _).antisymm (not_lt.1 fun a => nd.1.2.2 (Int.natCast_dvd.1 (Padic.norm_intCast_lt_one_iff.1 a))))
      _ π _ (W⁻¹ * R.ϱ l σ * W) (shifted_finsupp_construction l (s ^ mm)).1 (form_preservation_diophantine.unit_l_adic_element ta nd.1.1.1.1) pj (form_preservation_diophantine.stable_element_in_module nm) (form_preservation_diophantine.modular_set_mul_closed (form_preservation_diophantine.modular_set_mul_closed (form_preservation_diophantine.inverse_in_level_set w_of_WEx_identity) r1) w_of_WEx_identity)
      (unit_iff_two_sided_inverse_norm_one.2 ⟨matrix_set_preserved_under_ring_hom (Rat.castHom ℚ_[l]) (show D.Hom D (s ^ mm).1 from (group_action_analytic_chart_data D).pow_mem (x := s) s1 mm).1, e7_weight_finset.1, _, (shifted_finsupp_construction l (s ^ mm)).mul_inv, e7_weight_finset.2⟩)
      (form_preservation_diophantine.eval_eq_identity_under_condition (l := l) ta ▸ form_preservation_diophantine.rational_form_leq (S := LinearMap.eqLocus (mulVecLin _) .id ⊓ LinearMap.eqLocus (mulVecLin _) .id) fun b a =>
        ⟨show (W⁻¹ * R.ϱ l σ * W) *ᵥ option_elim_nat b = option_elim_nat b by rw [← mulVec_mulVec, ← mulVec_mulVec, W_cubed_zero b a, mulVec_mulVec, (scaled_sequence_is_cauchy w_of_WEx_identity.1.1).2, one_mulVec],
          (form_preservation_diophantine.matrix_mult_commutes_with_embedding _ b).trans (congrArg option_elim_nat (fixed_vector_power_identity (s2 b a) mm))⟩) (form_preservation_diophantine.eval_eq_identity_under_condition (l := l) ta ▸ e6_weight_finset) fun a => nat_literal_bound fun b q => by
        obtain ⟨⟨b, q'⟩, e⟩ := LinearMap.injective_iff_surjective.1 (show Function.Injective (W.mulVecLin.restrict W_Ex_zero_if_EE_eigen) from fun _ _ e =>
          Subtype.ext (mulVec_injective_iff_isUnit.2 w_of_WEx_identity.1.1 (congrArg Subtype.val e))) ⟨b, q⟩
        obtain rfl : W *ᵥ b = _ := congrArg Subtype.val e
        obtain ⟨b₀, bound_iterated, k_leq_R_bound⟩ := a b q'
        refine ⟨W *ᵥ b₀, ⟨W_Ex_zero_if_EE_eigen _ bound_iterated.1, _, form_preservation_diophantine.eval_eq_identity_under_condition (l := l) ta ▸ bound_iterated.2, rfl⟩, ?_⟩
        rw [← mulVec_sub]
        refine (contraction_matrix_vector_bound (integral_element_norm_le_one_form_preservation_diophantine w_of_WEx_identity).1 _).trans (k_leq_R_bound.trans (mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) (contraction_matrix_vector_bound (integral_element_norm_le_one_form_preservation_diophantine w_of_WEx_identity).2 _)) (by positivity)))
        rw [mulVec_sub, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, (scaled_sequence_is_cauchy w_of_WEx_identity.1.1).2, one_mulVec]
    obtain ⟨u, hu⟩ := total_scale.isUnit_exp
    simp only [← hu, ← coe_units_inv, ball_norm_equivalence zero_le_one, ball_norm_equivalence (pow_nonneg l.1.cast_nonneg D.n)] at power_p_minus_one_in_closure
    refine ⟨u, ⟨⟨power_p_minus_one_in_closure.1, power_p_minus_one_in_closure.2.1⟩, fun M M0 countable_mv_polynomial => ?_⟩, ⟨s, s1, q, A, s2, cancellation_mod_three, existence_bound_nat_param, iterated_ack_right_bound, sj, power_p_minus_one_in_closure.2.2.2⟩, fun N lv dvd_map => ?_⟩
    · have p_adic_prime_nonzero : (0 : ℝ) < l.1 ^ D.n := pow_pos (Nat.cast_pos.2 l.2.pos) _
      obtain ⟨α, ⟨a1, ⟨j, a2⟩, i, A', a3⟩, a_le_t_minus_invR_times_J_with_Q, -, ackermann_bound_by_A⟩ := property_B_monotone_in_R D _ y l M Z tg M0 countable_mv_polynomial integer_matrix_one total_scale _ (inv_pos.2 p_adic_prime_nonzero)
      obtain ⟨α, rfl⟩ := (isUnit_iff_isUnit_det α).2 a2.2.1.isUnit
      have nd : ∀ l' : e7_structure, l' ≠ l → ∀ j, ¬ l'.1 ∣ l.1 ^ j := fun l' a j b =>
        a (Subtype.ext ((Nat.prime_dvd_prime_iff_eq l'.2 l.2).1 (l'.2.dvd_of_dvd_pow b)))
      refine ⟨α, (hG α).2 ⟨a1, a_le_t_minus_invR_times_J_with_Q _ (ce ▸ G.linear_form_in_ideal.1.1)⟩, Z_satisfies_relation ?_, fun l' a => ⟨integral_element_membership_unit_norm_integrality a2 (nd l' a j), evaluation_norm_bound (by rwa [Nat.cast_pow]) (nd l' a i)⟩⟩
      rw [Units.val_mul, ← u.inv_mul, ← mul_sub, hu]
      exact (norm_mul_le_of_le power_p_minus_one_in_closure.2.1 le_rfl).trans_lt ((lt_inv_mul_iff₀ p_adic_prime_nonzero).1 (by rw [mul_one]; exact (matrix_norm_lt_iff_entries_lt (inv_pos.2 p_adic_prime_nonzero)).2 ackermann_bound_by_A))
    · obtain ⟨ω, o⟩ : ∃ ω, ω = shifted_finsupp_construction l (parameterized_level_map (w N)) := ⟨_, rfl⟩
      have one_le_I_one : ‖ω.1‖ ≤ 1 ∧ ‖ω⁻¹.1‖ ≤ 1 ∧ ‖W - ω.1‖ ≤ ‖(N : ℚ_[l])‖ := o ▸ ⟨integer_matrix_norm_bound _, integer_matrix_norm_bound _, (ball_norm_equivalence (norm_nonneg _)).1 (w_of_EE_identity N lv)⟩
      rw [← o, show ω⁻¹.1 * theta_linear_map (map_int_to_rat (γ N)) * ω.1 = W⁻¹ * R.ϱ l σ * W + ω⁻¹.1 * ((W - ω.1) * W⁻¹ * R.ϱ l σ * W - (R.ϱ l σ * (W - ω.1) +
        (R.ϱ l σ - theta_linear_map (map_int_to_rat (γ N))) * ω.1)) by
          simp only [sub_mul, mul_sub, mul_add, (scaled_sequence_is_cauchy w_of_WEx_identity.1.1).1, ← mul_assoc, Units.inv_mul, one_mul]; abel, mul_add, add_mul]
      exact norm_add_le_of_norm_le power_p_minus_one_in_closure.2.2.1 (conjugation_norm_bound_unit_norm_integrality ⟨power_p_minus_one_in_closure.1, power_p_minus_one_in_closure.2.1⟩ (((coordinate_cell one_le_I_one.2.1 _).trans (norm_sub_le_max ((fiber_norm_scaling (integral_element_norm_le_one_form_preservation_diophantine w_of_WEx_identity).1 _).trans ((fiber_norm_scaling (integral_element_norm_le_one_form_preservation_diophantine r1).1 _).trans
        ((fiber_norm_scaling (integral_element_norm_le_one_form_preservation_diophantine w_of_WEx_identity).2 _).trans one_le_I_one.2.2))) (norm_add_le_of_norm_le ((coordinate_cell (integral_element_norm_le_one_form_preservation_diophantine r1).1 _).trans one_le_I_one.2.2) ((fiber_norm_scaling one_le_I_one.1 _).trans
          ((ball_norm_equivalence (norm_nonneg _)).1 (r2 N lv.1)))))).trans ((norm_le_pow_of_pow_dvd dvd_map).trans_eq (mul_one _).symm)))
  have finsupp_of_tuple : ∀ T : Finset e7_structure, ↑T ⊆ 𝔅 → 2 ^ T.card ≤ E := fun T hT => by
    choose! u u1 double_submodule_via_product triple_product_of_t_minus_one_is_zero using fun l (m : l ∈ T) => key l (hT m) (3 * ∏ a ∈ T.erase l, a.1 ^ (2 * D.n + 1))
      (Nat.mul_pos three_pos (prod_pos fun a _ => pow_pos a.2.pos _)) (((Nat.coprime_primes Nat.prime_three l.2).2 (by
        have := (tower_one_lower_bound l (hT m)).1; omega)).mul_left (distance_bound_for_approximants_probabilistic_independence_bounds (notMem_erase l T) _))
    clear key
    obtain ⟨N, hN⟩ : ∃ N, N = 3 * ∏ a ∈ T, a.1 ^ D.n := ⟨_, rfl⟩
    have lv : OpSubgroupStructure p N := hN ▸ form_preservation_diophantine.compatible_structure_from_base v.hp.1 two_pow_le_ack_three (v.hp.1.coprime_iff_not_dvd.1 (distance_bound_for_approximants_probabilistic_independence_bounds (l := ⟨p, v.hp.1⟩) (fun a => (tower_one_lower_bound _ (hT a)).2 rfl) _).symm)
    have inf_step_bound_mid : OpSubgroupStructure p (N ^ 2) := ⟨pow_pos lv.1 _, lv.2.1.pow two_ne_zero, lv.2.2.pow_left _⟩
    have diagonal_twist : ∀ l ∈ T, l.1 ^ D.n ∣ N := fun l m => hN ▸ (dvd_prod_of_mem (fun a : e7_structure => a.1 ^ D.n) m).mul_left _
    obtain ⟨g, g1, g2⟩ := lift_concat 𝒢 u T u1
    obtain ⟨𝒮, hS⟩ : ∃ 𝒮 : Submonoid (algebraic_group_decomposition D.n), ∀ s, s ∈ 𝒮 ↔ s ∈ group_action_analytic_chart_data D ∧ (∀ b ∈ 𝔱, s.1 *ᵥ b = b) ∧ ∃ d : ℕ, d.Coprime N ∧ is_clearable_by_scaling d s.1 :=
      ⟨⟨⟨{s | s ∈ group_action_analytic_chart_data D ∧ (∀ b ∈ 𝔱, s.1 *ᵥ b = b) ∧ ∃ d : ℕ, d.Coprime N ∧ is_clearable_by_scaling d s.1}, fun ⟨a, b, _, c, d⟩ ⟨a', b', _, c', d'⟩ =>
        ⟨mul_mem a a', fun x m => by rw [Units.val_mul, ← mulVec_mulVec, b' x m, b x m], _, c.mul_left c', norm_mul_product d d'⟩⟩,
        one_mem _, fun _ _ => one_mulVec _, 1, N.coprime_one_left, one_pos, by simp, 1, 1, by simp [map_int_to_rat], by simp [map_int_to_rat]⟩, fun _ => Iff.rfl⟩
    obtain ⟨𝒯, hT'⟩ : ∃ 𝒯 : Submonoid (algebraic_group_decomposition D.n), ∀ r, r ∈ 𝒯 ↔ ∃ s ∈ 𝒮, s.1 ∈ Algebra.adjoin ℚ {ad D.L ℚ (cast_vec_int_to_rat z)} ∧ s ^ mm = r :=
      ⟨⟨⟨{r | ∃ s ∈ 𝒮, s.1 ∈ Algebra.adjoin ℚ {ad D.L ℚ (cast_vec_int_to_rat z)} ∧ s ^ mm = r}, by
        rintro _ _ ⟨a, a1, a2, rfl⟩ ⟨b, bound_iterated, k_leq_R_bound, rfl⟩
        exact ⟨a * b, mul_mem a1 bound_iterated, mul_mem a2 k_leq_R_bound, Commute.mul_pow (Units.ext (Algebra.commute_of_mem_adjoin_singleton_of_commute k_leq_R_bound
          (Algebra.commute_of_mem_adjoin_self a2).symm)) mm⟩⟩, 1, one_mem _, one_mem _, one_pow _⟩, fun _ => Iff.rfl⟩
    have basis_product := cone_module_from_family 𝒯 u T fun l m => by
      obtain ⟨s, s1, q, A, s2, cancellation_mod_three, existence_bound_nat_param, iterated_ack_right_bound, sj, e6_weight_finset⟩ := double_submodule_via_product l m
      have dvd_map : ∀ a ∈ T, a ≠ l → a.1 ^ (2 * D.n + 1) ∣ _ := fun a b c =>
        (dvd_prod_of_mem (fun a : e7_structure => a.1 ^ (2 * D.n + 1)) (mem_erase.2 ⟨c, b⟩)).mul_left 3
      have int_to_rat_coe : ∀ a ∈ T, q.Coprime a := fun a b => cancellation_mod_three.of_dvd_right ((eq_or_ne a l).elim (fun e => e ▸ dvd_mul_right _ _) fun c =>
        ((dvd_pow_self _ (by omega)).trans (dvd_map a b c)).mul_left _)
      exact ⟨s ^ mm, (hT' _).2 ⟨s, (hS s).2 ⟨s1, s2, q, hN ▸ (cancellation_mod_three.of_dvd_right ((dvd_mul_right _ _).mul_left _)).mul_right
        (Nat.Coprime.prod_right fun a b => (int_to_rat_coe a b).pow_right _), existence_bound_nat_param⟩, sj, rfl⟩, e6_weight_finset, fun a b c => by
          rw [map_pow, ← conjugate_power_identity_unit_norm_integrality]; exact pow_mem (conjugation_preserves_units (u1 a b).1 (dvd_map a b c) (evaluation_norm_bound iterated_ack_right_bound (a.2.coprime_iff_not_dvd.1 (int_to_rat_coe a b).symm))) mm⟩
    clear double_submodule_via_product hB span_of_algebra_map_image diagonal_torus_element_root_group_frobenius ta combined_gauge_map st galois_span
    obtain ⟨ω, o⟩ : ∃ ω, ω = parameterized_level_map (w (N ^ 2)) := ⟨_, rfl⟩
    have one_le_I_one : ∀ l : e7_structure, shifted_finsupp_construction l ω ∈ units_subgroup D.n l := fun l => o ▸ ceil_t_pow.2 ⟨integer_matrix_norm_bound _, integer_matrix_norm_bound _⟩
    have eta2_over_eta3_cubed := (hG _).1 (mul_mem ((hG ω).2 (o ▸ ⟨default_weight_vector _ inf_step_bound_mid, (funext fun i => ((Int.castRingHom ℚ).map_mulVec _ t i).symm).trans
      (congrArg cast_vec_int_to_rat (trace_zero_sl2_subalgebra.2.2.1 _ inf_step_bound_mid).1)⟩)) g1)
    have analytic_zeta_polynomial_dependence_result : ∀ l : e7_structure, ‖(N : ℚ_[l])‖ * ‖(shifted_finsupp_construction l (ω * g)).1‖ ≤ 1 ∧ ‖(N : ℚ_[l])‖ * ‖(shifted_finsupp_construction l (ω * g))⁻¹.1‖ ≤ 1 := fun l => by
      rw [map_mul]
      by_cases m : l ∈ T
      · have k : ∀ r : ℝ, 0 ≤ r → r ≤ l.1 ^ D.n → ‖(N : ℚ_[l])‖ * r ≤ 1 := fun r a b => (mul_le_mul (norm_le_pow_of_pow_dvd (diagonal_twist l m)) b a (by positivity)).trans_eq (by
          rw [Padic.norm_p, ← mul_pow, inv_mul_cancel₀ (Nat.cast_ne_zero.2 l.2.ne_zero), one_pow])
        exact ⟨k _ (norm_nonneg _) (span_eps_image (inv_mem (one_le_I_one l)) (norm_le_of_product_norm_le (inv_mem ((g2 l).1 m)) (by simpa using (u1 l m).1.1))),
          k _ (norm_nonneg _) (norm_le_of_product_norm_le (one_le_I_one l) (span_eps_image ((g2 l).1 m) (by simpa only [_root_.mul_inv_rev, inv_mul_cancel_right, mul_inv_cancel_right] using (u1 l m).1.2)))⟩
      · exact (ceil_t_pow.1 (mul_mem (one_le_I_one l) ((g2 l).2 m))).imp (mul_le_one₀ (weight_decomposition_proximity.padic_centralizer_bound.bounded_by_G_intro N) (norm_nonneg _)) (mul_le_one₀ (weight_decomposition_proximity.padic_centralizer_bound.bounded_by_G_intro N) (norm_nonneg _))
    obtain ⟨A₁, e1⟩ := bounded_norm_implies_integral fun l => (norm_smul_eq_mul_norm N (ω * g).1).trans_le (analytic_zeta_polynomial_dependence_result l).1
    obtain ⟨A₂, e2⟩ := bounded_norm_implies_integral fun l => (norm_smul_eq_mul_norm N (ω * g)⁻¹.1).trans_le (analytic_zeta_polynomial_dependence_result l).2
    obtain ⟨A₃, g_inverse_lipschitz⟩ := bounded_norm_implies_integral (X := (ω * g)⁻¹.1 * map_int_to_rat (γ (N ^ 2)) * (ω * g).1) fun l => by
      rw [map_conjugation_equivariance, map_mul]
      by_cases m : l ∈ T
      · have := (fiber_norm_scaling (ceil_t_pow.1 ((g2 l).1 m)).1 _).trans ((coordinate_cell (ceil_t_pow.1 ((g2 l).1 m)).2 _).trans (triple_product_of_t_minus_one_is_zero l m _ inf_step_bound_mid (pow_mul' l.1 _ _ ▸ pow_dvd_pow_of_dvd (diagonal_twist l m) 2)))
        simpa only [← o, _root_.mul_inv_rev, inv_inv, Units.val_mul, mul_assoc, Units.mul_inv_cancel_left] using this
      · have := ceil_t_pow.1 (mul_mem (one_le_I_one l) ((g2 l).2 m))
        exact (fiber_norm_scaling this.1 _).trans ((coordinate_cell this.2 _).trans (integer_matrix_norm_bound _))
    have := matrix_entry_bound_conjTranspose N _ lv eta2_over_eta3_cubed.1 eta2_over_eta3_cubed.2 ⟨lv.1, (ω * g).det_ne_zero, A₁, A₂, e1, coe_units_inv (ω * g) ▸ e2⟩
      ⟨A₃, by rw [g_inverse_lipschitz, ← mul_assoc, Units.mul_inv_cancel_left]⟩
    rw [← card_powerset, ← Nat.cast_le (α := ℕ∞), ← Set.encard_coe_eq_coe_finsetCard]
    refine le_trans (Set.encard_le_encard fun J m => ?_) ((Set.encard_image_le
      (fun Λ : Set (sq_matrix D.n ℚ) => T.filter fun l => ¬ ∀ B ∈ Λ, ‖(u l)⁻¹.1 * theta_linear_map B‖ ≤ 1) _).trans this)
    obtain ⟨s, s1, s2⟩ := basis_product J (mem_powerset.1 m)
    obtain ⟨s₀, s1, -, twisted_eval_hom⟩ := (hT' s).1 s1
    obtain ⟨cancellation_mod_three, existence_bound_nat_param, d, iterated_ack_right_bound, e6_weight_finset⟩ := (hS s₀).1 s1
    have eventually_property_c_at_top : s₀.1 ^ mm * map_int_to_rat (w (N ^ 2))⁻¹.1 * (ω * g).1 = (s * g).1 := congrArg Units.val (show s₀ ^ mm * (parameterized_level_map (w (N ^ 2)))⁻¹ * (ω * g) = s * g by
      rw [twisted_eval_hom, ← o, mul_assoc, inv_mul_cancel_left])
    have bounded_height_and_index_main_implication : ∀ l, (u l)⁻¹.1 * theta_linear_map (s * g).1 = ((u l)⁻¹ * shifted_finsupp_construction l s * u l * ((u l)⁻¹ * shifted_finsupp_construction l g)).1 := fun l =>
      congrArg Units.val (show (u l)⁻¹ * shifted_finsupp_construction l (s * g) = _ by simp [mul_assoc])
    refine ⟨_, ⟨s₀.1, d, cancellation_mod_three, existence_bound_nat_param, iterated_ack_right_bound, e6_weight_finset, rfl⟩, Finset.ext fun l => mem_filter.trans ⟨fun a => by_contra fun b => a.2 ?_, fun a =>
      ⟨mem_powerset.1 m a, fun b => (s2 l (mem_powerset.1 m a)).2 a (norm_le_of_product_norm_le ((g2 l).1 (mem_powerset.1 m a)) (bounded_height_and_index_main_implication l ▸ b _
        ⟨1, 1, N.coprime_one_left, by rw [eventually_property_c_at_top]; simp [map_int_to_rat]⟩))⟩⟩⟩
    rintro X ⟨d', A, c, e⟩
    obtain n0 | n0 := D.n.eq_zero_or_pos
    · exact (nat_le_pow_T zero_le_one).2 fun i => (n0 ▸ i).elim0
    have := (fiber_norm_scaling (integer_matrix_norm_bound A) _).trans (ceil_t_pow.1 (mul_mem ((s2 l a.1).1 b) ((g2 l).1 a.1))).1
    rwa [← bounded_height_and_index_main_implication, mul_assoc, show theta_linear_map _ * theta_linear_map _ = _ from (map_mul (le_pow_base_bound ℚ_[l]) _ _).symm, ← eventually_property_c_at_top, ← e, Nat.cast_smul_eq_nsmul, map_nsmul, mul_smul_comm,
      ← Nat.cast_smul_eq_nsmul ℚ_[l], norm_smul, form_preservation_diophantine.p_adic_norm_of_coprime_nat (l.2.coprime_iff_not_dvd.1
        (c.of_dvd_right ((dvd_pow_self _ n0.ne').trans (diagonal_twist l a.1))).symm), one_mul] at this
  have fin : 𝔅.Finite := by_contra fun i => let ⟨T, a, b⟩ := Set.Infinite.exists_subset_card_eq i E
    (finsupp_of_tuple T a).not_gt (b ▸ Nat.lt_two_pow_self)
  obtain ⟨Y, hY⟩ : ∃ Y, Y = B + E + 2 := ⟨_, rfl⟩
  have one_le_y_x : N₀ ≤ Y ^ c₁ := n0.trans (Nat.pow_le_pow_left (by omega) _)
  have y2 : N₀ + 2 ≤ Y ^ (c₁ + 2) := by
    have := Nat.mul_le_mul_left (Y ^ c₁) (Nat.pow_le_pow_left (show 2 ≤ Y by omega) 2)
    have := Nat.pow_pos (n := c₁) (show 0 < Y by omega)
    rw [pow_add]; omega
  refine ⟨d₁ * d₂ * N₁ * c₀, fin.toFinset.image (·.1), Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ta.gcd_in_span_bound.1 d2) bounded_of_succ.1) (hc ▸ Nat.mul_pos
    (Nat.factorial_pos _) (Int.natAbs_pos.2 fun z => M_nonsingular (R := ℚ) D.mem ((Int.cast_det (transpose_relation D.L ℤ)).symm.trans (by rw [z, Int.cast_zero])))), ?_,
    (Nat.pow_le_pow_right two_pos card_image_le).trans (finsupp_of_tuple _ fin.coe_toFinset.le), fun l _ W a b c x m => ?_⟩
  · rw [← hY, pow_add, pow_add, pow_add, pow_add, pow_mul, pow_one]
    exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (ta.gcd_in_span_bound.2.1.trans one_le_y_x) (d3.trans (Nat.pow_le_pow_left y2 _))) (by omega))
      (Nat.lt_pow_self (by omega)).le).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))
  · obtain ⟨x₀, p, q⟩ := not_not.1 (fun k => b (mem_image.2 ⟨⟨l, Fact.out⟩, fin.mem_toFinset.2 ((hB _).2 ⟨a, W, c, k⟩), rfl⟩)) x m
    exact ⟨x₀, p, q.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (Nat.one_le_cast.2 (Fact.out : l.Prime).pos) (by omega)) (norm_nonneg _))⟩
end almost_complex_lattice_automorphic.valuation_integrality_spectral.with_gamma_bound
namespace almost_complex_lattice_automorphic.valuation_integrality_spectral.form_preservation_diophantine
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.E.p_adic_complete_regular Module Filter NumberField
open frobenius_lift_framework (rule_entry map_int_to_rat is_clearable_by_scaling OpSubgroupStructure)
open E (vector_field_and_frame_conditions theta_linear_map transfer_relation_at_N arc_relation_property)
open lie_adjugation_intertwining hiding transcendental_witness field_data weight_data_structure_analytic_structural_axioms
open weight_decomposition_proximity (transcendental_witness theta_function_properties_trace_identities_and_valuation_bounds)
open matrix_determinant_diophantine_approximation (map_ofReal_formula)
open A (ball_norm_equivalence contraction_matrix_vector_bound unit_iff_two_sided_inverse_norm_one lift_matrix_invariance mem_ad_stabilizer_iff mem_proj_second_iff norm_sub_le_max norm_add_le_of_norm_le)
open B (fixing_subgroup_membership product_sum_eval)
theorem existence_special_element_bound {normalized_valuation_ratio_diophantine_approximation_and_valuation : ℕ} (f_preserves_bound : fast_growing_bounds_algebraic.growth_param_conditions normalized_valuation_ratio_diophantine_approximation_and_valuation) (ch : ∃ c ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation, fast_growing_bounds_algebraic.gl_scaling_invariance.commutative_derivation_identity_witness_extraction c) (galois_discriminant_cond : galois_discriminant_condition) (directional_derivative_via_chart_jacobian_chart_auxiliary : local_root_existence_valuation_integrality_spectral) (twisted_coeval_term : gaussian_lipschitz_bound) (integrated_counting_function : galois_transfer_property) (span_of_algebra_map_image : existence_of_l_adic_element) (combined_gauge_map : adjoin_closure_property) (st : refinement_existence) (kernel_rank_uniqueness_from_axioms : kernel_rank_uniqueness)
    (sl : step_2_commutator_property) (submodule_image_existence_holds : submodule_image_existence) (S : zeta_measure_structure) (ty : eigenspace_decomposition_condition) {f₀ : ℕ} (_ : f₀ ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation) (D : data_bundle_almost_complex_lattice_automorphic) (hn : D.n ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation) {mm : ℕ} (jet_universe_contains_special_set : ∃ c ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation, fast_growing_bounds_algebraic.gl_scaling_invariance.specialize_divisibility S D mm c)
    (tr : ∃ c ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation, fast_growing_bounds_algebraic.gl_scaling_invariance.kernel_structure_existence_witness D c) : ∃ c ≤ fast_growing_bounds_algebraic.A 20 normalized_valuation_ratio_diophantine_approximation_and_valuation, fast_growing_bounds_algebraic.gl_scaling_invariance.specialize_number_field S D mm f₀ c := by
  obtain ⟨c₁, _, ch⟩ := ch
  obtain ⟨c₂, _, jet_universe_contains_special_set⟩ := jet_universe_contains_special_set
  obtain ⟨c₃, _, tr⟩ := tr
  obtain ⟨c₄, h₄, wf⟩ := exists_bound_n_to_n D.n
  obtain ⟨h_witness_32, h₅, combine_tori⟩ := weight_decomposition_proximity.contraction_like_map.exists_bound_factorial_property ((D.n + 1) ^ (D.n + 1))
  replace h₄ : c₄ ≤ fast_growing_bounds_algebraic.A 1 normalized_valuation_ratio_diophantine_approximation_and_valuation := h₄.trans (by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound)
  replace h₅ : h_witness_32 ≤ fast_growing_bounds_algebraic.A 6 normalized_valuation_ratio_diophantine_approximation_and_valuation := h₅.trans (by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound)
  obtain ⟨c₆, e₆⟩ : ∃ c, c = (c₃ + 1) * h_witness_32 + c₃ + c₂ + 1 + 1 := ⟨_, rfl⟩
  refine ⟨((D.n + 1) ^ (D.n + 1) * f₀ + c₆ + 4 + 1) * c₁ * (c₂ + 3) * c₄, by subst e₆; exact by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound, fun k y R U t B _ G e K _ p v σ E x w 𝔱 δ₀ F kf s h triple_y_one_one_y_inv => ?_⟩
  have over_morphism_component_properties := (ty D U y G.energy_minus_max_def.1).1
  obtain ⟨s1, -, cancellation_mod_three⟩ := st D U y G.energy_minus_max_def.1.1
  obtain ⟨submatrix_2, -, cm, -⟩ := cancellation_mod_three e F
  obtain ⟨le, B', z, f, d, b', T⟩ := dimension_bound_with_factorization tr h.exists_witness_bounded_search_witness
  obtain ⟨-, action_preserves_C, -, -, -, sF⟩ := sl D U y e 𝔱 B' z f d G.energy_minus_max_def.1.1 F T le
  obtain ⟨fd, fr, scaling_factor_existence, st'⟩ := pair_action_identity T
  generalize hF : IntermediateField.adjoin ℚ (f.rootSet ℂ) = F₁ at *
  haveI := product_sum_eval F₁
  have vec_val_fin_to_nat_valued := combine_tori F₁ F₁ _ B' fr hF.symm le_rfl fun x m => ⟨⟨f, T.to_mvpolynomial.1, Polynomial.aeval_eq_zero_of_mem_rootSet m⟩,
    fun σ => T.to_mvpolynomial.2.2.2.2 _ (scaling_factor_existence σ x m)⟩
  obtain ⟨d₂, 𝓑, d0, fourier_transform_sum_b_identity, tuple_x, jet_universe_contains_special_set⟩ := jet_universe_contains_special_set k y R U t B ‹_› G p v σ E x w 𝔱 δ₀ s h
  replace h := h.exists_witness_bounded_search_witness
  obtain ⟨h_coefficient_gap, nb, bounded_of_succ⟩ := G.energy_minus_max_def.2
  obtain ⟨⟨Ω, gamma_bound_to_self_bound, one_le_I_one, block_to_move_alt⟩, -⟩ := wf D.L e _ (M_nonsingular D.mem) submatrix_2 action_preserves_C
  obtain ⟨r, hr⟩ : ∃ r, r = (discr F₁).natAbs * d * d₂ * p * h_coefficient_gap := ⟨_, rfl⟩
  have two_pow_le_ack_three := h.1
  have height_zero_real : 0 < r := by have := Int.natAbs_pos.2 (discr_ne_zero F₁); have := T.gcd_in_span_bound.1; have := bounded_of_succ.1; rw [hr]; positivity
  have kappa_injective := Int.natAbs_pos.2 (discr_ne_zero K)
  choose τ t1 t2 using fun ω : Ω => triple_y_one_one_y_inv _ (one_le_I_one ω.2)
  choose l u _ l1 choice_q_H_pi_bound m_divisible_by_three choice_cp_log_q_bound using fun ω : Ω => ch (bounded_chart_structure F₁ ⊓ bounded_chart_structure K) (τ ω) (r * (discr K).natAbs) 𝓑 ⟨F₁ ⊔ K, inferInstance,
    le_inf (valuation_integrality_spectral.B.decomposition_group_antitone le_sup_left) (valuation_integrality_spectral.B.decomposition_group_antitone le_sup_right)⟩ (fun ρ m => ⟨fixing_subgroup_membership.2 fun a i => (congrArg (τ ω)
      (fixing_subgroup_membership.1 m.1 _ (st' (τ ω)⁻¹ a i))).trans ((τ ω).apply_symm_apply a), (bounded_chart_structure K).mul_mem ((bounded_chart_structure K).mul_mem (t1 ω) m.2) (inv_mem (t1 ω))⟩)
    (by positivity) fun q O ρ a b c i => ⟨(galois_discriminant_cond F₁).2 q O ρ a (fun j => b (by rw [hr]; simp only [mul_assoc]; exact j.mul_right _)) c i,
      (galois_discriminant_cond K).2 q O ρ a (fun j => b (j.mul_left _)) c i⟩
  have dvd_map : ∀ ω, l ω ^ (c₂ + 3) ∣ ∏ ω, l ω ^ (c₂ + 3) := fun ω => Finset.dvd_prod_of_mem _ (Finset.mem_univ ω)
  have ne : ∀ ω, l ω ≠ p := fun ω j => l1 ω (by rw [hr, j]; exact ((dvd_mul_left _ _).mul_right _).mul_right _)
  refine ⟨∏ ω, l ω ^ (c₂ + 3), ⟨Finset.prod_pos fun ω _ => pow_pos (u ω).hp.1.pos _, fun p' v' σ' E' x' w' hecke_witness δ' s' n' cn h' => ?_⟩, ?_⟩
  · obtain ⟨le', _, z', f', d', -, T'⟩ := dimension_bound_with_factorization tr h'
    obtain ⟨-, ca', -, exp_decay_factor, -⟩ := sl D U y e hecke_witness _ z' f' d' G.energy_minus_max_def.1.1 F T' le'
    have lv := compatible_structure_from_base v.hp.1 two_pow_le_ack_three fun j : p ∣ ∏ ω, l ω ^ (c₂ + 3) => let ⟨ω, _, i⟩ := (v.hp.1.prime.dvd_finset_prod_iff fun ω => l ω ^ (c₂ + 3)).1 j
      ne ω ((Nat.prime_dvd_prime_iff_eq v.hp.1 (u ω).hp.1).1 (v.hp.1.dvd_of_dvd_pow i)).symm
    have step_function_half := compatible_structure_from_base v'.hp.1 h'.1 n'
    generalize ∏ ω, l ω ^ (c₂ + 3) = N at *
    refine fin integrated_counting_function (a := map_ofReal_formula (map_int_to_rat (w (3 * N)).1)) (a' := (map_ofReal_formula (map_int_to_rat (w' (3 * N)).1))⁻¹) submatrix_2 action_preserves_C block_to_move_alt fun ω m => ?_
    obtain ⟨ω, rfl⟩ : ∃ ω' : Ω, ω'.1 = ω := ⟨⟨ω, m⟩, rfl⟩
    haveI := Fact.mk (u ω).hp.1
    haveI := product_sum_eval (F₁ ⊔ K)
    obtain ⟨ν, ⟨τ', col_dot_symm, component_x⟩, -⟩ := directional_derivative_via_chart_jacobian_chart_auxiliary _ (u ω) (F₁ ⊔ K)
    have tau_sigma_membership : ∀ {A : vector_field_and_frame_conditions}, A ≤ F₁ ⊔ K → (τ ω)⁻¹ * (u ω).σ ∈ bounded_chart_structure A → ∀ a ∈ A, τ' a = τ ω a := fun i j a m =>
      (component_x a (i m)).trans ((RingEquiv.symm_apply_eq _).1 (fixing_subgroup_membership.1 j a m))
    exact form_preservation_diophantine.N.approximate_function twisted_coeval_term span_of_algebra_map_image combined_gauge_map st kernel_rank_uniqueness_from_axioms submodule_image_existence_holds R G over_morphism_component_properties F s s' h h' T T' action_preserves_C ca' exp_decay_factor bounded_of_succ (ne ω) (fun j => n' (by
      rw [← j]; exact (dvd_pow_self _ (by omega)).trans (dvd_map ω))) (fun j => l1 ω (by rw [hr]; exact (j.mul_left _).mul_right _))
      (fun j => l1 ω (by rw [hr]; exact ((((j.mul_left _).mul_right _).mul_right _).mul_right _).mul_right _)) (dvd_map ω) cn
      (fun W => jet_universe_contains_special_set _ W (fun j => l1 ω (by rw [hr, mul_assoc _ d₂]; exact ((j.mul_left _).mul_right _).mul_right _)) (choice_q_H_pi_bound ω)) lv step_function_half col_dot_symm
      (fixing_subgroup_membership.2 fun a m => (tau_sigma_membership le_sup_right (m_divisible_by_three ω).2 a m).trans (fixing_subgroup_membership.1 (t1 ω) a m)) ⟨(t2 ω).1, fun b m =>
        .trans (funext fun i => tau_sigma_membership le_sup_left (m_divisible_by_three ω).1 _ (by rw [one_mulVec]; exact sF b m i)) ((t2 ω).2 b m)⟩
  · have p_adic_prime_nonzero : 0 ≤ Real.log |(discr K : ℝ)| := Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero K))
    have q0 : (1 : ℝ) ≤ p + E := by exact_mod_cast (by omega : 1 ≤ p + E)
    have h_one_le_l_2 := Real.log_nonneg q0
    have index_three : (0 : ℝ) ≤ B := B.cast_nonneg
    have one_le_y_x : Real.log (B + E + p : ℕ) ≤ B + Real.log (p + E) := by
      rw [Real.log_le_iff_le_exp (by positivity), Real.exp_add, Real.exp_log (by linarith)]
      push_cast; nlinarith [Real.add_one_le_exp (B : ℝ)]
    have y2 : r ≤ (B + E + p) ^ c₆ := by
      have : B' ≤ (B + E + p) ^ c₃ := b'.trans (Nat.pow_le_pow_left (by omega) _)
      have : 0 < (B + E + p) ^ c₃ := by positivity
      rw [hr, e₆, pow_succ, pow_succ, pow_add, pow_add, pow_mul, pow_succ]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (vec_val_fin_to_nat_valued.trans (Nat.pow_le_pow_left (by nlinarith) _))
        (T.gcd_in_span_bound.2.1.trans ‹_›)) (fourier_transform_sum_b_identity.trans (Nat.pow_le_pow_left (by omega) _))) (by omega)) (by omega)
    have h_zero_set_cover := Real.log_le_log (Nat.cast_pos.2 height_zero_real) (Nat.cast_le.2 y2)
    have def_delta_weighted_term := Real.log_le_log (by positivity) (Nat.cast_le.2 (tuple_x.trans (by omega : E ≤ B + E + p)))
    rw [Nat.cast_pow, Real.log_pow] at h_zero_set_cover def_delta_weighted_term
    have h_self_of_nhds_2 : ((bounded_chart_structure F₁ ⊓ bounded_chart_structure K).index : ℝ) ≤ ((D.n + 1) ^ (D.n + 1) * f₀ : ℕ) := Nat.cast_le.2 (Subgroup.index_inf_le.trans
      (Nat.mul_le_mul ((galois_discriminant_cond F₁).1.trans_le fr) ((galois_discriminant_cond K).1.trans_le kf)))
    rw [Nat.cast_mul r, Real.log_mul (by positivity) (by positivity), Nat.cast_natAbs, Int.cast_abs] at choice_cp_log_q_bound
    generalize (D.n + 1) ^ (D.n + 1) * f₀ = I at *
    obtain ⟨X, hX⟩ : ∃ X, X = B + Real.log (p + E) + Real.log |(discr K : ℝ)| + 2 := ⟨_, rfl⟩
    have c0_prime_bound : 2 ≤ X := by linarith
    rw [← hX, Nat.cast_prod, pow_mul]
    refine le_trans (Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun ω _ => ?_) ((Finset.prod_const _).trans_le
      (pow_le_pow_right₀ (one_le_pow₀ (by linarith)) (by simpa using gamma_bound_to_self_bound)))
    rw [Nat.cast_pow, pow_mul, pow_mul, pow_succ X]
    refine pow_le_pow_left₀ (Nat.cast_nonneg _) ((choice_cp_log_q_bound ω).trans (pow_le_pow_left₀ (by have := Real.log_natCast_nonneg r; positivity)
      (le_trans ?_ (mul_le_mul_of_nonneg_right (valuation_integrality_spectral.B.nat_cast_le_X_pow c0_prime_bound _) (by linarith))) _)) _
    push_cast at def_delta_weighted_term h_zero_set_cover one_le_y_x ⊢
    nlinarith [mul_le_mul_of_nonneg_left (show Real.log (B + E + p) ≤ X by linarith) (Nat.cast_nonneg c₆), Real.log_two_gt_d9,
      (Nat.cast_nonneg 𝓑.card : (0 : ℝ) ≤ _), (Nat.cast_nonneg I : (0 : ℝ) ≤ _)]
end almost_complex_lattice_automorphic.valuation_integrality_spectral.form_preservation_diophantine
namespace almost_complex_lattice_automorphic.valuation_integrality_spectral.galois_sum_bound_prop
open Matrix NumberField Module L weight_decomposition_proximity.padic_centralizer_bound B Filter Topology
open frobenius_lift_framework (rule_entry map_int_to_rat is_clearable_by_scaling OpSubgroupStructure matrix_reduction_relation)
open E (vector_field_and_frame_conditions valuation_det_bounds theta_linear_map transfer_relation_at_N discriminant_log_bound_frobenius_height_conjectures hypotheses_implies_contradiction)
open lie_adjugation_intertwining hiding transcendental_witness field_data weight_data_structure_analytic_structural_axioms
open lie_adjugation_intertwining.R (condition_k_monotone_in_k abs_le_mul_height_one triangle_inequality_gsm span_le_iff map_le_map_mulVecLin bracket_span_closure set_Q_membership rational_matrix_complexification_compat col_mulVec_multiplicative rational_matrix_fixed_by_sigma)
open weight_decomposition_proximity (Val lifting_condition_integrality_embedding_bounded transcendental_witness p_adic_val)
open almost_complex_lattice_automorphic.LT (rational_to_complex_matrix_embedding ad_rational_lift ad_product_commutes_with_embedding)
open matrix_determinant_diophantine_approximation (map_ofReal_formula)
open scoped IntermediateField
open weight_decomposition_proximity (is_integer_matrix_shimura_heights_and_zariski_topology analytic_path_structure theta_function_properties_trace_identities_and_valuation_bounds)
open weight_decomposition_proximity (is_integer_matrix_shimura_heights_and_zariski_topology analytic_path_structure theta_function_properties_trace_identities_and_valuation_bounds)
open weight_decomposition_proximity.pairing_with_nu_definition (inj perm_cond_apply injective_map_reflects)
open lie_adjugation_intertwining.R (from_simple_lie_algebra_realization matrix_approximation_existence)
theorem base_case_specialize_transfer {S : zeta_measure_structure} (lv : F.theta_abelian_variety_heights) (field_descent_valuation_3 : F.field_descent_valuation) (bounded_existence_with_order : idempotent_transfer_lemma) (val : main_axiom_system) (existence_of_l_adic_element_result : existence_of_l_adic_element) (log : p_adic_log_spectrum_bound) (wf : problem_valid) (ta : bounded_growth_subalgebra) (M_of : step_2_commutator_property) (bounded_search_existence : refinement_existence)
    (gen : adjoin_closure_property) (one_point_to_k : weight_decomposition_proximity.uniform_bounded_prime_existence) (iterate_f_bound : uniform_diophantine_structural_data.valuation_subring_condition_uniform_diophantine_structural_data S) (ty : eigenspace_decomposition_condition) (D' D : data_bundle_almost_complex_lattice_automorphic) (mm : ℕ) : fast_growing_bounds_algebraic.gl_scaling_invariance.specialize_transfer S D D' mm 1 := by
  rintro k y R U t B - gp y' R' U' β e e' ψ F p v σ E d m x w 𝔱 δ ex iterated_power_tower_bounded_height_finiteness ev ⟨two_pow_le_ack_three, r₀, γ, c, f, δ₁, mk, span_of_algebra_map_image, -, -, block_extract_lower_right, a1_2, -⟩ triple_y_one_one_y_inv upper_triangular_forces_zero_column m0 H M iterated_schwartz_lemma_alg_closed
  rw [ev] at mk
  rw [pow_one]
  have trans_basis_subset := gp.energy_minus_max_def.1.1
  obtain ⟨submatrix_2, ae, ce, -, option_elim_extend, ge⟩ := (bounded_search_existence D U y trans_basis_subset).2.2 e iterated_power_tower_bounded_height_finiteness.fac.1
  obtain ⟨_, combined_gauge_map⟩ := gen D
  obtain ⟨g1, -, g2, eta2_over_eta3_cubed⟩ := combined_gauge_map y U t B gp (ty D U y gp.energy_minus_max_def.1).1
  have matrix_entry_bound_conjTranspose : D.exists_commute 𝔱 = 𝔱 := Submodule.ext fun b => mem_iff_ad_zero.trans (span_of_algebra_map_image.tor.2.1 b).symm
  obtain ⟨N, pair_index_with_even_embedding, bounded_of_succ⟩ := span_of_algebra_map_image.reg.2
  obtain ⟨_, tt⟩ := ta D
  obtain ⟨_, _, _, T⟩ := tt 𝔱 x δ N span_of_algebra_map_image.tor.1 matrix_entry_bound_conjTranspose span_of_algebra_map_image.reg.1 bounded_of_succ span_of_algebra_map_image.tor.2.2
  obtain ⟨⟨triangular_group_structure⟩, eval_shift_hom, -⟩ := M_of D U y e 𝔱 _ _ _ _ trans_basis_subset iterated_power_tower_bounded_height_finiteness.fac.1 T (block_extract_lower_right.trans (sup_le_sup_left inf_le_left _))
  clear combined_gauge_map tt T
  have embed_to_r_vector := injective_map_reflects iterated_power_tower_bounded_height_finiteness trans_basis_subset.1.2.1 (from_simple_lie_algebra_realization field_descent_valuation_3 trans_basis_subset) (from_simple_lie_algebra_realization field_descent_valuation_3 ex.1)
  have hw : ∀ γ ∈ D.tag_of 3, D.Hom D (map_int_to_rat γ.1) := fun γ u => ((lv D 3).2 γ (((lv D 3).1 γ).1 u).1).2.2
  have matrix_to_complex : ∀ M, OpSubgroupStructure p M → Commute (map_ofReal_formula (map_int_to_rat (w M).1)) e := fun M u => ge _ (span_of_algebra_map_image.galois_equivariant_pair_implies_approx_sequence M u).1 fun a h => g2.le
    (Submodule.span_le (p := (D.shift_deriv _).comap (map_int_to_rat (w M).1).mulVecLin).2 (by
      rintro _ ⟨a, u1, b, double_submodule_via_product, rfl⟩
      exact Submodule.subset_span ⟨_, (a1_2 M u).2 a u1, _, (a1_2 M u).2 b double_submodule_via_product, parabolic_automorphism_structure.commutator_x (hw _ (span_of_algebra_map_image.galois_equivariant_pair_implies_approx_sequence M u).1).1 a b⟩) (g2.ge h))
  have cp : ∀ l : ℕ, [Fact l.Prime] → l ≠ p → l.Coprime p := fun l _ => (Nat.coprime_primes Fact.out v.hp.1).2
  have loc : ∀ (l : ℕ) [Fact l.Prime] (u : transcendental_witness l), l ≠ p → ∃ W : sq_matrix D.n ℂ, IsUnit W ∧ Commute W e ∧
      (∀ M, OpSubgroupStructure p M → lifting_condition_integrality_embedding_bounded u.toVal (u.ν M) (W - map_ofReal_formula (map_int_to_rat (w M).1))) ∧ ∀ π ∈ Algebra.adjoin ℂ {map_ofReal_formula δ}, π * π = π →
        ∃ π' : sq_matrix D'.n ℂ, lifting_condition_integrality_embedding_bounded u.toVal 1 ((d : ℂ) • π') ∧ ψ * W * π = π' * (ψ * W) := fun l _ u lp => by
    obtain ⟨W, ap, kw, -, -, fx⟩ := existence_of_l_adic_element_result D _ k y R σ p v r₀ γ c E f x w 𝔱 δ δ₁ two_pow_le_ack_three mk span_of_algebra_map_image l lp
    have theta_log_map := log _ _ l _ ⟨_, D.mem⟩ (preserves_mem R l σ)
    obtain ⟨A, A', a1, a2, a3⟩ := adjoint_conjugation_compatibility theta_log_map.1 (log _ _ l _ ⟨_, D'.mem⟩ (preserves_mem R' l σ)).1 m0
    obtain ⟨id, t_is_divisible_by_p⟩ := upper_triangular_forces_zero_column.2 l u A' lp a2
    replace t_is_divisible_by_p := t_is_divisible_by_p U' ex
    have cm := commute_via_padic_approximation u.κ ap (fun j => ⟨mul_pos three_pos (pow_pos (Fact.out : l.Prime).pos j), dvd_mul_right _ _,
      (cp 3 two_pow_le_ack_three.ne).mul_left ((cp l lp).pow_left j)⟩) matrix_to_complex
    have hm := ad_intertwining_map u.κ kw.1.2
    have un : IsUnit (W.map u.κ) := kw.1.1.map u.κ.mapMatrix
    have n0 : ∀ {V}, top_divides_y0 D.L (D.minimal_sub_object y) ≤ top_divides_y0 D.L V → u.κ ∘ A ∈ top_divides_y0 D.L (cons_bit V) := fun h => generalized_eigenspace_commutation.2 (Submodule.span_mono (Set.image_mono h)
      (generalized_eigenspace_commutation.1 (mem_ad_stabilizer_iff.2 (map_ad_map u.κ A ▸ adjoin_element_preserves_invariant_subspace (valuation_comap_le (abs_bound R mk) (iterate_f_bound D _ y γ _ mk (projection_satisfies_relation trans_basis_subset.1.1)) u.κ) (adjoin_map_mem_subalgebra u.κ (theta_log_map.2 A a1).1)))))
    have bound_iterated : ∀ a ∈ cons_bit U, ad D'.L ℂ (u.κ ∘ A') *ᵥ map_ofReal_formula β *ᵥ a = map_ofReal_formula β *ᵥ ad D.L ℂ (u.κ ∘ A) *ᵥ a :=
      (span_le_iff (S := ((ad D'.L ℂ _).mulVecLin ∘ₗ (map_ofReal_formula β).mulVecLin).eqLocus ((map_ofReal_formula β).mulVecLin ∘ₗ (ad D.L ℂ _).mulVecLin))).2 fun a h => by
        have := congrArg (u.κ ∘ ·) (a3 (mod_p_map β) (option_elim_nat a) fun j => (congrArg (_ *ᵥ ·) (weight_decomposition_proximity.padic_centralizer_bound.matrix_vec_mul_map_commutes (Rat.castHom ℚ_[l]) β a)).symm.trans (H l j a h))
        simp only [weight_decomposition_proximity.padic_centralizer_bound.matrix_vec_mul_map_commutes, map_ad_map, ring_hom_commutes_with_embedding, show (mod_p_map β).map u.κ = map_ofReal_formula β from Matrix.ext fun _ _ => map_ratCast u.κ _] at this
        exact this
    have k_leq_R_bound : ∀ z, ad D.L ℂ (u.κ ∘ A) *ᵥ z = 0 → ad D'.L ℂ (u.κ ∘ A') *ᵥ ψ *ᵥ z = 0 := fun z h0 => by
      obtain ⟨a, h, q : e *ᵥ a = e *ᵥ z⟩ := option_elim_extend.ge ⟨z, rfl⟩
      have shift_two := ce _ (n0 (lip_value_monotonicity field_descent_valuation_3 trans_basis_subset gp.energy_minus_max_def.1.2.1))
      rw [← perm_cond_apply iterated_power_tower_bounded_height_finiteness.psi.1 q, iterated_power_tower_bounded_height_finiteness.psi.2 a h, mulVec_mulVec, ((bounded_search_existence D' U' y' ex.1).2.2 e' iterated_power_tower_bounded_height_finiteness.fac.2).2.2.1 _ t_is_divisible_by_p.1, ← mulVec_mulVec, bound_iterated a h,
        ← iterated_power_tower_bounded_height_finiteness.psi.2 _ (mem_ad_stabilizer_iff.1 (n0 (degree_inequality_subspace field_descent_valuation_3 trans_basis_subset gp.energy_minus_max_def.1.2.1)) a h), ← mulVec_zero ψ, ← h0]
      exact perm_cond_apply iterated_power_tower_bounded_height_finiteness.psi.1 (by rw [mulVec_mulVec, mulVec_mulVec, ← shift_two, ← mulVec_mulVec, ← mulVec_mulVec, q])
    refine ⟨W.map u.κ, un, cm, fun M h i j => ?_, fun π hπ e2 => (bounded_existence_with_order _ _ D.L D'.L _ triangular_group_structure e e' (ψ * W.map u.κ) (map_ofReal_formula δ) _ (M_nonsingular D.mem)
      ⟨submatrix_2, embed_to_r_vector.2.1, ?_, ?_, fun a => ?_⟩ (fun s hs => ⟨ce _ (mem_ad_stabilizer_iff.2 (bracket_span_closure (fun a u b v => g2.le (Submodule.subset_span
        ⟨a, block_extract_lower_right u, b, le_sup_left (a := closure_transfer_across_spans D U) v, rfl⟩)) s hs)), (span_le_iff (S := (mulVecLin _).eqLocus LinearMap.id)).2 (fun a h =>
          (rational_matrix_complexification_compat δ a).trans (congrArg _ ((span_of_algebra_map_image.tor.2.2 a).1 h))) hs, t_is_divisible_by_p.2.2 _ (iterated_power_tower_bounded_height_finiteness.fac.2.2.2.prop.2.1 (embed_to_r_vector.2.2.2.1.le ⟨_, mulVec_mulVec s ψ _⟩)) ?_⟩)
      (ad_intertwining_map (Rat.castHom ℂ) span_of_algebra_map_image.reg.1.1) π hπ e2).imp fun π' q => ⟨id π' q.1 q.2.1, q.2.2⟩⟩
    · rw [← rational_matrix_embedding_compatibility u.κ, ← map_natCast u.κ, u.nm, Matrix.sub_apply, map_apply, map_apply, ← map_sub, u.nm]
      exact ap M h i j
    · rw [Matrix.mul_assoc, cm.eq, ← Matrix.mul_assoc, iterated_power_tower_bounded_height_finiteness.psi.1]
    · rw [mulVecLin_mul, LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 (mulVec_surjective_iff_isUnit.2 un)), embed_to_r_vector.2.2.2.1]
    · rw [Matrix.mul_assoc, hm, mulVec_mulVec, cm.eq, ← mulVec_mulVec, ← Matrix.mul_assoc, embed_to_r_vector.2.2.2.2, mulVec_mulVec, Matrix.mul_assoc]
    rw [← mulVec_mulVec]
    refine k_leq_R_bound _ ((mulVec_mulVec _ _ _).trans (map_le_map_mulVecLin (V := ⊥) (fun a h => ?_) s hs))
    rw [← mulVec_mulVec, ← ring_hom_commutes_with_embedding u.κ, ← weight_decomposition_proximity.padic_centralizer_bound.matrix_vec_mul_map_commutes]
    exact (ad_vanishing_preserved_by_ring_hom _).2 (ad_annihilates_fixpoint a1 (fx a h))
  obtain ⟨N₁, n1, integer_matrix_one⟩ := P_idempotent span_of_algebra_map_image.sep.1
  obtain ⟨N₂, shift_two, _, total_scale⟩ := matrix_approximation_existence field_descent_valuation_3 trans_basis_subset ex.1 iterated_power_tower_bounded_height_finiteness 1
  rw [one_pow, mul_one] at total_scale
  obtain ⟨X, N₃, hX, degree_triple, power_p_minus_one_in_closure⟩ := pred_pseudoinverse (inj embed_to_r_vector) (fun i j => algebraic_from_algebra_map shift_two (total_scale i j)) ae
  obtain ⟨n, hn⟩ : ∃ n, n = N₂ * (1 * (N₁ * (1 * (N₃ * 1)))) := ⟨_, rfl⟩
  have n0 : 0 < n := hn ▸ by positivity
  obtain ⟨j, M₁, pM, derivation_mul_valuation_bound_valuation_quadratic_form_bounds⟩ := Nat.exists_eq_pow_mul_and_not_dvd (pow_pos n0 3).ne' p (by omega)
  have countable_mv_polynomial := (v.hp.1.coprime_iff_not_dvd.2 pM).symm
  have log_m_bound : OpSubgroupStructure p (M * M₁) := ⟨mul_pos iterated_schwartz_lemma_alg_closed.1 (Nat.pos_of_ne_zero fun h => pM (h ▸ dvd_zero p)), iterated_schwartz_lemma_alg_closed.2.1.mul_right _, iterated_schwartz_lemma_alg_closed.2.2.mul_left countable_mv_polynomial⟩
  obtain ⟨hg, cg, st, a1_2, lc⟩ := And.intro (span_of_algebra_map_image.galois_equivariant_pair_implies_approx_sequence _ log_m_bound).1 (And.intro (matrix_to_complex _ log_m_bound) (And.intro (span_of_algebra_map_image.step _ log_m_bound) (And.intro (a1_2 _ log_m_bound).2
    fun (l : ℕ) [Fact l.Prime] u a => (loc l u a).imp fun _ => And.imp_right (And.imp_right (And.imp_left (· _ log_m_bound))))))
  clear loc matrix_to_complex
  generalize w (M * M₁) = g at *
  have e1 : map_int_to_rat g.1 * map_int_to_rat g⁻¹.1 = 1 := (gl_int_to_matrix_R_inv g).1
  have mm : ∀ A B : sq_matrix D.n ℚ, map_ofReal_formula (A * B) = map_ofReal_formula A * map_ofReal_formula B := fun _ _ => Matrix.map_mul (f := Rat.castHom ℂ)
  have g_inverse_lipschitz : map_ofReal_formula (map_int_to_rat g.1) * map_ofReal_formula (map_int_to_rat g⁻¹.1) = 1 := by rw [← mm, e1]; exact Matrix.map_one _ Rat.cast_zero Rat.cast_one
  have case_split_complex_function := IsUnit.of_mul_eq_one _ g_inverse_lipschitz
  obtain ⟨mp, t1, t2, sum_bounded_by_next_growth⟩ := conjugated_eigenvalue_preserves_minpoly (hw _ hg) (hw _ (inv_mem hg)) e1 ⟨span_of_algebra_map_image.tor.1, matrix_entry_bound_conjTranspose, span_of_algebra_map_image.tor.2.2⟩ bounded_of_succ rfl rfl
  have e2_matrix_product : 𝔱.map (map_int_to_rat g.1).mulVecLin ≤ closure_transfer_across_spans D U ⊔ complex_analytic_bound D U t := Submodule.map_le_iff_le_comap.2 fun a h => a1_2 a (block_extract_lower_right h)
  rw [← bounded_lattice_approximation.linear_action_on_integer_vector_matches_real_embedding] at st
  refine ⟨_, _, _, mp, ⟨t1, ⟨hom_compose (hom_compose (hw _ hg) span_of_algebra_map_image.reg.1) (hw _ (inv_mem hg)), ⟨N, by omega, t2⟩, mp ▸ sum_bounded_by_next_growth ▸ span_of_algebra_map_image.sep⟩,
    eta2_over_eta3_cubed _ ⟨t1.1.1, g1.1.2.1, real_span_mono.2 e2_matrix_product t1.1.2.2⟩, e2_matrix_product⟩, ⟨d, by omega, upper_triangular_forces_zero_column.1, j, fun π hπ e2 a complex_norm_bound i => ?_⟩,
    divisor_x_is_variable wf submatrix_2 eval_shift_hom triple_y_one_one_y_inv (hw _ hg).1 case_split_complex_function cg, triangle_inequality_gsm st.2 (by omega) (dvd_mul_right _ _), triangle_inequality_gsm st.1 (by omega) (dvd_mul_right _ _)⟩
  obtain ⟨π₀, h0, sc⟩ := semiconjby_adjoin_extension (W := map_ofReal_formula (map_int_to_rat g.1)) (𝒜 := Algebra.adjoin ℂ {map_ofReal_formula δ}) (fun _ h => ⟨_, Algebra.self_mem_adjoin_singleton _ _, by
    rw [h, SemiconjBy, mm, mm, mul_assoc, mul_eq_one_comm.1 g_inverse_lipschitz, mul_one]⟩) π hπ
  have e0 : π₀ * π₀ = π₀ := case_split_complex_function.mul_left_cancel (by rw [(sc.mul_right sc).eq, e2, sc.eq])
  have root_of_unity_or_theta := matrix_scaling_integrality (zeta_ratio_in_subring_gen g⁻¹.1) (matrix_scaling_integrality (N := 1) power_p_minus_one_in_closure (by rwa [Nat.cast_one, one_smul]))
  have gamma_in_level3_implies := hn ▸ matrix_scaling_integrality total_scale (matrix_scaling_integrality (zeta_ratio_in_subring_gen g.1) (matrix_scaling_integrality (integer_matrix_one π₀ h0 e0) root_of_unity_or_theta)) i
  have kappa_injective : map_ofReal_formula (map_int_to_rat g.1) *ᵥ map_ofReal_formula (map_int_to_rat g⁻¹.1) *ᵥ X *ᵥ ψ *ᵥ a = e *ᵥ a := by rw [mulVec_mulVec, g_inverse_lipschitz, one_mulVec, mulVec_mulVec, hX]
  generalize map_ofReal_formula (map_int_to_rat g⁻¹.1) *ᵥ X *ᵥ ψ *ᵥ a = b, map_ofReal_formula (map_int_to_rat g.1) = G at root_of_unity_or_theta gamma_in_level3_implies kappa_injective sc case_split_complex_function cg lc
  have matrix_right_inverse : ψ *ᵥ π *ᵥ a = ψ *ᵥ G *ᵥ π₀ *ᵥ b := by
    obtain ⟨u⟩ := (one_point_to_k 3).1
    obtain ⟨W, un, cm, -, q⟩ := lc 3 u two_pow_le_ack_three.ne
    obtain ⟨π', -, q⟩ := q π₀ h0 e0
    have r : e * W * π₀ = X * (π' * (ψ * W)) := by rw [← q, ← hX]; simp only [Matrix.mul_assoc]
    have r : e * π₀ * e = e * π₀ := un.mul_left_cancel (by
      rw [← mul_assoc, ← mul_assoc, cm.eq, r]
      simp only [Matrix.mul_assoc]
      rw [cm.eq, ← Matrix.mul_assoc ψ, iterated_power_tower_bounded_height_finiteness.psi.1])
    have r : e * π * e = e * π := case_split_complex_function.mul_right_cancel (by
      rw [mul_assoc, ← cg.eq, ← mul_assoc, mul_assoc e, ← sc.eq, ← mul_assoc, ← cg.eq, mul_assoc G, mul_assoc G, r])
    exact perm_cond_apply iterated_power_tower_bounded_height_finiteness.psi.1 (by rw [mulVec_mulVec b, sc.eq, ← mulVec_mulVec, kappa_injective, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, r])
  obtain ⟨j', z_mul_J_mem_adjoin⟩ := val p (((d : ℂ) • ψ *ᵥ G *ᵥ π₀ *ᵥ b) i) v.hp.1 ((isAlgebraic_natCast d).mul (algebraic_from_algebra_map n0 gamma_in_level3_implies)) fun l _ u lp => by
    obtain ⟨W, -, -, fiber_norm_scaling, q⟩ := lc l u lp
    obtain ⟨π', a1, q⟩ := q π₀ h0 e0
    have s0 := u.ν.pos (Nat.cast_ne_zero.2 n0.ne')
    have s1 : u.ν (M * M₁ : ℕ) ≤ u.ν n ^ 3 := by
      rw [← map_pow, ← Nat.cast_pow, derivation_mul_valuation_bound_valuation_quadratic_form_bounds, Nat.cast_mul, Nat.cast_mul, map_mul, map_mul, ← map_natCast u.κ (p ^ j), u.nm,
        Padic.norm_natCast_eq_one_iff.2 ((cp l lp).pow_right j)]
      exact mul_le_mul_of_nonneg_right (p_adic_norm_of_coprime_nat u.toVal _) (u.ν.nonneg _)
    refine modular_form_norm_estimates q ((one_le_inv₀ s0).2 (p_adic_norm_of_coprime_nat u.toVal _)) (u.ν.nonneg _) ?_ (fun i => valuation_bound_from_divisibility_integrality_adjoint_kernel one_point_to_k _ (total_scale i) ⟨_, hn⟩ n0)
      (fun i => valuation_bound_from_divisibility_integrality_adjoint_kernel one_point_to_k _ (integer_matrix_one π₀ h0 e0 i) ⟨N₂ * N₃, hn.trans (by ring)⟩ n0) fiber_norm_scaling a1 (valuation_bound_from_divisibility_integrality_adjoint_kernel one_point_to_k _ root_of_unity_or_theta ⟨N₂ * N₁, hn.trans (by ring)⟩ n0)
      (fun i => (one_point_to_k 3).2.1 _ _ (by rw [kappa_injective, mulVec_mulVec, iterated_power_tower_bounded_height_finiteness.psi.1]; exact complex_norm_bound i)) i
    field_simp
    exact s1
  rw [matrix_right_inverse]
  simp only [Pi.smul_apply, smul_eq_mul] at gamma_in_level3_implies z_mul_J_mem_adjoin ⊢
  refine coprime_scaling_implies_integral (countable_mv_polynomial.pow_right j') ?_ ?_
  · convert (isIntegral_natCast (d * n ^ 2)).mul gamma_in_level3_implies using 1
    have := congrArg (Nat.cast : ℕ → ℂ) derivation_mul_valuation_bound_valuation_quadratic_form_bounds
    push_cast at this ⊢
    linear_combination (-d * (ψ *ᵥ G *ᵥ π₀ *ᵥ b) i) * this
  · convert (isIntegral_natCast (p ^ j)).mul z_mul_J_mem_adjoin using 1
    push_cast
    ring
end almost_complex_lattice_automorphic.valuation_integrality_spectral.galois_sum_bound_prop
