import Proofs.existence_bound_properties
import Proofs.cyclotomic_approximation_bounds

set_option autoImplicit false
set_option linter.all false
noncomputable section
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
theorem opaque_generator_existence {normalized_valuation_ratio_diophantine_approximation_and_valuation : ℕ} (f_preserves_bound : fast_growing_bounds_algebraic.growth_param_conditions normalized_valuation_ratio_diophantine_approximation_and_valuation) (z_in_valuation_subring : kernel_decomposition_property) (t_is_divisible_by_p : adic_convergence_implies_property) (log : p_adic_log_spectrum_bound) (galois_discriminant_cond : galois_discriminant_condition) (bounded_search_existence : refinement_existence) (one_point_to_k : weight_decomposition_proximity.uniform_bounded_prime_existence) (ty : eigenspace_decomposition_condition) {D U₀}
    (gen : ∃ c ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation, fast_growing_bounds_algebraic.gl_scaling_invariance.algebraically_closed_subvariety_witness D c) {r₀ : ℕ} [Fact r₀.Prime] (_ : r₀ ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation) (r2 : 2 < r₀) (tower_one_lower_bound : ∀ y ∈ D.X, y ∈ real_span_lie U₀ → uniform_diophantine_structural_data.theta_function_properties_trace_identities_and_valuation_bounds D r₀ y)
    (span_of_algebra_map_image : ∃ c, ∃ c' ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation, fast_growing_bounds_algebraic.gl_scaling_invariance.extract_S_D_r0_with_Lie_conditions S D r₀ c c') : ∃ c ≤ fast_growing_bounds_algebraic.A 9 normalized_valuation_ratio_diophantine_approximation_and_valuation, fast_growing_bounds_algebraic.gl_scaling_invariance.complex_norm_upper_half_plane_from_triple S D U₀ c r₀ := by
  obtain ⟨c, c', _, -, span_of_algebra_map_image⟩ := span_of_algebra_map_image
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
theorem opaque_logarithmic_bound {normalized_valuation_ratio_diophantine_approximation_and_valuation : ℕ} (f_preserves_bound : fast_growing_bounds_algebraic.growth_param_conditions normalized_valuation_ratio_diophantine_approximation_and_valuation) {S : zeta_measure_structure} (galois_discriminant_cond : galois_discriminant_condition) {D : data_bundle_almost_complex_lattice_automorphic} (auxiliary_complex_matrix_G_result : ∃ c ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation, fast_growing_bounds_algebraic.gl_scaling_invariance.discriminant_log_bound_witness_extraction S D c) {ζ : ℂ} (az : fast_growing_bounds_algebraic.vanishing_ideal_cone_geometry normalized_valuation_ratio_diophantine_approximation_and_valuation ζ) : ∃ c ≤ fast_growing_bounds_algebraic.A 9 normalized_valuation_ratio_diophantine_approximation_and_valuation, ∀ {y k η}, (S.C D).monotone_predicate_le k y → (S.C D).bounded_growth_embeddings k y η →
    ∃ (k₀ : vector_field_and_frame_conditions) (r : ℕ), k₀ ≤ k ⊔ ℚ⟮ζ⟯ ∧ ζ ∈ k₀ ∧ (S.C D).monotone_predicate_le k₀ y ∧ (S.C D).bounded_growth_embeddings k₀ y (finrank ℚ k * η) ∧ 0 < r ∧ ramification_controlled_set r (bounded_chart_structure k₀) ∧
      Real.log r ≤ (finrank ℚ k + η + 2) ^ c := by
  obtain ⟨c, _, h⟩ := auxiliary_complex_matrix_G_result
  obtain ⟨a, -, r, height_zero_real, u, left_right_mul⟩ := fast_growing_bounds_algebraic.gl_scaling_invariance.algebraic_element_properties az galois_discriminant_cond
  have : normalized_valuation_ratio_diophantine_approximation_and_valuation ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation := le_rfl
  have := IntermediateField.adjoin.finiteDimensional a.isIntegral
  refine ⟨c + 2 * (normalized_valuation_ratio_diophantine_approximation_and_valuation * (normalized_valuation_ratio_diophantine_approximation_and_valuation * (normalized_valuation_ratio_diophantine_approximation_and_valuation * (normalized_valuation_ratio_diophantine_approximation_and_valuation + 1)) + normalized_valuation_ratio_diophantine_approximation_and_valuation)) + 1, by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound, fun {y k η} i o => ?_⟩
  obtain ⟨k₀, _, l, i', o', b⟩ := h y k η i o
  have d0 := Int.natAbs_pos.2 (discr_ne_zero k₀)
  exact ⟨k₀ ⊔ ℚ⟮ζ⟯, _, sup_le_sup_right l _, le_sup_right (a := k₀) (IntermediateField.mem_adjoin_simple_self ℚ ζ),
    condition_k_monotone_in_k i' le_sup_left inferInstance, abs_le_mul_height_one o' le_sup_left le_rfl, mul_pos d0 height_zero_real, divisibility_mul_sup (galois_discriminant_cond k₀).2 u,
    limit_commutator_implies_centralization (c0_prime_bound k o.1) d0 height_zero_real (by rwa [Nat.cast_natAbs, Int.cast_abs]) (left_right_mul.trans (nat_cast_le_X_pow (c0_prime_bound k o.1) _))⟩
theorem opaque_simultaneous_approximation {normalized_valuation_ratio_diophantine_approximation_and_valuation : ℕ} (f_preserves_bound : fast_growing_bounds_algebraic.growth_param_conditions normalized_valuation_ratio_diophantine_approximation_and_valuation) {S : zeta_measure_structure} (galois_discriminant_cond : galois_discriminant_condition) (mk : galois_representation_existence) (one_point_to_k : weight_decomposition_proximity.uniform_bounded_prime_existence) {D U₀ D' h_u0_property} (auxiliary_complex_matrix_G_result : ∃ c ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation, fast_growing_bounds_algebraic.gl_scaling_invariance.discriminant_log_bound_witness_extraction S D c)
    (mf' : ∃ c ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation, fast_growing_bounds_algebraic.gl_scaling_invariance.discriminant_log_bound_witness_extraction S D' c) (auxiliary_result_B : ∃ c ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation, fast_growing_bounds_algebraic.gl_scaling_invariance.uniform_bounded_prime_from_conjunction S D D' c) (hypothesis_extension_implies_conclusion : ∃ N ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation, ∃ ζ, fast_growing_bounds_algebraic.vanishing_ideal_cone_geometry normalized_valuation_ratio_diophantine_approximation_and_valuation ζ ∧ ∃ c ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation, fast_growing_bounds_algebraic.gl_scaling_invariance.good_subspace_norm_power_decay S D U₀ c N ζ)
    (vanishing_ideal_bound : ∃ N ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation, ∃ ζ, fast_growing_bounds_algebraic.vanishing_ideal_cone_geometry normalized_valuation_ratio_diophantine_approximation_and_valuation ζ ∧ ∃ c ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation, fast_growing_bounds_algebraic.gl_scaling_invariance.good_subspace_norm_power_decay S D' h_u0_property c N ζ) {a : ℕ} (_ : a ≤ fast_growing_bounds_algebraic.A 3 normalized_valuation_ratio_diophantine_approximation_and_valuation) {n₀ : ℕ} (_ : n₀ ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation) (n0 : 0 < n₀) :
    ∃ N₀ : ℕ, 0 < N₀ ∧ n₀ ∣ N₀ ∧ ∃ c ≤ fast_growing_bounds_algebraic.A 40 normalized_valuation_ratio_diophantine_approximation_and_valuation, ∀ y ∈ real_span_lie U₀, ∀ y' ∈ real_span_lie h_u0_property, ∀ k η (k₁ : vector_field_and_frame_conditions) (r₁ : ℕ), (S.C D).monotone_predicate_le k y → (S.C D).bounded_growth_embeddings k y η →
    (S.C D').monotone_predicate_le k y' → (S.C D').bounded_growth_embeddings k y' η → FiniteDimensional ℚ k₁ → ramification_controlled_set r₁ (bounded_chart_structure k₁) →
    ∃ (k' : vector_field_and_frame_conditions) (R : galois_representation_structure_valuation_integrality_spectral (S.C D) k' y) (R' : galois_representation_structure_valuation_integrality_spectral (S.C D') k' y'), k₁ ≤ k' ∧ (S.C D).monotone_predicate_le k' y ∧ ∀ (N r : ℕ) (Y : ℝ),
      ∀ τ ∈ K R N₀ ⊓ K R' N₀, 0 < N → 0 < r → r₁ ∣ r → finrank ℚ k + η + 2 ≤ Y → finrank ℚ ↥(k ⊔ k₁) ≤ Y ^ a → N ≤ Y →
      Real.log r ≤ Y ^ a → ∃ (p : ℕ) (v : rule_entry p) (d d' : ℕ), ∃ σ ∈ K R N₀ ⊓ K R' N₀, diophantine_valuation_approximation.has_relatively_compact_range v ∧ v.σ = σ ∧ ¬ p ∣ r ∧ R.differential_matrix_data N σ τ ∧
        R.equidistribution_structure σ p d ∧ R'.equidistribution_structure σ p d' ∧ (p + (d + d') : ℝ) ≤ Y ^ c := by
  obtain ⟨N₁, _, ζ, z₁, c₁, _, n1, az, h₁⟩ := hypothesis_extension_implies_conclusion
  obtain ⟨N₂, _, ζ', z₂, c₂, _, shift_two, h_az_mem_union, h₂⟩ := vanishing_ideal_bound
  obtain ⟨b₁, _, g₁⟩ := opaque_logarithmic_bound f_preserves_bound galois_discriminant_cond auxiliary_complex_matrix_G_result z₁
  obtain ⟨b₂, _, g₂⟩ := opaque_logarithmic_bound f_preserves_bound galois_discriminant_cond mf' z₂
  obtain ⟨c, _, h⟩ := auxiliary_result_B
  obtain ⟨w⟩ := (one_point_to_k 3).1
  have := IntermediateField.adjoin.finiteDimensional az.isIntegral
  have := IntermediateField.adjoin.finiteDimensional h_az_mem_union.isIntegral
  refine ⟨9 * n₀ * (N₁ * N₂), by positivity, (dvd_mul_left _ _).mul_right _, ?_⟩
  have := (IntermediateField.finrank_sup_le _ _).trans (fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step (j := 0) f_preserves_bound (fast_growing_bounds_algebraic.gl_scaling_invariance.algebraic_element_properties z₁ galois_discriminant_cond).2.1 (fast_growing_bounds_algebraic.gl_scaling_invariance.algebraic_element_properties z₂ galois_discriminant_cond).2.1)
  constructor
  constructor
  swap
  intro y hy y' hy' k η k₁ r₁ i o i' o' f u
  obtain ⟨k₀, t, l, z, j, q, t0, tau_scales_unit_v, monomial_eval_polynomial_representation_degree⟩ := g₁ i o
  obtain ⟨k₀', t', l', z', j', q', h_t_nonneg, h_eqn, bt'⟩ := g₂ i' o'
  obtain ⟨_, _, _⟩ := And.intro i.2.1 (And.intro j.2.1 j'.2.1)
  have m : k₀ ≤ k₀ ⊔ k₀' ⊔ k₁ := le_sup_left.trans le_sup_left
  have m' : k₀' ≤ k₀ ⊔ k₀' ⊔ k₁ := le_sup_right.trans le_sup_left
  replace j := condition_k_monotone_in_k j m inferInstance
  replace j' := condition_k_monotone_in_k j' m' inferInstance
  replace q := abs_le_mul_height_one q m le_rfl
  replace q' := abs_le_mul_height_one q' m' le_rfl
  obtain ⟨R⟩ := mk _ _ _ _ j
  obtain ⟨R'⟩ := mk _ _ _ _ j'
  obtain ⟨r₂, height_zero_real, commutator_x, n⟩ := h₁ y hy _ _ R j q (m z)
  obtain ⟨r₂', rho_preserves_integral_subring, br', n'⟩ := h₂ y' hy' _ _ R' j' q' (m' z')
  refine ⟨_, R, R', le_sup_right, j, fun N r Y τ g triangular_action_conditions r1 dvd_map x derive_transcendence_axioms_from_chain bN left_right_mul => ?_⟩
  obtain ⟨p, v, σ, cp, e, p_is_nonunit, top_level_sigma_equals_base, tp', cn, h_char_coeff, bp⟩ := h y y' _ _ R R' w.κ (N * (9 * n₀ * (N₁ * N₂))) (t * t' * r * (r₂ * r₂')) τ j q j' q'
    (by positivity) (by positivity) (congruence_subgroup_div_mono (divisibility_mul_sup (divisibility_mul_sup tau_scales_unit_v h_eqn) u) ((mul_dvd_mul_left _ dvd_map).mul_right _))
    (lower_monotone_in_level ((dvd_mul_right _ _).mul_right _) g.1) (lower_monotone_in_level ((dvd_mul_right _ _).mul_right _) g.2)
  have G := congruence_trans (count_ones_le_card cn (dvd_mul_left _ _)) g.1
  have G' := congruence_trans (count_ones_le_card h_char_coeff (dvd_mul_left _ _)) g.2
  obtain ⟨d, extract_witness_from_existential_bounded_field_degree_framework, upper_triangular_forces_zero_column⟩ := n p v σ _ cp e (fun a => p_is_nonunit ((a.mul_right _).mul_left _)) (count_ones_le_card G ((dvd_mul_right _ _).mul_left _)) top_level_sigma_equals_base
  obtain ⟨d', compact_uniform_bound_adjoint_nilpotent_bilinear, h_nilpotent_bound⟩ := n' p v σ _ cp e (fun a => p_is_nonunit ((a.mul_left _).mul_left _)) (count_ones_le_card G' ((dvd_mul_left _ _).mul_left _)) tp'
  refine ⟨p, v, d, d', σ, ⟨G, G'⟩, cp, e, fun a => p_is_nonunit ((a.mul_left _).mul_right _), count_ones_le_card cn (dvd_mul_right _ _), upper_triangular_forces_zero_column, h_nilpotent_bound, ?_⟩
  have eta_pos := o.1
  have d0 : (0 : ℝ) ≤ finrank ℚ k := Nat.cast_nonneg _
  have homogeneous_valuation_norm_bounds := (c0_prime_bound k eta_pos).trans x
  have e1 := big_O_add homogeneous_valuation_norm_bounds (le_trans (a := (finrank ℚ ↥(k₀ ⊔ k₀' ⊔ k₁) : ℝ)) (by
    exact_mod_cast (IntermediateField.finrank_le_of_le_right (sup_le (sup_le (l.trans (sup_le_sup le_sup_left le_sup_left))
      (l'.trans (sup_le_sup le_sup_left le_sup_right))) (le_sup_right.trans le_sup_left))).trans (IntermediateField.finrank_sup_le _ _))
    (big_O_mul homogeneous_valuation_norm_bounds derive_transcendence_axioms_from_chain (nat_cast_le_X_pow homogeneous_valuation_norm_bounds (finrank ℚ ↥(ℚ⟮ζ⟯ ⊔ ℚ⟮ζ'⟯))))) (big_O_mul homogeneous_valuation_norm_bounds (poly_q_is (a := finrank ℚ k) (by linarith)) (poly_q_is (a := η) (by linarith)))
  have e2 := big_O_add homogeneous_valuation_norm_bounds e1 (poly_q_is homogeneous_valuation_norm_bounds)
  have g_inverse_lipschitz := bp.trans (big_O_pow (big_O_add homogeneous_valuation_norm_bounds (big_O_add homogeneous_valuation_norm_bounds (big_O_add homogeneous_valuation_norm_bounds e1 ((Nat.cast_mul _ _).trans_le (big_O_mul homogeneous_valuation_norm_bounds (poly_q_is bN) (nat_cast_le_X_pow homogeneous_valuation_norm_bounds _)))) (limit_commutator_implies_centralization homogeneous_valuation_norm_bounds (by positivity)
    (by positivity) (limit_commutator_implies_centralization homogeneous_valuation_norm_bounds (by positivity) r1 (limit_commutator_implies_centralization homogeneous_valuation_norm_bounds t0 h_t_nonneg (monomial_eval_polynomial_representation_degree.trans (big_O_pow (poly_q_is x) _)) (bt'.trans (big_O_pow (poly_q_is x) _))) left_right_mul)
      (limit_commutator_implies_centralization homogeneous_valuation_norm_bounds height_zero_real rho_preserves_integral_subring (commutator_x.trans (big_O_pow e2 _)) (br'.trans (big_O_pow e2 _))))) (poly_q_is homogeneous_valuation_norm_bounds)) c)
  exact big_O_add homogeneous_valuation_norm_bounds g_inverse_lipschitz (big_O_add homogeneous_valuation_norm_bounds (le_trans (by exact_mod_cast extract_witness_from_existential_bounded_field_degree_framework) (big_O_pow g_inverse_lipschitz c₁)) (le_trans (by exact_mod_cast compact_uniform_bound_adjoint_nilpotent_bilinear) (big_O_pow g_inverse_lipschitz c₂)))
  exact by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound
theorem opaque_final_bound {normalized_valuation_ratio_diophantine_approximation_and_valuation : ℕ} (f_preserves_bound : fast_growing_bounds_algebraic.growth_param_conditions normalized_valuation_ratio_diophantine_approximation_and_valuation) {S : zeta_measure_structure} (galois_discriminant_cond : galois_discriminant_condition) (mk : galois_representation_existence) (one_point_to_k : weight_decomposition_proximity.uniform_bounded_prime_existence) (bounded_search_existence : refinement_existence) (log : p_adic_log_spectrum_bound) (le_H_plus_one_times_pi : F.gram_matrix_determinant) (ty : eigenspace_decomposition_condition) {D U₀}
    (auxiliary_complex_matrix_G_result : ∃ c ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation, fast_growing_bounds_algebraic.gl_scaling_invariance.discriminant_log_bound_witness_extraction S D c) (auxiliary_result_B : ∃ c ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation, fast_growing_bounds_algebraic.gl_scaling_invariance.uniform_bounded_prime_from_conjunction S D D c) (hypothesis_extension_implies_conclusion : ∃ N ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation, ∃ ζ, fast_growing_bounds_algebraic.vanishing_ideal_cone_geometry normalized_valuation_ratio_diophantine_approximation_and_valuation ζ ∧ ∃ c ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation, fast_growing_bounds_algebraic.gl_scaling_invariance.good_subspace_norm_power_decay S D U₀ c N ζ)
    (existence_of_commuting_projection : ∃ c ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation, fast_growing_bounds_algebraic.gl_scaling_invariance.valuation_bound_from_resultant_hom D c) : ∃ c ≤ fast_growing_bounds_algebraic.A 60 normalized_valuation_ratio_diophantine_approximation_and_valuation, fast_growing_bounds_algebraic.gl_scaling_invariance.two_pair_approximation S D U₀ c := by
  obtain ⟨N₀, -, -, c, _, h⟩ := opaque_simultaneous_approximation f_preserves_bound galois_discriminant_cond mk one_point_to_k auxiliary_complex_matrix_G_result auxiliary_complex_matrix_G_result auxiliary_result_B hypothesis_extension_implies_conclusion hypothesis_extension_implies_conclusion (a := 1) (by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound) (le_trans (by decide) f_preserves_bound) one_pos
  obtain ⟨b, _, index_three, pj⟩ := existence_of_commuting_projection
  constructor
  constructor
  swap
  intro y hy k η U i o e
  obtain ⟨k', R, R', -, -, f⟩ := h y hy y hy k η ⊥ 1 i o i o inferInstance fun q O σ _ _ _ _ => fixing_subgroup_membership.2 fun a u => by
    obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 u
    exact map_ratCast σ q
  have eta_pos := o.1
  have x := c0_prime_bound k eta_pos
  rw [sup_bot_eq] at f
  obtain ⟨p, v, d, d₁, σ, -, -, -, -, -, upper_triangular_forces_zero_column, -, bp⟩ := f 1 1 _ 1 (one_mem _) one_pos one_pos dvd_rfl le_rfl (poly_q_is (by linarith))
    (by push_cast; linarith) (log_le_power x 1)
  have p0 : (0 : ℝ) ≤ p := p.cast_nonneg
  obtain ⟨p', v', d', d₂, σ', -, -, -, p_is_nonunit, -, h_nilpotent_bound, -, bp'⟩ := f 1 p (finrank ℚ k + η + 2 + p) 1 (one_mem _) one_pos v.hp.1.pos (one_dvd _)
    (by linarith) (poly_q_is (by linarith)) (by push_cast; linarith) (poly_q_is ((Real.log_le_self p0).trans (by linarith)))
  have t := (bounded_search_existence D U y e.1).1
  obtain ⟨⟨N, bounded_of_succ⟩, dp, -⟩ := le_H_plus_one_times_pi D _ y t.1
  obtain ⟨P, hP⟩ := (dp N).1 bounded_of_succ
  have triangular_action_conditions : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 bounded_of_succ.1.ne'
  have key : ∀ {p d : ℕ} (d' : ℕ) {σ} (l : ℕ) [Fact l.Prime], R.equidistribution_structure σ p d → l ≠ p → lifting_condition_integrality_embedding_bounded (p_adic_val l) ‖((N : ℚ) : ℚ_[l])‖
      ((((b * d ^ 2 * d' ^ 2 : ℕ) : ℚ) • map_int_to_rat P).map (Rat.castHom _)) := fun {p d} d' σ l _ upper_triangular_forces_zero_column a i j => by
    obtain ⟨w⟩ := (one_point_to_k l).1
    obtain ⟨A, hA⟩ := (log _ _ l _ ⟨_, D.mem⟩ (preserves_mem R l σ)).1
    have := pj U y _ w.toVal d N P t (ty D U y e).1 ((upper_triangular_forces_zero_column.2 l w A a hA).2 U e) (upper_triangular_forces_zero_column.2 l w A a hA).1 hP i j
    rw [← map_natCast w.κ N, w.nm, Matrix.smul_apply, map_apply, ← map_natCast w.κ, ← map_intCast w.κ, smul_eq_mul, ← map_mul, w.nm] at this
    refine le_trans (le_of_eq ?_) ((mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one ℚ_[l] (d' ^ 2))).trans
      (this.trans_eq (by simp)))
    rw [← norm_mul]
    change ‖(((b * d ^ 2 * d' ^ 2 : ℕ) * (P i j : ℚ) : ℚ) : ℚ_[l])‖ = _
    congr 1; push_cast; ring
  obtain ⟨A, hA⟩ := (bilinear_intertwine_iff_adjoint (A := ((b * d ^ 2 * d' ^ 2 : ℕ) : ℚ) • map_int_to_rat P) N triangular_action_conditions fun _ => rfl).1 fun l => by
    by_cases a : l.1 = p
    · exact mul_right_comm b (d' ^ 2) _ ▸ key d l h_nilpotent_bound fun a' => p_is_nonunit (a' ▸ a ▸ dvd_rfl)
    · exact key d' l upper_triangular_forces_zero_column a
  have := upper_triangular_forces_zero_column.1
  have := h_nilpotent_bound.1
  refine ⟨b * d ^ 2 * d' ^ 2, bounded_integer_bound (by positivity) (_ / N) (div_mul_cancel₀ _ triangular_action_conditions) fun a => ⟨_, A *ᵥ a, ?_, hP.2 a⟩, ?_⟩
  · rw [div_eq_inv_mul, mul_smul, eq_inv_smul_iff₀ triangular_action_conditions, bounded_lattice_approximation.embedding_mul_vec, bounded_lattice_approximation.embedding_mul_vec, ← smul_mulVec, ← smul_mulVec, hA]; rfl
  have u : ∀ a b c : ℕ, (a : ℝ) ≤ a + (b + c) ∧ (b : ℝ) ≤ a + (b + c) := fun a b c => by
    exact_mod_cast (by omega : a ≤ a + (b + c) ∧ b ≤ a + (b + c))
  push_cast
  exact big_O_mul x (big_O_mul x (nat_cast_le_X_pow x b) (big_O_pow ((u ..).2.trans bp) 2)) (big_O_pow (((u ..).2.trans bp').trans (big_O_pow (big_O_add x (poly_q_is le_rfl) ((u ..).1.trans bp)) c)) 2)
  exact by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound
theorem main_convergence_result_integrality_adjoint_kernel {normalized_valuation_ratio_diophantine_approximation_and_valuation : ℕ} (f_preserves_bound : fast_growing_bounds_algebraic.growth_param_conditions normalized_valuation_ratio_diophantine_approximation_and_valuation) {S : zeta_measure_structure} (galois_discriminant_cond : galois_discriminant_condition) (mk : galois_representation_existence) (one_point_to_k : weight_decomposition_proximity.uniform_bounded_prime_existence) (diophantine_property_transfer : spectral_character_approximation S) {D U₀ D' h_u0_property} (auxiliary_complex_matrix_G_result : ∃ c ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation, fast_growing_bounds_algebraic.gl_scaling_invariance.discriminant_log_bound_witness_extraction S D c)
    (mf' : ∃ c ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation, fast_growing_bounds_algebraic.gl_scaling_invariance.discriminant_log_bound_witness_extraction S D' c) (auxiliary_result_B : ∃ c ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation, fast_growing_bounds_algebraic.gl_scaling_invariance.uniform_bounded_prime_from_conjunction S D D' c) (hypothesis_extension_implies_conclusion : ∃ N ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation, ∃ ζ, fast_growing_bounds_algebraic.vanishing_ideal_cone_geometry normalized_valuation_ratio_diophantine_approximation_and_valuation ζ ∧ ∃ c ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation, fast_growing_bounds_algebraic.gl_scaling_invariance.good_subspace_norm_power_decay S D U₀ c N ζ)
    (vanishing_ideal_bound : ∃ N ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation, ∃ ζ, fast_growing_bounds_algebraic.vanishing_ideal_cone_geometry normalized_valuation_ratio_diophantine_approximation_and_valuation ζ ∧ ∃ c ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation, fast_growing_bounds_algebraic.gl_scaling_invariance.good_subspace_norm_power_decay S D' h_u0_property c N ζ) {f n₀ : ℕ} (_ : n₀ ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation)
    (fixed_point_transfer : ∃ c ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation, fast_growing_bounds_algebraic.gl_scaling_invariance.complex_norm_upper_half_plane_from_triple S D U₀ c n₀) (gcd_in_span_bound : ∃ c ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation, fast_growing_bounds_algebraic.gl_scaling_invariance.implication_via_bounded_degree_hypothesis S D f c) (out : fast_growing_bounds_algebraic.gl_scaling_invariance.single_pair_approximation S D D' 1) : ∃ c ≤ fast_growing_bounds_algebraic.A 70 normalized_valuation_ratio_diophantine_approximation_and_valuation, fast_growing_bounds_algebraic.gl_scaling_invariance.four_tuple_approximation S D D' U₀ h_u0_property f c := by
  obtain ⟨a, _, n0, span_of_algebra_map_image⟩ := fixed_point_transfer
  obtain ⟨N₀, triangular_action_conditions, dvd_map, c, _, h⟩ := opaque_simultaneous_approximation f_preserves_bound galois_discriminant_cond mk one_point_to_k auxiliary_complex_matrix_G_result mf' auxiliary_result_B hypothesis_extension_implies_conclusion vanishing_ideal_bound (a := 1 * a + (1 + 1 + 1) + 1) (by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound) ‹_› n0
  obtain ⟨_, st⟩ := diophantine_property_transfer D
  obtain ⟨b, _, col_dot_symm⟩ := gcd_in_span_bound
  obtain ⟨o, _, main_composite_vanishing_transfer⟩ : ∃ o ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation, fast_growing_bounds_algebraic.gl_scaling_invariance.single_pair_approximation S D D' o := ⟨1, le_trans (by decide) f_preserves_bound, out⟩
  obtain ⟨g, hg⟩ : ∃ g, g = c + (1 + c + 1) * a + 1 := ⟨_, rfl⟩
  have : g ≤ fast_growing_bounds_algebraic.A 46 normalized_valuation_ratio_diophantine_approximation_and_valuation := hg.trans_le (by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound)
  obtain ⟨e₀, _, de⟩ := fast_growing_bounds_algebraic.gl_scaling_invariance.shifted_value (i := 60) (E.exists_bound_for_property_c (fast_growing_bounds_algebraic.gl_scaling_invariance.tower_one_lower_bound (j := 51) f_preserves_bound) (c := (1 + (g + 1) + 1) * b) (by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound))
  constructor
  constructor
  swap
  intro y hy y' hy' k η U U' t B β e e' ψ i q i' q' gp ex _ iterated_power_tower_bounded_height_finiteness lo F _ r main_upper_bound_expression height_zero_real
  obtain ⟨r₁, k₁, r1, commutator_x, f1, derive_transcendence_axioms_from_chain, u, pl⟩ := span_of_algebra_map_image y hy k η U t B i q gp
  obtain ⟨k', R, R', l, j, upper_triangular_forces_zero_column⟩ := h y hy y' hy' k η k₁ r₁ i q i' q' f1 u
  have eta_pos := q.1
  have d0 : (0 : ℝ) ≤ finrank ℚ k := Nat.cast_nonneg _
  have e_base_sequence : (0 : ℝ) ≤ B := B.cast_nonneg
  have l1 := Real.log_natCast_nonneg r
  have choice_q_H_pi_bound : 0 ≤ Real.log |(discr F : ℝ)| := (Real.log_intCast_nonneg _).trans_eq (Real.log_abs _).symm
  generalize hY : finrank ℚ k + η + B + 2 + Real.log |(discr F : ℝ)| + Real.log r = Y
  have homogeneous_valuation_norm_bounds : 2 ≤ Y := by linarith
  have construct_submodule_family : ∀ N, ∀ τ ∈ K R N₀ ⊓ K R' N₀, local_data_structure_local_embedding_approximation_2 R U t e F N τ → ∃ (p : ℕ) (v : rule_entry p) (d E : ℕ), ∃ σ ∈ K R N₀ ⊓ K R' N₀, ∃ x w 𝔱 δ₀,
      v.σ = σ ∧ ¬ p ∣ r ∧ good_data_existence (S.C D) y U t v E x w 𝔱 δ₀ ∧ good_eta_pair D.L e (etale_and_subring e 𝔱) F ∧ R'.equidistribution_structure σ p d ∧
        (p + (E + d) : ℝ) ≤ (Y + N) ^ g := fun N τ m cl => by
    have n : (0 : ℝ) ≤ N := N.cast_nonneg
    have Z : 2 ≤ Y + N := by linarith
    have X : finrank ℚ k + η + B + 2 ≤ (Y + N) ^ 1 := poly_q_is (by linarith)
    obtain ⟨p, v, d, d', σ, G, cp, e, p_is_nonunit, cn, n1, shift_two, bp⟩ := upper_triangular_forces_zero_column N (r₁ * (r * N)) (Y + N) τ m cl.1 (mul_pos r1 (mul_pos height_zero_real cl.1))
      (dvd_mul_right _ _) (by linarith) ((le_trans (by exact_mod_cast derive_transcendence_axioms_from_chain) (big_O_mul Z (nat_cast_le_X_pow Z a) (poly_q_is (a := finrank ℚ k) (by linarith)))).trans
        (pow_le_pow_right₀ (one_le_two.trans Z) (by omega))) (by linarith) (limit_commutator_implies_centralization Z r1 (mul_pos height_zero_real cl.1) (commutator_x.trans (big_O_pow X a))
          (limit_commutator_implies_centralization Z height_zero_real cl.1 (poly_q_is (by linarith)) (poly_q_is ((Real.log_le_self n).trans (by linarith)))))
    obtain ⟨E, x, w, 𝔱, δ₀, conditional_select, factorial_bound_le⟩ := pl k' R p v σ d l cp e (mt (·.mul_right _) p_is_nonunit) (lower_monotone_in_level dvd_map G.1) n1
    have : (0 : ℝ) ≤ d := d.cast_nonneg
    exact ⟨p, v, d', E, σ, G, x, w, 𝔱, δ₀, e, fun a => p_is_nonunit ((a.mul_right _).mul_left _), conditional_select,
      cl.2 p v σ E x w 𝔱 δ₀ e (fun a => p_is_nonunit ((a.mul_left _).mul_left _)) cn conditional_select, shift_two, le_trans (by linarith)
        (hg ▸ big_O_add Z bp (factorial_bound_le.trans (big_O_pow (big_O_add Z X ((le_add_of_nonneg_right (by positivity)).trans bp)) a)))⟩
  obtain ⟨N, ⟨τ, m, cl⟩, bN⟩ := de (fun N => ∃ τ ∈ K R N₀ ⊓ K R' N₀, local_data_structure_local_embedding_approximation_2 R U t e F N τ) Y homogeneous_valuation_norm_bounds (st k' y R U t B j gp e F _ iterated_power_tower_bounded_height_finiteness.fac.1
    inferInstance (Subgroup.index_inf_ne_zero (K_R_index_bound R triangular_action_conditions).1 (K_R_index_bound R' triangular_action_conditions).1)) fun N ⟨τ, m, cl⟩ => by
    obtain ⟨p, v, d, E, σ, G, x, w, 𝔱, δ₀, ev, -, conditional_select, triple_y_one_one_y_inv, -, bp⟩ := construct_submodule_family N τ m cl
    obtain ⟨N', h_in_closure_2, bN⟩ := col_dot_symm k' y R U t B j gp e F p v σ E x w 𝔱 δ₀ iterated_power_tower_bounded_height_finiteness.fac.1 main_upper_bound_expression ev conditional_select triple_y_one_one_y_inv
    have n : (1 : ℝ) ≤ N := by exact_mod_cast cl.1
    have m_divisible_by_three := Real.log_natCast_nonneg N
    have choice_cp_log_q_bound := Nat.cast_add (R := ℝ) p E ▸ Real.log_natCast_nonneg (p + E)
    have Z : 2 ≤ Y + Real.log N := by linarith
    have p0 := v.hp.1.pos
    have le_H_plus_one_times_pi : Real.log (Y + N) ≤ Y + Real.log N := (Real.log_le_log (by linarith) (by nlinarith : _ ≤ (Y + 1) * N)).trans (by
      rw [Real.log_mul (by linarith) (by linarith)]
      linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < Y + 1)])
    have choice_H_plus_one_le_2_b := (Real.log_le_log (by positivity) ((add_le_add_right (le_add_of_nonneg_right d.cast_nonneg) _).trans bp)).trans_eq (Real.log_pow _ _)
    exact ⟨N', ⟨σ, G, h_in_closure_2⟩, bN.trans (big_O_pow (le_trans (by linarith) (big_O_add Z (poly_q_is le_rfl)
      (choice_H_plus_one_le_2_b.trans (big_O_mul Z (nat_cast_le_X_pow Z g) (poly_q_is le_H_plus_one_times_pi) (Real.log_nonneg (by linarith)))))) b)⟩
  obtain ⟨p, v, d, E, σ, -, x, w, 𝔱, δ₀, ev, p_is_nonunit, conditional_select, triple_y_one_one_y_inv, shift_two, bp⟩ := construct_submodule_family N τ m cl
  have := i.2.1
  have := product_sum_eval k
  obtain ⟨m, m0, -, hm⟩ := Subgroup.exists_pow_mem_of_index_ne_zero ((galois_discriminant_cond k).1.trans_ne finrank_pos.ne') σ.1
  replace bp := bp.trans (big_O_pow (big_O_add homogeneous_valuation_norm_bounds (poly_q_is le_rfl) bN) g)
  refine ⟨p, v, (E + d) ^ o, minpoly ℚ δ₀, p_is_nonunit, ?_, main_composite_vanishing_transfer k' y R U t B j gp y' R' U' β e e' ψ F p v σ E d m x w 𝔱 δ₀ ex iterated_power_tower_bounded_height_finiteness ev conditional_select triple_y_one_one_y_inv shift_two m0
    fun l _ z => ?_⟩
  · push_cast
    exact big_O_add homogeneous_valuation_norm_bounds ((le_add_of_nonneg_right (by positivity)).trans bp) (big_O_pow ((le_add_of_nonneg_left p.cast_nonneg).trans bp) o)
  obtain ⟨⟨γ, a⟩, γ', a'⟩ := And.intro (R.ex (σ ^ (m * z))) (R'.ex (σ ^ (m * z)))
  rw [← map_pow, ← map_pow]
  exact p_module_equiv_scalar_compat (abs_bound R a) (abs_bound R' a') (lo _ γ γ' (fixing_subgroup_membership.1 (by rw [pow_mul]; exact pow_mem hm z)) a a')
  exact by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound
end almost_complex_lattice_automorphic.valuation_integrality_spectral.galois_sum_bound_prop
