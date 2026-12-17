import Proofs.galois_conjugate_embedding
import Proofs.bounded_field_degree_2
import Proofs.factorial_unit_property
import Proofs.p_adic_valuation_galois_chain
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [fast_growing_bounds_algebraic.bounded_field_degree_framework.sc_extended_class]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.algebraic_group_decomposition.special_vectors_and_weights
open Matrix almost_complex_lattice_automorphic.L differential_order IsLocalRing
open frobenius_lift_framework (graded_structure)
open filtration_structure_module_map_teichmuller_2 (bounded_degree_condition_witness_weighted_valuation)
variable {n l : ℕ} {H : graded_structure n l} {Λ : lie_algebra_basis_structure l} {p ε : ℕ} {K F : Type} [Field K] [Field F] {ϱ bound_3 t : sq_matrix n F}
variable (E : bounded_degree_condition_witness_weighted_valuation p ε K F)
theorem existence_of_bounded_lattice_element : filtration_structure_module_map_teichmuller_2.frobenius_conjugation_implication_chain := fun la ta n l H σ => by
  obtain ⟨c0, p0, h0⟩ := σ.factorial_unit_implies_H_properties
  obtain ⟨c1, -, h1⟩ := la n l H σ
  obtain ⟨c2, -, h2⟩ := ta n l H σ
  refine ⟨c0 + c1 + c2, by omega, fun Λ p ε K F _ _ E μ b ϱ hp c hb bs h d a => ?_⟩
  have pr := E.laurent_quotient_is_power_series.2.2.2.2.1
  have u : ∀ c < p, IsUnit (c.factorial : E.W.toSubring) := fun c f => distance_bound_for_approximants_probabilistic_independence_bounds E (pr.coprime_iff_not_dvd.2 fun z =>
    (pr.dvd_factorial.1 z).not_gt f).symm
  have γ : conjunction_prop_special_vectors_and_weights H E.W.toSubring := ⟨(h0 c0 le_rfl _ (u _ (by omega))).1, (h0 c0 le_rfl _ (u _ (by omega))).2⟩
  have gamma_inv_map := (unit_inverse_in_group E γ).d.tohypothesis_structure_nonzero_weights
  have set_matrix_gamma := (isomorphism_property_F E γ).d.tohypothesis_structure_nonzero_weights
  have iso_property := isomorphism_property_O E γ
  obtain ⟨r1, r2, minimum_exponential_sum_implies_zero_derivative⟩ := inverse_in_group_G set_matrix_gamma h
  obtain ⟨w, m, hw, m1, double_poly_map, ad_J_is_idempotent_cubed, ⟨s, s1, w', s2, cancellation_mod_three⟩, g, g_at_base, ν, hν, ⟨k, matrix_right_inverse, r⟩, y, one_le_y_x, y2, h_zero_set_cover⟩ := lifting_existence_in_W E γ
    (primitive_root_conjugacy E γ (u c2 (by omega)) (distance_bound_for_approximants_probabilistic_independence_bounds E (Nat.coprime_of_lt_prime E.laurent_quotient_is_power_series.2.2.2.2.2.ne' (by omega) pr).symm) h2)
    (conjugacy_existence_under_frobenius E γ (u c1 (by omega)) h1) (by omega) c hb bs h r2 d (a _ (.inl rfl)) (a _ (.inr rfl))
  obtain ⟨g1, g2, eta2_over_eta3_cubed⟩ := inverse_in_group_G gamma_inv_map g_at_base
  obtain ⟨matrix_left_inverse, unit_shift_lemma, pair_four_eq_neg_2⟩ := inverse_in_group_G set_matrix_gamma matrix_right_inverse
  have h_alg_indep_2 := product_of_inverses (mul_inverse_eq_one (H := H) ν E.v) unit_shift_lemma
  have r' : ϱ⁻¹ = k⁻¹ * H.nat_poly_bound_growth_bound_predicates (-ν) E.v * g⁻¹.map E.ι := inv_eq_right_inv (r ▸ product_of_inverses (map_one_eq_one_congruence_adic_lifting E.ι g2) h_alg_indep_2)
  obtain ⟨t, t1, t2, k₀, sum_bounded_by_next_growth, opaque_implication_3, z, integer_matrix_one, total_scale, power_p_minus_one_in_closure⟩ := count_in_set E h_alg_indep_2 (w := w) (by
    rwa [r', r, Matrix.map_mul, partition_data, mul_assoc, lift_factorization_existence (map_one_eq_one_congruence_adic_lifting E.ι eta2_over_eta3_cubed)] at hw) γ hν matrix_right_inverse rfl m1 double_poly_map ad_J_is_idempotent_cubed (fun i f => f.2) (by omega)
  replace sum_bounded_by_next_growth := G_monotone_in_Lambda inf_le_left sum_bounded_by_next_growth
  obtain ⟨q_bracket_bound, pm_identity, ev_negation_identity⟩ := inverse_in_group_G gamma_inv_map (mul_mem sum_bounded_by_next_growth s1)
  have sg : ∀ {M}, M ∈ G H Λ E.W.toSubring → M.map E.σ ∈ G H Λ E.W.toSubring := group_map_ring_hom_preserves_membership (E.σ : K →+* K) gamma_inv_map.two (sigma_mem_W_iff E)
  have pl : ∀ j ∈ G H Λ (⊤ : Subring K), transfer_structure_embedding_tower_proportionality E.O.toSubring E.v (ϱ⁻¹ * j.map E.ι * ϱ) 1 →
      (g * (k₀ * s))⁻¹ * j * (g * (k₀ * s)) ∈ G H Λ E.W.toSubring := fun j a b => by
    have := mul_mem (mul_mem q_bracket_bound (pair_compat E γ hν (mul_mem (mul_mem g1 a) g_at_base) (by
      have := b.matrix_conjugate (mem_G_implies_smem iso_property matrix_right_inverse) (mem_G_implies_smem iso_property matrix_left_inverse)
      rw [mul_one, unit_shift_lemma, r', r] at this
      simpa only [unfolding_x, Matrix.map_mul, mul_assoc, lift_factorization_existence unit_shift_lemma, unit_shift_lemma, mul_one] using this))) (mul_mem sum_bounded_by_next_growth s1)
    rw [Matrix.mul_inv_rev g]
    simpa only [mul_assoc] using this
  have h1 := mul_mem g_at_base (G_monotone_in_A le_top (mul_mem sum_bounded_by_next_growth s1))
  have f : b * g = y * g * t := map_injective E.ι.injective ((IsUnit.of_mul_eq_one _ minimum_exponential_sum_implies_zero_derivative).mul_left_cancel
    ((IsUnit.of_mul_eq_one _ h_alg_indep_2).mul_right_cancel (show ϱ⁻¹ * Matrix.map _ _ * _ = ϱ⁻¹ * Matrix.map _ _ * _ by
      rw [Matrix.map_mul, ← mul_assoc ϱ⁻¹, mul_assoc _ (g.map _), ← r, ← h_zero_set_cover, Matrix.map_mul, Matrix.map_mul, t2, mul_assoc ϱ⁻¹ _ (_ * k),
        mul_assoc _ _ (_ * k), mul_assoc _ _ (_ * k), mul_eq_one_comm.1 h_alg_indep_2, mul_one, ← mul_assoc (_ * g.map _), mul_assoc _ (g.map _), ← r]
      simp only [mul_assoc])))
  obtain ⟨existence_bound_nat_param, iterated_ack_right_bound, e6_weight_finset⟩ := inverse_in_group_G set_matrix_gamma (group_preservation_W_to_O E γ s1)
  have e7_weight_finset : spanning_communicator_condition H w' (s.map E.ι) := fun i j f => (congrArg E.ι (s2 i j f)).trans E.ι.map_zero
  refine ⟨_, h1, ⟨_, mul_mem (mul_mem q_bracket_bound one_le_y_x) (sg (mul_mem (G_monotone_in_Lambda inf_le_left opaque_implication_3) s1)), ?_⟩, mem_matrix_iff_entrywise (A := E.O.toSubring)
    (M := (p : F) • _).1 ?_, fun j a b => pl j a (iff_congruent_mod_v.1 b), galois_conjugate_in_w E γ h h1 (a _ (.inl rfl)) bs ?_ y2 h_zero_set_cover pl rfl, s.map E.ι,
    ⟨G_monotone_in_A le_top (group_preservation_W_to_O E γ s1), fun j f => (e7_weight_finset.ex set_matrix_gamma (group_preservation_W_to_O E γ s1) j).imp fun i e => e7_weight_finset.vec_single_of_vanishing f e.1⟩, _,
    mul_mem (mul_mem (group_preservation_W_to_O E γ q_bracket_bound) (G_monotone_in_Lambda inf_le_left integer_matrix_one)) (group_preservation_W_to_O E γ s1), iff_congruent_mod_v.2 ?_, ?_⟩
  · rw [← ideal_fixed_by_sigma E μ, Matrix.mul_inv_rev g, ← bs]
    simp only [mul_assoc, ← Matrix.map_mul, s2.nat_poly_bound_growth_bound_predicates cancellation_mod_three, lift_factorization_existence (H_inv_mul_self _ _)]
    rw [← mul_assoc b, f, mul_assoc, mul_assoc]
  · rw [r', Matrix.map_mul, mul_assoc, lift_factorization_existence (map_one_eq_one_congruence_adic_lifting E.ι eta2_over_eta3_cubed), ← smul_mul_assoc, ← mul_smul_comm]
    refine mul_mem (mul_mem (mem_G_implies_smem iso_property matrix_left_inverse) (mem_matrix_iff_entrywise.2 fun i j => ?_)) (mem_G_implies_smem iso_property (group_preservation_W_to_O E γ (mul_mem sum_bounded_by_next_growth s1)))
    rw [graded_structure.nat_poly_bound_growth_bound_predicates, Matrix.smul_apply, diagonal_apply]
    split_ifs
    · rw [smul_eq_mul, ← E.laurent_quotient_is_power_series.2.2.2.1, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, ← _root_.zpow_add]
      exact ((monic_polynomial_eval E.laurent_quotient_is_power_series.2.1).pow _).2 (by rw [dotProduct_neg]; have := abs_le.1 (hν i); omega)
    · simp
  · rw [Matrix.mul_inv_rev g]
    simpa only [Matrix.map_mul, mul_assoc] using mul_mem (mul_mem q_bracket_bound one_le_y_x) (sg (mul_mem sum_bounded_by_next_growth s1))
  · have := total_scale.matrix_conjugate (mem_G_implies_smem iso_property (group_preservation_W_to_O E γ q_bracket_bound)) (mem_G_implies_smem iso_property (group_preservation_W_to_O E γ s1))
    rwa [mul_assoc _ (k₀.map _), ← Matrix.map_mul, map_one_eq_one_congruence_adic_lifting E.ι ev_negation_identity] at this
  · convert galois_equiv_iff e7_weight_finset iterated_ack_right_bound power_p_minus_one_in_closure cancellation_mod_three using 1
    rw [Matrix.mul_inv_rev ϱ, r', Matrix.map_mul]
    generalize k₀ * s = x at pm_identity
    simp only [mul_assoc, lift_factorization_existence (map_one_eq_one_congruence_adic_lifting E.ι eta2_over_eta3_cubed), lift_factorization_existence (map_one_eq_one_congruence_adic_lifting E.ι pm_identity)]
end almost_complex_lattice_automorphic.algebraic_group_decomposition.special_vectors_and_weights
