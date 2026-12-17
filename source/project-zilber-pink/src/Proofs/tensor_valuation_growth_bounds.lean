import Proofs.diophantine_join_analytic_bounds
import Proofs.ackermann_growth_bound_2
import Proofs.bounded_growth_condition
import Proofs.coordinate_height_bound
import Proofs.ackermann_growth_bounds

set_option autoImplicit false
noncomputable section
namespace automorphic_transfer_framework.is_compatible_galois_descent_and_valuation_bounds
open almost_complex_lattice_automorphic augmented_filter_structure
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds triplet_structure)
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation (vector_field_and_frame_conditions scaling_factor_existence ht same_norm_implies_conj frobenius_twist_norm lie_subalgebra_construction)
open fast_growing_bounds_algebraic (vanishing_ideal_cone_geometry A growth_param_conditions iterate_99)
open theta_series_lie_algebra (polynomial_growth_bounds_5)
open Module (finrank)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {𝔲 : theta_series_lie_algebra.Sub r} {B : augmented_filter_structure g}

theorem tensor_product_nonvanishing_implies_factor_nonvanishing {κ κ' : Type} [Fintype κ] [Fintype κ'] {x : κ → ℂ} {x' : κ' → ℂ} (h : x' ≠ 0) {d t}
    (a : good_triples_height.is_compatible_galois_descent_and_valuation_bounds (scaling_factor_existence fun i : κ × κ' => x i.1 * x' i.2) d t) : good_triples_height.is_compatible_galois_descent_and_valuation_bounds (scaling_factor_existence x) d t := by
  obtain ⟨j, t0⟩ := Function.ne_iff.1 h
  obtain ⟨k, _, y, hd, hy, hh⟩ := a
  exact ⟨k, _, fun i => y ((i.1, j), (i.2, j)), hd, fun i => (hy _).trans (mul_div_mul_right _ _ t0),
    le_trans (div_le_div_of_nonneg_right ((Finset.sum_map Finset.univ ⟨fun i : κ × κ => ((i.1, j), (i.2, j)), fun a b e =>
      Prod.ext (congrArg (·.1.1) e) (congrArg (·.2.1) e)⟩ fun i => Height.logHeight₁ (y i)).ge.trans
        (Finset.sum_le_univ_sum_of_nonneg fun _ => Height.zero_le_logHeight₁ _)) (Nat.cast_nonneg _)) hh⟩
theorem valuation_bound_on_measures (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (b : full_theorem_hypotheses) (S : zeta_measure_structure) (hu : theta_series_lie_algebra.height_bounds_and_theta_series_approximation.automorphic_data_structure_automorphic_equivariance_bounds 𝔲) {p : B.P r} {T N N₁} (pm : p ∈ B.X r) (structure_equiv_lift : T ∈ theta_series_lie_algebra.shifted_set (theta_series_lie_algebra.pair_well_formed g 𝔲) p.1)
    (sz : theta_series_lie_algebra.spectral_gap_data (theta_series_lie_algebra.pair_well_formed g 𝔲 ⊔ lie_subalgebra_construction ⊥ T) N) (shift_two : B.E.def_is_adelic_cover (B.E.neighborhood_set_construction (B.shifted_value p)) N₁) : bound_predicate M (closure_transfer_across_spans M 𝔲 p) (N + N₁) := by
  have e1 : B.shifted_value (T, p.2) = B.shifted_value p := by
    obtain ⟨s, -, rfl⟩ := (((a.l.orbit_stabilizer_axioms_2 g r).2.2 _ pm.1).2.2.2.2.2 𝔲 hu).2.2.2.le structure_equiv_lift
    exact congrArg (fun τ => transfer_structure_congruence.probability_x B.e (B.π τ) p.2) (Matrix.ext fun i j => by simp [theta_series_lie_algebra.delta_i, theta_series_lie_algebra.corner_pair])
  obtain ⟨U, u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero⟩ := (((bounded_lattice_approximation.field_extension_property_bounded_lattice_approximation b.lv b.le_H_plus_one_times_pi b.galois_gl_finite_fiber_3 b.action_preserves_subspace_and_rank b.alg _ 3 _ _ _ three_pos dvd_rfl (Z.OpSubgroupStructure.card_le_two_pow_T (S.C B.E)) rfl).2 _ (projection_maps_to_base pm)).2.2 _).1 shift_two
  obtain ⟨w_of_EE_identity, w_of_WEx_identity⟩ := centralizer_join_subset a.l hu pm.1 structure_equiv_lift (theta_series_lie_algebra.height_bounds_and_theta_series_approximation.projection_decomposition_bound a.l theta_series_lie_algebra.height_bounds_and_theta_series_approximation.bottom_is_subalgebra structure_equiv_lift.1).1 le_rfl
  have W_cubed_zero := ((b.galois_gl_finite_fiber_3 _ _ _ (transcendence_degree.membership_gives_decomposition (b.le_H_plus_one_times_pi _ _ _ (transcendence_degree.membership_gives_decomposition u1)).2.2.2.2.1)).2.1 U (transcendence_degree.membership_gives_decomposition u1)
    fun y m => ⟨m.1, transcendence_degree.integral_form_monotone (sInf_le u1.2) m.2⟩).2 double_submodule_via_product.le
  refine ⟨(_, U), (T, p.2), ⟨w_of_EE_identity, e1 ▸ u1⟩, ⟨theta_series_lie_algebra.counting_function_monotone_in_k sz (by omega), N₁, by omega, triple_product_of_t_minus_one_is_zero⟩, ?_⟩
  simp only [closure_transfer_across_spans, shifted_set, combined_lie_algebra, w_of_WEx_identity, W_cubed_zero, e1]
theorem number_field_extension_with_bounded_degree_height_bound_number_field (fl : fast_growing_bounds_algebraic.K.bounded_set_finiteness) {R : ℕ} (b : growth_param_conditions R) (k : vector_field_and_frame_conditions) [NumberField k] : ∃ (K : vector_field_and_frame_conditions) (_ : NumberField K), k ≤ K ∧
    (∀ z, vanishing_ideal_cone_geometry R z → z ∈ K) ∧ finrank ℚ K ≤ finrank ℚ k * A 1 R := by
  obtain ⟨-, -, ζ, -, int_seq_to_bounded_denom, int_weight_to_lie, -, mk_derivative_from_leibniz⟩ := fl R {z | vanishing_ideal_cone_geometry R z} b fun _ u => u
  haveI : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {z : ℂ | vanishing_ideal_cone_geometry R z}) :=
    int_weight_to_lie ▸ IntermediateField.adjoin.finiteDimensional int_seq_to_bounded_denom.tower_top
  haveI := theta_series_lie_algebra.derivation_eval_structure.product_sum_eval (IntermediateField.adjoin ℚ {z : ℂ | vanishing_ideal_cone_geometry R z})
  exact ⟨k ⊔ _, theta_series_lie_algebra.derivation_eval_structure.product_sum_eval _, le_sup_left, fun z u => le_sup_right (a := k) (IntermediateField.subset_adjoin ℚ {z : ℂ | vanishing_ideal_cone_geometry R z} u),
    (IntermediateField.finrank_sup_le _ _).trans (Nat.mul_le_mul_left _ mk_derivative_from_leibniz.1)⟩
theorem polynomial_growth_upper_bound {b c e : ℕ} (f_preserves_bound : growth_param_conditions b) (h : e ≤ b) (h' : c ≤ A 1 b) : ∃ n ≤ A 20 b, ∀ X : ℝ, 2 ≤ X →
    0 ≤ X ^ e + b * (X * c) ^ b ∧ X ^ e + b * (X * c) ^ b ≤ X ^ n :=
  have : b ≤ b := le_rfl
  ((polynomial_growth_bounds_5.identity_is_polynomial_growth.pow e).add ((polynomial_growth_bounds_5.const b).mul ((polynomial_growth_bounds_5.identity_is_polynomial_growth.mul (polynomial_growth_bounds_5.const c)).pow b))).bound_witness (by
    repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound)

theorem abstract_structural_existence (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (b : full_theorem_hypotheses) (fl : fast_growing_bounds_algebraic.K.bounded_set_finiteness) (X : theta_series_lie_algebra.lie_algebra_height_and_submodule.Ext) (gl_int_to_matrix_R : good_triples_height.main_prop_statement_good_triples_height) (lc : good_triples_height.L.bounded_degree_bound_diophantine_approximation_bounds_2) : diophantine_approximation_bounds_7.large_k_property_instances diophantine_approximation_bounds_7.field_extension_separation_property diophantine_approximation_bounds_7.final_estimate := by
  intro F S one_point_to_k mk g M lv i f R h p pm d t ar
  replace pm : p ∈ i.B.X i.r := pm
  have to_onnf_abbrev := one_point_to_k.to_onnf_abbrev.tofast_growing_structure
  have h_block_diag_support : 65536 ≤ R := h.2.1.1
  have scaled_basis_function : growth_param_conditions (F R) := h_block_diag_support.trans (diophantine_approximation_bounds_7.F_strictly_exceeds_identity to_onnf_abbrev R).le
  have m_divisible_by_three : fast_growing_bounds_algebraic.OpSubgroupStructure 3 R := ⟨three_pos, dvd_rfl, by omega⟩
  have n1 := i.𝒟.model.ne _ pm.1
  have shift_two := ((S.C i.B.D).base M lv.1
    ((Nat.dvd_factorial three_pos (le_trans (by omega) (approximation_growth_bounds.E_geq_R_monotone_lower_bound 8 (g + 65536)))).trans lv.2)).1.model.ne _ pm.2
  obtain ⟨N, n, T, structure_equiv_lift, sz⟩ := good_triples_height.L.main_theorem_growth_bound a.G a.l a.b X a.h0 gl_int_to_matrix_R lc g M
    ⟨lv.1, (Nat.factorial_dvd_factorial (approximation_growth_bounds.E_mono_left (by norm_num) _)).trans lv.2⟩ _ _ i.𝒟 R h.1 p.1 pm.1 d t (tensor_product_nonvanishing_implies_factor_nonvanishing shift_two ar)
  obtain ⟨k, _, y, hd, hy, hh⟩ := ar
  obtain ⟨K, _, matrix_right_inverse, matrix_left_inverse, unit_shift_lemma⟩ := number_field_extension_with_bounded_degree_height_bound_number_field fl scaled_basis_function k
  obtain ⟨h1, h2⟩ := product_sequence_property_decomposition n1 shift_two (P := (· ∈ k)) fun j => Set.mem_of_eq_of_mem (hy j).symm (y j).2
  obtain ⟨N₁, c1, c2⟩ := one_point_to_k.cast_to_complex _ _ 3 R h.2.2.2.1 (one_point_to_k.implies_E _) m_divisible_by_three _ _ (projection_maps_to_base pm) (algebraic_independence_from_number_field K fun j => galois_descent_complex a.G K fun σ s => by
    have q : ∀ {κ : Type} {v : κ → ℂ}, v ≠ 0 → (∀ i, scaling_factor_existence v i ∈ k) → valid_params_probabilistic_independence_bounds (fun i => σ (v i)) v := fun n u =>
      same_norm_implies_conj (fun z => n (funext fun i => by simpa using congrFun z i)) (funext fun i => (s _ (matrix_right_inverse (u i))).symm.trans (map_div₀ σ _ _))
    obtain ⟨u, hu⟩ := mk g M lv i f R h σ (fun z u => s z (matrix_left_inverse z u)) p p ⟨pm, pm, algebraic_independence_product_galois σ (q n1 h1) (q shift_two h2)⟩
    exact (congrFun (frobenius_twist_norm (((S.C i.B.E).ex 3 σ three_pos dvd_rfl (s _ (matrix_left_inverse _ (one_point_to_k.nm.nm _ 3 R h.2.2.2.1 m_divisible_by_three).ζ))).2 _ _ _ hu
      ((S.C i.B.E).wf _ _ _ _ hu).2.2.1)) j).symm)
  refine ⟨N + N₁, ?_, valuation_bound_on_measures a b S i.𝒟.symm pm structure_equiv_lift sz c2⟩
  obtain ⟨m, m1, double_poly_map⟩ := polynomial_growth_upper_bound scaled_basis_function ((diophantine_approximation_bounds_7.ekR_bound_by_ackermann6 (k := 45) (by omega) (by omega)).trans
    ((diophantine_approximation_bounds_7.ackermann_level_ordering (m := 1) (n := 9) (by omega) R).trans (to_onnf_abbrev.le R))) le_rfl
  have t0 : 0 ≤ t := (theta_series_lie_algebra.height_bounds_and_theta_series_approximation.ht_nonneg_height_degree_bounds_3 y).trans hh
  have d0 : (0 : ℝ) ≤ d := d.cast_nonneg
  have abs_le_one_cases : (N₁ : ℝ) ≤ F R * (d * A 1 (F R)) ^ F R := by
    exact_mod_cast c1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (unit_shift_lemma.trans (Nat.mul_le_mul_right _ hd)) _))
  have c0_prime_bound : (2 : ℝ) ≤ d + t + 2 := le_add_of_nonneg_left (add_nonneg d0 t0)
  rw [Nat.cast_add]
  exact (add_le_add n (abs_le_one_cases.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg d0 (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right t0).trans (le_add_of_nonneg_right zero_le_two)) (Nat.cast_nonneg _)) _)
      (Nat.cast_nonneg _)))).trans ((double_poly_map _ c0_prime_bound).2.trans (pow_le_pow_right₀ (one_le_two.trans c0_prime_bound) (m1.trans (fast_growing_bounds_algebraic.gl_scaling_invariance.A_compose_function_bound to_onnf_abbrev (by decide)))))
end automorphic_transfer_framework.is_compatible_galois_descent_and_valuation_bounds
