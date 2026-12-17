import Proofs.covering_density_bounds
import Proofs.analytic_zero_locus

set_option autoImplicit false
noncomputable section
open fast_growing_bounds_algebraic.F
namespace almost_complex_lattice_automorphic.transcendence_degree.M
open Matrix Complex almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic Metric Filter
open matrix_quadratic_form_bounds (is_algebraically_dependent matrix_eq_entrywise valid_params_probabilistic_independence_bounds)

theorem rational_num_bound {s b C n T : ℕ} (index_three : 0 < b) (n0 : 0 < n) (h : (b * C * b) ^ n * T < s ^ n) :
    (b : ℝ) * (C * ((b : ℝ) * T ^ 2) ^ (1 / ((2 * n : ℕ) : ℝ))) < s := by
  refine lt_of_pow_lt_pow_left₀ (2 * n) s.cast_nonneg ?_
  rw [← mul_assoc, mul_pow, one_div, Real.rpow_inv_natCast_pow (by positivity) (by omega)]
  have : (b * C) ^ (2 * n) * (b * T ^ 2) ≤ ((b * C * b) ^ n * T) ^ 2 := by
    rw [mul_pow _ T, ← pow_mul', mul_pow _ b, mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) b))
  exact_mod_cast this.trans_lt ((Nat.pow_lt_pow_left h two_ne_zero).trans_eq (pow_mul' _ _ _).symm)
theorem lie_algebra_slice_properties (le_H_plus_one_times_pi : F.gram_matrix_determinant) (galois_gl_finite_fiber_3 : F.galois_gl_finite_fiber) (lie_algebra_decomp : F.axiom_dimension_formula) (al : master_axioms) (t0 : minimal_set_structure) (t2 : analytic_extension_property_covering_density_bounds) : iterative_bound_property_covering_density_bounds := by
  rintro D M κ _ θ 𝒯 M0 block_matrix_type B b C δ n ⟨index_three, PP, c, pb, re, h⟩ n0 V cut r T S T1 hS hp hj
  classical
  have hV : matrix_quadratic_form_bounds.F.ring_like_structure_on_relation D.X (matrix_quadratic_form_bounds.F.theta_specialization θ) V := cut.root_map_closed_map subset_rfl
  replace t0 := t0 D M κ θ 𝒯 M0 block_matrix_type B
  have sp : ∀ p ∈ D.X, ∀ q ∈ D.X, valid_params_probabilistic_independence_bounds (θ p) (θ q) → neighborhood_set_def D M q ⊆ neighborhood_set_def D M p := fun p a q b e => by
    obtain ⟨u, w⟩ := (t0.2 p a).1.1
    obtain ⟨U, x, c, d⟩ := (t0.1 _).1 u
    exact (t0.2 q b).1.2 ⟨u, F_equivalence_transfer (d ▸ (al D M κ θ 𝒯 M0 block_matrix_type B U x (membership_gives_decomposition c)).1.1) w b e⟩
  by_contra! hc
  have iterated_tower_bounds : (1 : ℝ) ≤ T := Nat.one_le_cast.2 T1
  have bound_iterated : (1 : ℝ) ≤ b := Nat.one_le_cast.2 index_three
  choose! q q_bracket_bound pm_identity ev_negation_identity using fun p (u : p ∈ S) => show ∃ q, valid_params_probabilistic_independence_bounds (θ p) (θ q) ∧ neighborhood_set_def D M q = neighborhood_set_def D M p ∧
      ∃ P ∈ PP, D.approximable_by_witness P c q by
    have a := zero_locus_subset_of_X hV (hS p u).1
    obtain ⟨γ, b, P, d, e⟩ := re p a
    have f := (B.sep _ a _ e.1).2 ⟨γ, b, rfl⟩
    exact ⟨_, f, (sp _ a _ e.1 f).antisymm (sp _ e.1 _ a (frac_ring_poly_relation_is_symmetric f)), P, d, e⟩
  choose! v boolean_component_weight using fun x (u : x ∈ S.image q) => show ∃ v : sq_matrix D.n ℤ, (x ∈ V ∧ D.sd x = r ∧ ∃ P ∈ PP, D.approximable_by_witness P c x) ∧
      (∀ i j, |(v i j : ℝ)| ≤ b * T ^ 2) ∧ ∃ U N, D.good_sequence_properties U x ∧ D.product_height U x = D.sd x ∧ D.projection_structure_step_filtration_projection U N v by
    obtain ⟨p, u', rfl⟩ := Finset.mem_image.1 u
    replace u := u'
    obtain ⟨a1, a2, N, a3, a_le_t_minus_invR_times_J_with_Q⟩ := hS p u
    obtain ⟨P, bound_iterated, k_leq_R_bound⟩ := ev_negation_identity p u
    rw [← pm_identity p u] at a2 a_le_t_minus_invR_times_J_with_Q
    obtain ⟨U, c1, c2, abs_le_one_cases⟩ := ((t0.2 _ k_leq_R_bound.1).2.2 N).1 a_le_t_minus_invR_times_J_with_Q
    obtain ⟨v, d1, d2⟩ := (h P bound_iterated).1 U _ N k_leq_R_bound (membership_gives_decomposition c1) abs_le_one_cases
    exact ⟨v, ⟨F_equivalence_transfer hV a1 k_leq_R_bound.1 (q_bracket_bound p u), (t0.2 _ k_leq_R_bound.1).2.1.symm.trans a2, P, bound_iterated, k_leq_R_bound⟩,
      fun i j => (d1 i j).trans (by gcongr), U, N, c1, c2, abs_le_one_cases.1, d2⟩
  obtain ⟨P, hP, ha⟩ := Finset.exists_lt_of_sum_lt (s := PP) (f := fun _ => C δ (2 * n) * ((b : ℝ) * T ^ 2) ^ (1 / ((2 * n : ℕ) : ℝ)))
    (g := fun P => (((S.image q).filter (D.approximable_by_witness P c)).card : ℝ)) (by
      rw [Finset.sum_const, nsmul_eq_mul]
      refine ((mul_le_mul_of_nonneg_right (Nat.cast_le.2 pb) (by positivity)).trans_lt (rational_num_bound index_three n0 hc)).trans_le ?_
      rw [← Finset.card_image_of_injOn (f := q) fun p u p' u' e => hp p u p' u' (by
        obtain ⟨s, a, b⟩ := q_bracket_bound p u
        obtain ⟨s', a', b'⟩ := frac_ring_poly_relation_is_symmetric (q_bracket_bound p' u')
        exact ⟨s' * s, mul_ne_zero a' a, by rw [b', ← e, b, smul_smul]⟩)]
      exact_mod_cast (Finset.card_le_card fun x u => Finset.mem_biUnion.2 ((boolean_component_weight x u).1.2.2.imp fun a w =>
        ⟨w.1, Finset.mem_filter.2 ⟨u, w.2⟩⟩)).trans Finset.card_biUnion_le)
  obtain ⟨x, x1, x', c0_prime_bound, y, w, one_le_y_x, y2, rfl, h_zero_set_cover, def_delta_weighted_term, h_self_of_nhds_2⟩ := (h P hP).2 δ (2 * n) V (by omega) cut _ _ v (by nlinarith) (fun x u => by
    obtain ⟨a1, a2, U, N, a3, -, a_le_t_minus_invR_times_J_with_Q⟩ := boolean_component_weight x (Finset.mem_filter.1 u).1
    exact ⟨a1.1, (Finset.mem_filter.1 u).2, ((le_H_plus_one_times_pi D U x (membership_gives_decomposition a3)).2.2.2.2.2.2.2.2 N _ a_le_t_minus_invR_times_J_with_Q x a3.1).2 (membership_gives_decomposition a3), a2⟩) ha
  replace x1 := (Finset.mem_filter.1 x1).1
  obtain ⟨a1, -, U, N, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A⟩ := boolean_component_weight x' (Finset.mem_filter.1 c0_prime_bound).1
  have index_three : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have bound_iterated := kernel_membership_iff_stability le_H_plus_one_times_pi galois_gl_finite_fiber_3 a3 (((le_H_plus_one_times_pi D U _ (membership_gives_decomposition a3)).2.2.2.2.2.2.2.2 N _ ackermann_bound_by_A _ (one_le_y_x.2.1 0 index_three)).1 (h_zero_set_cover ▸ (h_self_of_nhds_2 0 index_three).2))
  obtain ⟨W, delta_x_expansion_sum, delta_eq_difference, h_main_implication⟩ := t2 D M κ θ 𝒯 M0 block_matrix_type B V U N _ y w hV one_le_y_x y2 def_delta_weighted_term h_zero_set_cover ackermann_bound_by_A (((lie_algebra_decomp D U _).1 a3).1 _ bound_iterated)
    (((galois_gl_finite_fiber_3 D U _ (membership_gives_decomposition a3)).1 _ bound_iterated).2.trans (a_le_t_minus_invR_times_J_with_Q.trans (a1.2.1.trans (boolean_component_weight _ x1).1.2.1.symm))) h_self_of_nhds_2
  obtain ⟨p, u, e⟩ := Finset.mem_image.1 x1
  rw [← e] at delta_eq_difference h_main_implication
  exact hj p u ⟨W, delta_x_expansion_sum, F_equivalence_transfer delta_x_expansion_sum.1 delta_eq_difference (zero_locus_subset_of_X hV (hS p u).1) (frac_ring_poly_relation_is_symmetric (q_bracket_bound p u)), pm_identity p u ▸ h_main_implication⟩

end almost_complex_lattice_automorphic.transcendence_degree.M
