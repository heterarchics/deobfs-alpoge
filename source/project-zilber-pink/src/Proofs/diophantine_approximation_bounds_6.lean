import Proofs.polynomial_growth_bound_4
import Proofs.proportional_vectors_bound
import Proofs.smooth_function_algebra

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace almost_complex_lattice_automorphic.smoothness_elimination_density.lifting_condition_integrality_embedding_bounded
open Matrix almost_complex_lattice_automorphic.W.matrix_determinant_and_nullspace
open W (bounded_integral_element_conjecture_hypothesis_coercions)
theorem polynomial_bound_n {normalized_valuation_ratio_diophantine_approximation_and_valuation : ℕ} (f_preserves_bound : fast_growing_bounds_algebraic.growth_param_conditions normalized_valuation_ratio_diophantine_approximation_and_valuation) {n : ℕ} (_ : n ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation) : fast_growing_bounds_algebraic.polynomial_growth_bound.rho_structure (fast_growing_bounds_algebraic.A 30 normalized_valuation_ratio_diophantine_approximation_and_valuation) fun x => (n + 1) * (x ^ (1 + n ^ 2 + n) * (n + 1) ^ n * 1) + x := by
  repeat' first | (with_reducible first | apply fast_growing_bounds_algebraic.polynomial_growth_bound.prime_in_base_ring f_preserves_bound | apply fast_growing_bounds_algebraic.polynomial_growth_bound.pm f_preserves_bound | apply fast_growing_bounds_algebraic.polynomial_growth_bound.nat_poly_bound_growth_bound_predicates f_preserves_bound | exact fast_growing_bounds_algebraic.polynomial_growth_bound.principal_ideal_pair f_preserves_bound | exact fast_growing_bounds_algebraic.polynomial_growth_bound.poly_q_is f_preserves_bound | exact fast_growing_bounds_algebraic.polynomial_growth_bound.p_ne_two_jet_integral_uniqueness f_preserves_bound | exact fast_growing_bounds_algebraic.polynomial_growth_bound.two_pow_le_ack_three f_preserves_bound | apply fast_growing_bounds_algebraic.polynomial_growth_bound.sum_of_coefficients f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | (apply fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer; assumption) | assumption) | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide)
theorem polynomial_bound_n_c1 {normalized_valuation_ratio_diophantine_approximation_and_valuation : ℕ} (f_preserves_bound : fast_growing_bounds_algebraic.growth_param_conditions normalized_valuation_ratio_diophantine_approximation_and_valuation) {n c₁ : ℕ} (_ : n ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation) (_ : c₁ ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation) : fast_growing_bounds_algebraic.polynomial_growth_bound.rho_structure (fast_growing_bounds_algebraic.A 30 normalized_valuation_ratio_diophantine_approximation_and_valuation) fun V => V * V ^ n ^ 2 * (V * (V * V + 1) + 1) ^ n +
    ((V + V * (V * V + 1) + V ^ (n + 1) + card_le_two_pow_T n V + 2) ^ c₁ + V) + (V * (V * V + 1) + (V * (V * V + 1) + V * (V * (V * (V * V))))) := by
  simp only [card_le_two_pow_T, bound_iterated]
  repeat' first | (with_reducible first | apply fast_growing_bounds_algebraic.polynomial_growth_bound.prime_in_base_ring f_preserves_bound | apply fast_growing_bounds_algebraic.polynomial_growth_bound.pm f_preserves_bound | apply fast_growing_bounds_algebraic.polynomial_growth_bound.nat_poly_bound_growth_bound_predicates f_preserves_bound | exact fast_growing_bounds_algebraic.polynomial_growth_bound.principal_ideal_pair f_preserves_bound | exact fast_growing_bounds_algebraic.polynomial_growth_bound.poly_q_is f_preserves_bound | exact fast_growing_bounds_algebraic.polynomial_growth_bound.p_ne_two_jet_integral_uniqueness f_preserves_bound | exact fast_growing_bounds_algebraic.polynomial_growth_bound.two_pow_le_ack_three f_preserves_bound | apply fast_growing_bounds_algebraic.polynomial_growth_bound.sum_of_coefficients f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | (apply fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer; assumption) | assumption) | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide)
end almost_complex_lattice_automorphic.smoothness_elimination_density.lifting_condition_integrality_embedding_bounded
namespace almost_complex_lattice_automorphic.smoothness_elimination_density.lifting_condition_integrality_embedding_bounded
open Matrix almost_complex_lattice_automorphic.W.matrix_determinant_and_nullspace
open W (bounded_integral_element_conjecture_hypothesis_coercions)
theorem existence_bound_A32 {normalized_valuation_ratio_diophantine_approximation_and_valuation : ℕ} (f_preserves_bound : fast_growing_bounds_algebraic.growth_param_conditions normalized_valuation_ratio_diophantine_approximation_and_valuation) {n c₁ : ℕ} (h0 : n ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation) (h1 : c₁ ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation) : ∃ c ≤ fast_growing_bounds_algebraic.A 32 normalized_valuation_ratio_diophantine_approximation_and_valuation, fast_growing_bounds_algebraic.polynomial_growth_bound.extract_witness_from_existential_bounded_field_degree_framework (fun _ : True => rational_num_bound n c₁) c := by
  obtain ⟨a, s₁, ha⟩ := fast_growing_bounds_algebraic.polynomial_growth_bound.growth_bound_extraction f_preserves_bound (polynomial_bound_n f_preserves_bound h0)
  obtain ⟨b, s₂, hb⟩ := fast_growing_bounds_algebraic.polynomial_growth_bound.growth_bound_extraction f_preserves_bound (polynomial_bound_n_c1 f_preserves_bound h0 h1)
  beta_reduce at ha hb
  refine ⟨a * b, fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound s₁ s₂, fun Δ B e_base_sequence => ?_⟩
  clear s₁ s₂
  have d0 : (0 : ℝ) ≤ Δ := Δ.cast_nonneg
  have h1 := ha (Δ + B + 2) (by linarith)
  have h2 : (twist_unit n Δ : ℝ) ≤ (n + 1) * ((Δ + B + 2) ^ (1 + n ^ 2 + n) * (n + 1) ^ n * 1) := by
    have : (Δ : ℝ) + 1 ≤ Δ + B + 2 := by linarith
    rw [twist_unit]; push_cast; gcongr
  have h3 : (0 : ℝ) ≤ twist_unit n Δ := Nat.cast_nonneg _
  exact ⟨(Δ + B + 2) ^ a, by linarith, by linarith, (hb _ (by linarith)).trans_eq (pow_mul _ _ _).symm⟩
end almost_complex_lattice_automorphic.smoothness_elimination_density.lifting_condition_integrality_embedding_bounded
namespace almost_complex_lattice_automorphic.smoothness_elimination_density.lifting_condition_integrality_embedding_bounded
open Matrix almost_complex_lattice_automorphic.smoothness_elimination_density.K
open W (bounded_integral_element_conjecture_hypothesis_coercions nonvanishing_up_to_scalar is_zariski_dense_subset derivation_as_end taylor_determinant)
set_option maxSynthPendingDepth 3 in
theorem lift_bound_A32 {normalized_valuation_ratio_diophantine_approximation_and_valuation : ℕ} (f_preserves_bound : fast_growing_bounds_algebraic.growth_param_conditions normalized_valuation_ratio_diophantine_approximation_and_valuation) (commutator_x : m_def_5) (pr : matrix_determinant_diophantine_approximation.compact_escape_bound) {n : ℕ} (h0 : n ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation) (li : ∃ c ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation, fast_growing_bounds_algebraic.polynomial_growth_bound.extract_witness_from_existential_bounded_field_degree_framework (fun h : W.auxiliary_linear_relation => h n) c) :
    ∃ c ≤ fast_growing_bounds_algebraic.A 32 normalized_valuation_ratio_diophantine_approximation_and_valuation, fast_growing_bounds_algebraic.polynomial_growth_bound.extract_witness_from_existential_bounded_field_degree_framework (fun h : W.lam_power_invariance_axioms => h n) c := by
  obtain ⟨c₁, h1, li⟩ := li
  obtain ⟨c, h2, nu⟩ := existence_bound_A32 f_preserves_bound h0 h1
  replace li := fun D => li D
  replace nu := fun D => nu D
  refine ⟨c, h2, fun D r M w z Δ bounded_of_succ h_witness_87 E r' u β Q S B e_base_sequence hβ hQ property_embedding_monotone_in_R valuation_prime_not_dvd sp hS => ?_⟩
  clear h2
  obtain ⟨cd, ch⟩ := ex commutator_x hβ
  obtain ⟨-, M0, block_matrix_type, w_is_grade_zero, wr'⟩ := E.pos
  have en : derivation_as_end D ≤ n := ((Fintype.card_fin _).symm.trans_le (hβ.1.fintype_card_le_finrank.trans_eq (Module.finrank_fin_fun ℂ))).trans bounded_of_succ
  have twist_map := fun J => (pr D M w r z β J M0 block_matrix_type E.theta_specialization hβ).1
  have hΔ : Δ * M ^ D.n ^ 2 * w ^ derivation_as_end D ≤ (Δ + 1) ^ (1 + n ^ 2 + n) := by
    rw [pow_add, pow_add, pow_one]
    exact Nat.mul_le_mul (Nat.mul_le_mul Δ.le_succ ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right Δ.succ_pos
      (Nat.pow_le_pow_left bounded_of_succ 2)))) ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right Δ.succ_pos en))
  have one_point_weighted_sum_probabilistic_independence_bounds : (derivation_as_end D + 1) * ((Δ + 1) ^ (1 + n ^ 2 + n) * (derivation_as_end D + 1) ^ derivation_as_end D * 1) ≤ twist_unit n Δ :=
    Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right 1 (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (by omega) _).trans
      (Nat.pow_le_pow_right n.succ_pos en))))
  have eZ : derivation_as_end D + 1 ≤ twist_unit n Δ := (Nat.le_mul_of_pos_right _ (by positivity)).trans one_point_weighted_sum_probabilistic_independence_bounds
  have single_derivation : Δ + 1 ≤ twist_unit n Δ := ((Nat.le_self_pow (by omega) _).trans ((Nat.le_mul_of_pos_right _ (by positivity)).trans
    ((mul_one _).ge.trans (Nat.le_mul_of_pos_left _ (by omega))))).trans one_point_weighted_sum_probabilistic_independence_bounds
  obtain ⟨V, all_entries_in_trivial_subring, h_bound_76, hV⟩ := nu Δ B e_base_sequence
  obtain ⟨V₀, h_nu_zero, h_v0_property_2, v_bound⟩ := nu Δ 0 le_rfl
  generalize twist_unit n Δ = Z at one_point_weighted_sum_probabilistic_independence_bounds eZ single_derivation all_entries_in_trivial_subring h_nu_zero
  have cone_span_set : w ≤ Z := by omega
  have rZ : r ≤ Z := by omega
  have index_three : ∀ V : ℝ, 0 ≤ V → 0 ≤ card_le_two_pow_T n V := fun V h => by unfold card_le_two_pow_T bound_iterated; positivity
  have h_poly_bound_5 : Z * (Z * Z + 1) + (Z * (Z * Z + 1) + Z * (Z * (Z * (Z * Z)))) ≤ Q := le_trans (Nat.cast_le (α := ℝ).1 (by
    have := index_three V₀ h_v0_property_2
    rw [add_zero] at v_bound
    push_cast
    exact le_trans (by gcongr) ((le_add_of_nonneg_left (by positivity)).trans v_bound))) hQ
  have mZ : w * (derivation_as_end D + 1) + 1 ≤ Z * Z + 1 := by gcongr
  have m0 : 0 < w * (derivation_as_end D + 1) + 1 := Nat.succ_pos _
  have h_ker_eq := Nat.mul_le_mul cone_span_set mZ
  have x_param_var : w * Z ≤ Z * (Z * Z + 1) := Nat.mul_le_mul cone_span_set ((Nat.le_mul_self Z).trans (Nat.le_succ _))
  choose! t t0 ht using fun y m => (hS y m).1.2
  obtain ⟨I, hI⟩ := E.derivative_injectivity β hβ _ (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.zero_mem_V (D := D))
  obtain ⟨d, d1, G, g1, ⟨x, hx, g2⟩, eta2_over_eta3_cubed⟩ := theta_proportionality ch E property_embedding_monotone_in_R (fun y m => ⟨t0 y m, fun i => W.matrix_determinant_and_nullspace.mono (ht y m i) h_bound_76⟩) hΔ one_point_weighted_sum_probabilistic_independence_bounds (by omega) all_entries_in_trivial_subring en hI
    rZ eZ fun J => (twist_map J).1.1
  have determinant_nat_abs := Nat.mul_le_mul cone_span_set (Nat.mul_le_mul cone_span_set d1)
  have triple_y_one_one_y_inv : ∀ i, D.symplectic_change_of_basis M _ (u · i) := fun i => (sp _).2 ⟨Pi.single i 1, fun y _ => (single_one_dotProduct i _).symm⟩
  have good_dim := E.dim M _ _ _ M0 triple_y_one_one_y_inv valuation_prime_not_dvd
  have kernel_vanishes_on_range_complement := e_base_sequence.trans h_bound_76
  have matrix_map_subtype : ∀ {a : ℕ}, a ≤ Z → (a : ℝ) ≤ V := fun h => (Nat.cast_le.2 h).trans all_entries_in_trivial_subring
  have eval_subst_valuation : 1 ≤ V := Nat.cast_one.symm.trans_le (matrix_map_subtype (by omega))
  have range_e_mulvec_iff_fixed : ((w * (derivation_as_end D + 1) + 1 : ℕ) : ℝ) ≤ V * V + 1 := (Nat.cast_le.2 mZ).trans (by push_cast; gcongr)
  have eventually_relation_at_top : ((w * (w * (derivation_as_end D + 1) + 1) : ℕ) : ℝ) ≤ V * (V * V + 1) := (Nat.cast_le.2 h_ker_eq).trans (by push_cast; gcongr)
  have radius_volume_bound : (r' : ℝ) ≤ V * V ^ n ^ 2 * (V * (V * V + 1) + 1) ^ n := (Nat.cast_le.2 good_dim).trans (by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_succ]
    exact mul_le_mul (mul_le_mul (matrix_map_subtype (by omega)) ((pow_le_pow_left₀ (by positivity) (matrix_map_subtype (by omega)) _).trans (pow_le_pow_right₀ eval_subst_valuation
      (Nat.pow_le_pow_left bounded_of_succ 2))) (by positivity) kernel_vanishes_on_range_complement) ((pow_le_pow_left₀ (by positivity) (add_le_add eventually_relation_at_top le_rfl) _).trans
        (pow_le_pow_right₀ (le_add_of_nonneg_left (by positivity)) en)) (by positivity) (by positivity))
  have p1 : 0 ≤ V * (V * (V * bound_iterated (n + 2) V + V)) := by unfold bound_iterated; positivity
  have p2 : B ≤ (V * V + 1) * V := h_bound_76.trans (le_mul_of_one_le_left kernel_vanishes_on_range_complement (le_add_of_nonneg_left (by positivity)))
  have L : ∀ (κ : Type) [Fintype κ] (h g : vec_2 D.n ℝ → κ → ℂ) (k' : ℕ), (Fintype.card κ : ℝ) ≤ V ^ (n + 1) →
      w * (w * (derivation_as_end D + 1) + 1) + w * k' ≤ Q → (∀ j, bounded_moment_condition M w k' S t (g · j) (card_le_two_pow_T n V) ∧ D.symplectic_change_of_basis M (w * (w * (derivation_as_end D + 1) + 1)) (h · j)) →
      (∀ y ∈ D.X, ∃ i, h y i ≠ 0 ∧ ∀ l, g y l * h y i = g y i * h y l) → (∃ y ∈ D.X, ∃ i, g y i ≠ 0) → ∃ lam : ℂ, lam ≠ 0 ∧
        ∀ y ∈ S, ∀ s : ℂ, (∀ i, bounded_integral_element_conjecture_hypothesis_coercions B (s * u y i)) → ∀ j, bounded_integral_element_conjecture_hypothesis_coercions ((Δ + B + 2) ^ c) (s * (lam * h y j)) := fun κ _ h g k' a1 a2 a3 a_le_t_minus_invR_times_J_with_Q ⟨y, hy, i, ackermann_bound_by_A⟩ => by
    have e := (Fintype.equivFin κ).symm
    obtain ⟨lam, a, p_adic_prime_nonzero, l1, choice_q_H_pi_bound⟩ := li D r M w z Δ bounded_of_succ h_witness_87 E _ r' _ u (fun y j => h y (e j)) (fun y j => g y (e j)) (w * k') S _ (index_three V kernel_vanishes_on_range_complement)
      ⟨property_embedding_monotone_in_R.1, fun k l => property_embedding_monotone_in_R.2 k (l.trans a2)⟩ triple_y_one_one_y_inv valuation_prime_not_dvd (fun j => ⟨(a3 _).1.1, (sp _).1 (a3 _).2⟩) (fun y hy => by
        obtain ⟨i, bound_iterated, k_leq_R_bound⟩ := a_le_t_minus_invR_times_J_with_Q y hy
        obtain ⟨i, rfl⟩ := e.surjective i
        exact trivial_parameters (i := i) bound_iterated fun l => k_leq_R_bound _) ⟨y, hy, fun o => ackermann_bound_by_A ((congrArg _ (e.apply_symm_apply i)).symm.trans (congrFun o _))⟩
      fun y m => ⟨(hS y m).2.imp_right (Exists.imp fun s => And.imp_right fun k i => W.matrix_determinant_and_nullspace.mono (k i) (p2.trans (le_add_of_nonneg_left p1))),
        fun o => ⟨o, _, pow_ne_zero k' (t0 y m), fun j => (a3 _).1.2 y m⟩⟩
    refine ⟨lam, p_adic_prime_nonzero, fun y m s hs j => ?_⟩
    obtain ⟨j, rfl⟩ := e.surjective j
    rw [choice_q_H_pi_bound y (property_embedding_monotone_in_R.1 m) j, ← smul_eq_mul, ← dotProduct_smul]
    have := index_three V kernel_vanishes_on_range_complement
    have := matrix_map_subtype (a := Δ) (by omega)
    exact W.matrix_determinant_and_nullspace.mono (dot_product (l1 j) (u := s • u y) hs) (le_trans (add_le_add radius_volume_bound (add_le_add (by gcongr) h_bound_76))
      ((le_add_of_nonneg_right (by positivity)).trans hV))
  have integer_matrix_norm_bound : ∀ y ∈ D.X, ∃ i, z y i ≠ 0 := fun y hy => Function.ne_iff.1 fun o => let ⟨J, left_kernel_of_one_minus_eps⟩ := E.derivative_injectivity β hβ y hy
    left_kernel_of_one_minus_eps (det_eq_zero_of_column_eq_zero 0 fun j => congrFun o (J j))
  have frobenius_lift_degree_bound_result : ∀ i, D.symplectic_change_of_basis M (w * (w * (derivation_as_end D + 1) + 1)) fun y => z y i ^ (w * (derivation_as_end D + 1) + 1) := fun i => by
    rw [mul_comm w]; exact power_of_bounded_function_q_submodule_and_formal_series (E.theta_specialization i) _
  obtain ⟨l₁, n₁, h₁⟩ := L (Fin r) (fun y i => z y i ^ (w * (derivation_as_end D + 1) + 1)) (fun y i => z y i ^ (w * (derivation_as_end D + 1) + 1)) (w * (derivation_as_end D + 1) + 1)
    (by rw [Fintype.card_fin]; exact (matrix_map_subtype rZ).trans (le_self_pow₀ eval_subst_valuation n.succ_ne_zero)) (by omega) (fun i => ⟨⟨frobenius_lift_degree_bound_result i, fun y m => by
      rw [← mul_pow]
      exact W.matrix_determinant_and_nullspace.mono (W.matrix_determinant_and_nullspace.pow (ht y m i) _) ((mul_le_mul range_e_mulvec_iff_fixed h_bound_76 e_base_sequence (by positivity)).trans (le_add_of_nonneg_left p1))⟩, frobenius_lift_degree_bound_result i⟩)
    (fun y hy => (integer_matrix_norm_bound y hy).imp fun i o => ⟨pow_ne_zero _ o, fun l => mul_comm _ _⟩) ⟨x, hx, (integer_matrix_norm_bound x hx).imp fun i o => pow_ne_zero _ o⟩
  obtain ⟨l₂, n₂, h₂⟩ := L (Fin (derivation_as_end D + 1) → Fin r) (fun y J => taylor_determinant D β (fun x => z x ∘ J) y ^ w) (fun y J => G J y ^ w) (w * d) (by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
      exact (pow_le_pow_left₀ (by positivity) (matrix_map_subtype rZ) _).trans (pow_le_pow_right₀ eval_subst_valuation (by omega))) (by omega)
    (fun J => ⟨((g1 J).pow w).mono ((mul_le_mul_of_nonneg_right (matrix_map_subtype cone_span_set) (by unfold bound_iterated; positivity)).trans
      (le_add_of_nonneg_right (by positivity))), power_of_bounded_function_q_submodule_and_formal_series (twist_map J) w⟩)
    (fun y hy => (E.derivative_injectivity β hβ y hy).imp fun J o => ⟨pow_ne_zero _ o, fun J' => by rw [← mul_pow, ← mul_pow, eta2_over_eta3_cubed J' J y hy]⟩)
    ⟨x, hx, I, pow_ne_zero _ g2⟩
  refine ⟨l₂ / l₁, hβ, div_ne_zero n₂ n₁, S, property_embedding_monotone_in_R, fun y m => ?_⟩
  obtain ⟨-, s, s0, hs⟩ := (hS y m).2
  obtain ⟨l, hl⟩ := IsAlgClosed.exists_pow_nat_eq (s * l₁) m0
  refine ⟨l, fun o => mul_ne_zero s0 n₁ (by rw [← hl, o, zero_pow m0.ne']), fun i => factorization_exponent_stability_result m0 (by positivity) ?_, fun J => ?_⟩
  · rw [mul_pow, hl, mul_assoc]
    exact h₁ y m s hs i
  · rw [hl, mul_assoc, ← mul_assoc l₁, mul_div_cancel₀ _ n₁]
    exact h₂ y m s hs J
end almost_complex_lattice_automorphic.smoothness_elimination_density.lifting_condition_integrality_embedding_bounded
namespace almost_complex_lattice_automorphic.smoothness_elimination_density
open Matrix MvPolynomial
open W hiding exists_good_decomposition_basis_existence_decomposition all_decomposable bounded_element_approximation parametric_transfer_property bounded_element_norm_inequality step_5_property morphism_data_spectral_diophantine_framework existence_of_galois_span_family dimension_bound_statement linear_independence_span_bound transfer_property_matrix_determinant_diophantine_approximation extension_rank_statement main_hypothesis_bundle_patching_and_fixed_points algebraic_closure derivation_galois_valuation_integrality projections_sum_norm_bound norm_lower_bound_polynomial_coefficients jet_extension_local weight_distribution_existence is_p_adic_valuation_cond derivation_logarithmic_derivative_integrality dual_galois_extension_property schanuel_type_statement
theorem explicit_witness_bound_from_existential (h_m_def : m_def_5) (n₀ : ℕ) : fast_growing_bounds_algebraic.polynomial_growth_bound.extract_witness_from_existential_bounded_field_degree_framework (fun h : W.auxiliary_linear_relation => h n₀) (2 * (2 + n₀ ^ 2 + n₀) + 2) := by
  intro D r M w z Δ h_clearable_product h_negation_bound_5 hE k r' n u h g k' S B hB0 hS hu hli hg h_log_height_bound_12 hgne hH
  have hM : 0 < M := hE.pos.2.1
  have hde : derivation_as_end D ≤ D.n := by
    obtain ⟨β, hβ⟩ := (h_m_def D).1
    simpa using hβ.1.fintype_card_le_finrank
  have hr' : r' ≤ Δ * M ^ D.n ^ 2 * (k + 1) ^ derivation_as_end D := hE.dim M k r' (fun i y => u y i) hM hu hli
  have squared_polynomial_bound : ∀ j, D.symplectic_change_of_basis M k' (g · j) := fun j => (hg j).1
  choose twisted_section h_idempotent_11 using fun j => (hg j).2
  let H : vec_2 D.n ℝ → Fin n → ℂ := fun y j => twisted_section j ⬝ᵥ u y
  have h_log_norm_identity : ∀ j, D.symplectic_change_of_basis M k (H · j) := fun j => smooth_dot_product hu (twisted_section j)
  have conductor_discriminant_bound_height_and_lattice_definitions : ∀ y ∈ D.X, h y = H y := fun y hy => funext fun j => h_idempotent_11 j y hy
  have h_eval_bound_4 : ∀ y ∈ D.X, H y ≠ 0 := fun y hy => conductor_discriminant_bound_height_and_lattice_definitions y hy ▸ (h_log_height_bound_12 y hy).1
  have hgs : ∀ y ∈ D.X, ∃ t : ℂ, ∀ i, g y i = t * H y i := fun y hy => by
    obtain ⟨t, ht⟩ := (h_log_height_bound_12 y hy).2
    exact ⟨t, fun i => by rw [ht, conductor_discriminant_bound_height_and_lattice_definitions y hy]; rfl⟩
  have transcendence_basis_implies_intermediate_field_generation : ∀ y : S, ∃ t : ℂ, t ≠ 0 ∧ ∀ l, bounded_integral_element_conjecture_hypothesis_coercions B (t * u y l) := fun y => (hH y y.2).1.2
  have divisibility_property_for_object : ∀ y : S, ∃ t : ℂ, (g y ≠ 0 → t ≠ 0) ∧ ∀ j, bounded_integral_element_conjecture_hypothesis_coercions B (t * g y j) := by
    intro y
    by_cases hy : g y = 0
    · exact ⟨0, fun h' => absurd hy h', fun j => by simpa using (matrix_determinant_and_nullspace.integrable_zero_2 : bounded_integral_element_conjecture_hypothesis_coercions B 0)⟩
    · obtain ⟨_, t, ht, ht'⟩ := (hH y y.2).2 hy
      exact ⟨t, fun _ => ht, ht'⟩
  choose trace_zero_sl2_subalgebra h_comap_exists transcendence_basis_implies_intermediate_field_generation using transcendence_basis_implies_intermediate_field_generation
  choose tg h_divisibility_10 divisibility_property_for_object using divisibility_property_for_object
  let R : (S × Fin n × Fin n) → (Fin n × Fin r') → ℂ := fun p q =>
    (if q.1 = p.2.2 then tg p.1 * g p.1 p.2.1 else 0) * (trace_zero_sl2_subalgebra p.1 * u p.1 q.2) -
    (if q.1 = p.2.1 then tg p.1 * g p.1 p.2.2 else 0) * (trace_zero_sl2_subalgebra p.1 * u p.1 q.2)
  have h_witness_20 : ∀ p q, bounded_integral_element_conjecture_hypothesis_coercions (B + B) (R p q) := by
    intro p q
    show bounded_integral_element_conjecture_hypothesis_coercions (B + B) ((if q.1 = p.2.2 then tg p.1 * g p.1 p.2.1 else 0) * (trace_zero_sl2_subalgebra p.1 * u p.1 q.2) -
      (if q.1 = p.2.1 then tg p.1 * g p.1 p.2.2 else 0) * (trace_zero_sl2_subalgebra p.1 * u p.1 q.2))
    by_cases h1 : q.1 = p.2.2 <;> by_cases h2 : q.1 = p.2.1
    · have e : p.2.1 = p.2.2 := h2.symm.trans h1
      rw [if_pos h1, if_pos h2, e, sub_self]; exact matrix_determinant_and_nullspace.integrable_zero_2
    · rw [if_pos h1, if_neg h2, zero_mul, sub_zero]; exact matrix_determinant_and_nullspace.mul (divisibility_property_for_object _ _) (transcendence_basis_implies_intermediate_field_generation _ _)
    · rw [if_neg h1, if_pos h2, zero_mul, zero_sub]
      simpa using matrix_determinant_and_nullspace.prop_to_sign (matrix_determinant_and_nullspace.mul (divisibility_property_for_object p.1 p.2.2) (transcendence_basis_implies_intermediate_field_generation p.1 q.2)) 1
    · rw [if_neg h1, if_neg h2, zero_mul, sub_zero]; exact matrix_determinant_and_nullspace.integrable_zero_2
  let V : ((Fin n × Fin r') → ℂ) → vec_2 D.n ℝ → Fin n → ℂ := fun x y j => ∑ l, x (j, l) * u y l
  have h_dot_product_eq : ∀ p x, R p ⬝ᵥ x =
      tg p.1 * trace_zero_sl2_subalgebra p.1 * (g p.1 p.2.1 * V x p.1 p.2.2 - g p.1 p.2.2 * V x p.1 p.2.1) := by
    intro p x
    simp only [R, V, dotProduct, Fintype.sum_prod_type_right, sub_mul, Finset.sum_sub_distrib, ite_mul,
      zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp only [Finset.mul_sum, mul_sub, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  let x₀ : (Fin n × Fin r') → ℂ := fun q => twisted_section q.1 q.2
  have hx₀ : ∀ p, R p ⬝ᵥ x₀ = 0 := by
    intro p
    rw [h_dot_product_eq]
    obtain ⟨t, ht⟩ := hgs p.1 (hS.1 p.1.2)
    show tg p.1 * trace_zero_sl2_subalgebra p.1 * (g p.1 p.2.1 * H p.1 p.2.2 - g p.1 p.2.2 * H p.1 p.2.1) = 0
    rw [ht, ht]; ring
  have hrank : (Set.range R).finrank ℂ ≤ n * r' := by
    have := Submodule.finrank_le (Submodule.span ℂ (Set.range R))
    simpa [Set.finrank] using this
  have h_deformation := matrix_determinant_and_nullspace.null_space_span_bound_bounded_integral_element (S × Fin n × Fin n) (Fin n × Fin r') R (B + B) (n * r') (by linarith) h_witness_20 hrank x₀ hx₀
  obtain ⟨v, ⟨eval_eq_value, h_val_bound_5⟩, y₂, hy₂, j₂, h_v_ne_zero⟩ : ∃ v : (Fin n × Fin r') → ℂ, ((∀ p, R p ⬝ᵥ v = 0) ∧
      ∀ q, bounded_integral_element_conjecture_hypothesis_coercions (((n * r' : ℕ) : ℝ) * (B + B + ((n * r' : ℕ) : ℝ))) (v q)) ∧ ∃ y ∈ D.X, ∃ j, V v y j ≠ 0 := by
    by_contra hc
    push Not at hc
    let Z : Submodule ℂ ((Fin n × Fin r') → ℂ) :=
      { carrier := {x | ∀ y ∈ D.X, ∀ j, V x y j = 0}
        add_mem' := by
          intro a b ha hb y hy j
          have h1 : V a y j = 0 := ha y hy j
          have h2 : V b y j = 0 := hb y hy j
          show ∑ l, (a + b) (j, l) * u y l = 0
          simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
          exact (congrArg₂ (· + ·) h1 h2).trans (add_zero 0)
        zero_mem' := by
          intro y hy j
          show ∑ l, (0 : (Fin n × Fin r') → ℂ) (j, l) * u y l = 0
          simp
        smul_mem' := by
          intro c x hx y hy j
          have h1 : V x y j = 0 := hx y hy j
          show ∑ l, (c • x) (j, l) * u y l = 0
          simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
          rw [show ∑ l, x (j, l) * u y l = 0 from h1, mul_zero] }
    have h0 : x₀ ∈ Z := (Submodule.span_le (p := Z)).2 (fun v boolean_component_weight => show v ∈ Z from hc v boolean_component_weight) h_deformation
    obtain ⟨y₁, hy₁, _⟩ := hgne
    exact h_eval_bound_4 y₁ hy₁ (funext fun j => h0 y₁ hy₁ j)
  have h_set_eq : ∀ y ∈ S, ∀ i j, g y i * V v y j - g y j * V v y i = 0 := by
    intro y hy i j
    by_cases hg0 : g y = 0
    · rw [hg0]; simp
    · have h3 := eval_eq_value (⟨y, hy⟩, i, j)
      rw [h_dot_product_eq] at h3
      rcases mul_eq_zero.1 h3 with h4 | h4
      · exact absurd h4 (mul_ne_zero (h_divisibility_10 ⟨y, hy⟩ hg0) (h_comap_exists ⟨y, hy⟩))
      · exact h4
  have h_vg_ne_zero : ∀ j, D.symplectic_change_of_basis M k (V v · j) := fun j => smooth_dot_product hu (fun l => v (j, l))
  have h_mul_div_assoc : ∀ y ∈ D.X, ∀ i j, g y i * V v y j - g y j * V v y i = 0 := by
    intro y hy i j
    have hF : D.symplectic_change_of_basis M (k' + k) (fun y => g y i * V v y j - g y j * V v y i) :=
      smooth_sub_smoothness_elimination_density (smooth_mul_order_add (squared_polynomial_bound i) (h_vg_ne_zero j)) (smooth_mul_order_add (squared_polynomial_bound j) (h_vg_ne_zero i))
    exact hS.2 (k' + k) (by omega) _ hF (fun y hy => h_set_eq y hy i j) y hy
  obtain ⟨y₁, hy₁, hg₁⟩ := hgne
  obtain ⟨l₁, hl₁⟩ : ∃ l, g y₁ l ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hg₁ (funext hc)
  have hm : ∀ i j, ∀ y ∈ D.X, H y i * V v y j - H y j * V v y i = 0 := by
    intro i j
    let m : vec_2 D.n ℝ → ℂ := fun y => H y i * V v y j - H y j * V v y i
    have h_convolution_2 : ∀ y ∈ D.X, g y ≠ 0 → m y = 0 := by
      intro y hy hgy
      obtain ⟨t, ht⟩ := hgs y hy
      have height_of_finite_family_nonneg : t ≠ 0 := by
        rintro rfl
        exact hgy (funext fun i => by simp [ht])
      have h5 := h_mul_div_assoc y hy i j
      rw [ht i, ht j] at h5
      have reduction_coordinate_height_dichotomy : t * m y = 0 := by
        show t * (H y i * V v y j - H y j * V v y i) = 0
        linear_combination h5
      exact (mul_eq_zero.1 reduction_coordinate_height_dichotomy).resolve_left height_of_finite_family_nonneg
    have filter_eval_clear_denominator : ∀ y ∈ D.X, g y l₁ = (1 + m y) * g y l₁ := by
      intro y hy
      by_cases hgy : g y = 0
      · rw [hgy]; simp
      · rw [h_convolution_2 y hy hgy]; ring
    have h_log_height_bound_8 : D.smooth_decay_condition (fun y => 1 + m y) := differentiable_add D (constant_is_differentiable D 1)
      (differentiable_sub D (differentiable_mul D (h_log_norm_identity i).1.1 (h_vg_ne_zero j).1.1) (differentiable_mul D (h_log_norm_identity j).1.1 (h_vg_ne_zero i).1.1))
    rcases hE.hypothesis_assembly_result k' (g · l₁) (g · l₁) (fun y => 1 + m y) (squared_polynomial_bound l₁) (squared_polynomial_bound l₁) h_log_height_bound_8 filter_eval_clear_denominator with h0 | hc
    · exact absurd (h0 y₁ hy₁) hl₁
    · intro y hy
      have e1 : 1 + m y = 1 + m D.y₀ := hc y hy
      have e2 : 1 + m y₁ = 1 + m D.y₀ := hc y₁ hy₁
      have g_inverse_lipschitz : m y₁ = 0 := h_convolution_2 y₁ hy₁ hg₁
      show m y = 0
      linear_combination e1 - e2 + g_inverse_lipschitz
  obtain ⟨ψ, hψ, h_psi_alg_map⟩ := proportional_implies_scalar_multiple D H (V v) (fun j => (h_log_norm_identity j).1.1) (fun j => (h_vg_ne_zero j).1.1) h_eval_bound_4
    (fun y hy i j => by linear_combination hm i j y hy)
  have hH₂ : H y₂ j₂ ≠ 0 := fun h0 => h_v_ne_zero (by rw [h_psi_alg_map y₂ hy₂ j₂, h0, mul_zero])
  rcases hE.hypothesis_assembly_result k (V v · j₂) (H · j₂) ψ (h_vg_ne_zero j₂) (h_log_norm_identity j₂) hψ (fun y hy => h_psi_alg_map y hy j₂) with h0 | hc
  · exact absurd (h0 y₂ hy₂) hH₂
  · refine ⟨ψ D.y₀, fun j l => v (j, l), ?_, ?_, ?_⟩
    · intro h0
      apply h_v_ne_zero
      rw [h_psi_alg_map y₂ hy₂ j₂, hc y₂ hy₂, h0, zero_mul]
    · intro j l
      exact matrix_determinant_and_nullspace.mono (h_val_bound_5 (j, l)) (natural_number_bound_smoothness_elimination_density n₀ D.n (derivation_as_end D) Δ M k n r' B hB0 h_clearable_product (hde.trans h_clearable_product) h_negation_bound_5 hr')
    · intro y hy j
      rw [h_idempotent_11 j y hy, ← hc y hy]
      exact (h_psi_alg_map y hy j).symm
theorem existence_bound_A5_smoothness_elimination_density {normalized_valuation_ratio_diophantine_approximation_and_valuation : ℕ} (f_preserves_bound : fast_growing_bounds_algebraic.growth_param_conditions normalized_valuation_ratio_diophantine_approximation_and_valuation) (b : m_def_5) {n : ℕ} (_ : n ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation) : ∃ c ≤ fast_growing_bounds_algebraic.A 5 normalized_valuation_ratio_diophantine_approximation_and_valuation, fast_growing_bounds_algebraic.polynomial_growth_bound.extract_witness_from_existential_bounded_field_degree_framework (fun h : W.auxiliary_linear_relation => h n) c := ⟨_, by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound, explicit_witness_bound_from_existential b n⟩
theorem existence_bound_A37 {normalized_valuation_ratio_diophantine_approximation_and_valuation : ℕ} (f_preserves_bound : fast_growing_bounds_algebraic.growth_param_conditions normalized_valuation_ratio_diophantine_approximation_and_valuation) (b : m_def_5) (p : matrix_determinant_diophantine_approximation.compact_escape_bound) {n : ℕ} (h : n ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation) : ∃ c ≤ fast_growing_bounds_algebraic.A 37 normalized_valuation_ratio_diophantine_approximation_and_valuation, fast_growing_bounds_algebraic.polynomial_growth_bound.extract_witness_from_existential_bounded_field_degree_framework (fun h : W.lam_power_invariance_axioms => h n) c :=
  fast_growing_bounds_algebraic.polynomial_growth_bound.shifted_value (j := 32) (k := 5) (almost_complex_lattice_automorphic.smoothness_elimination_density.lifting_condition_integrality_embedding_bounded.lift_bound_A32 (fast_growing_bounds_algebraic.gl_scaling_invariance.tower_one_lower_bound f_preserves_bound) b p (fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer h) (existence_bound_A5_smoothness_elimination_density f_preserves_bound b h))
end almost_complex_lattice_automorphic.smoothness_elimination_density
