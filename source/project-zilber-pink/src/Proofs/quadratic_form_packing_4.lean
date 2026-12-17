import Proofs.vanishing_bound_witnesses
import Proofs.quadratic_form_packing_3
import Proofs.rapid_growth_sequences

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace almost_complex_lattice_automorphic.schwarz_vanishing_approximation.Q
open Matrix Complex almost_complex_lattice_automorphic.Z.OpSubgroupStructure
open frobenius_lift_framework (is_clearable_by_scaling)
open W (integrality_conditions_main theta_functoriality irreducibility_and_nonzero structure_ambient_group_axioms bounded_integral_element_conjecture_hypothesis_coercions nonvanishing_up_to_scalar Le paired_relation_structure embedding_data_automorphic_transfer_framework definable_by_bounded_degree_polynomials refined_local_solution_data derivation_as_end)
open matrix_determinant_diophantine_approximation (exists_good_decomposition_basis_existence_decomposition)
open W.algebraic_closure_elimination (algebraic_closure_main_theorem)
open lie_adjugation_intertwining (compatible_embedding_structure valuation_log_growth)
open almost_complex_lattice_automorphic.smoothness_elimination_density.T
variable {D₀ D : data_bundle_almost_complex_lattice_automorphic} {S : zeta_measure_structure} {n c : ℕ} {r : data_bundle_almost_complex_lattice_automorphic → ℕ → ℕ} {z : ∀ D M, vec_2 D.n ℝ → Fin (r D M) → ℂ}
theorem existence_bounded_quadratic_form_packing_bounds_2 {normalized_valuation_ratio_diophantine_approximation_and_valuation : ℕ} (f_preserves_bound : fast_growing_bounds_algebraic.growth_param_conditions normalized_valuation_ratio_diophantine_approximation_and_valuation) (matrix_entry_bound_conjTranspose : group_action_analytic_solution.domain_topology_conditions) (s0 : irreducibility_and_nonzero D₀) (_ : c ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation) (kl : (transpose_relation D₀.L ℤ).det.natAbs ≤ fast_growing_bounds_algebraic.A 6 normalized_valuation_ratio_diophantine_approximation_and_valuation)
    (epsilon_M : fast_growing_bounds_algebraic.galois_descent_iterated_bounds.existence_of_nonzero_scaling_with_bound_galois_descent_iterated_bounds S D₀ ((fast_growing_bounds_algebraic.galois_descent_iterated_bounds.determinant_nat_abs D₀ + 5) ^ c) normalized_valuation_ratio_diophantine_approximation_and_valuation (z D₀ 3)) (h : fast_growing_bounds_algebraic.galois_descent_iterated_bounds.implication_via_conjunction_alt S D₀ (n + D₀.n) c r z) : ∃ c ≤ fast_growing_bounds_algebraic.A 30 normalized_valuation_ratio_diophantine_approximation_and_valuation, fast_growing_bounds_algebraic.galois_descent_iterated_bounds.eval_triple_from S D₀ n c := by
  replace h := fun D ι X a b c d => h D ι X 3 a b c three_pos dvd_rfl d
  obtain ⟨c₀, -⟩ := matrix_entry_bound_conjTranspose D₀
  have index_three := unit_matrix (D := D₀)
  obtain ⟨w₀, e0, z0, -⟩ := (h D₀ 1 _ s0 (by omega) index_three (by omega)).1
  obtain ⟨ρ, d₀, k, _, product_triple_homomorphism, d0, -, kappa_injective, t0, -⟩ := epsilon_M _ e0
  obtain ⟨b, _, hb⟩ : ∃ b ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation, (normalized_valuation_ratio_diophantine_approximation_and_valuation : ℝ) ≤ b := ⟨_, le_rfl, le_rfl⟩
  clear epsilon_M
  generalize (transpose_relation D₀.L ℤ).det.natAbs = a at index_three e0 kl
  have : w₀ ≤ fast_growing_bounds_algebraic.A 9 normalized_valuation_ratio_diophantine_approximation_and_valuation := (le_self_add.trans e0.pos.2.2.2.2).trans (by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound)
  have nat_poly_bound_growth_bound_predicates : ∀ (X : ℕ) (L : ℝ), 0 ≤ L → ((k + w₀ + b : ℕ) + 1) * ((X + (a + 3) : ℕ) + L + 2) ^ c ≤
      (X + L + 2) ^ (k + w₀ + b + (a + 3 + 1) * c) := fun X L l =>
    le_of_eq_of_le (by push_cast; ring) (pow_le_pow_bound (le_add_of_nonneg_left (by positivity)) (a + 3) _ c)
  have sum_of_coefficients : ∀ X : ℕ, (k + w₀ + b + 1) * (X + (a + 3) + 2) ^ c ≤ (X + 2) ^ (k + w₀ + b + (a + 3 + 1) * c) := fun X => by
    have := nat_poly_bound_growth_bound_predicates X 0 le_rfl
    rw [add_zero, add_zero] at this
    exact_mod_cast this
  refine ⟨k + w₀ + b + (a + 3 + 1) * c, by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound, fun D ι X s l quarter_min => ?_⟩
  obtain ⟨⟨w, e1, integer_matrix_one, ch⟩, h3⟩ := h D ι (X + (a + 3)) s (by omega) (monotone_pair_relation_in_Y quarter_min (by omega) (by omega)) (by omega)
  obtain ⟨w₁, w₂, p1, p2, lw, h3⟩ := h3 D₀ 1 3 s0 (monotone_pair_relation_in_Y index_three (by omega) (by omega)) three_pos dvd_rfl (by omega)
  refine ⟨_, w, _, transfer_monotone e1 ((Nat.le_mul_of_pos_left _ (by omega)).trans (sum_of_coefficients X)), integer_matrix_one, fun Ξ q => ?_, w₁ * k, w₂ * w₀,
    le_trans (by nlinarith [Nat.zero_le (w₁ * (w₀ + b + 1)), Nat.zero_le (w₂ * (k + b + 1))])
      ((Nat.mul_le_mul_left _ lw).trans (sum_of_coefficients X)), fun N α h_d_alpha dα triangular_action_conditions => ?_⟩
  · have p_adic_prime_nonzero : 0 ≤ Real.log (1 + Ξ.card) := Real.log_nonneg (le_add_of_nonneg_right (Nat.cast_nonneg _))
    exact (ch Ξ q).imp fun _ => .imp fun _ => .imp fun _ => .imp fun _ a => ⟨monotone_in_bound_schwarz_lemma_monotonicity_4 a.1 ((le_mul_of_one_le_left (by positivity)
      (le_add_of_nonneg_left (Nat.cast_nonneg _))).trans (nat_poly_bound_growth_bound_predicates X _ p_adic_prime_nonzero)), a.2⟩
  obtain ⟨d, d1, -, h3⟩ := h3 N triangular_action_conditions
  obtain ⟨j, hj, t1, t2⟩ := h3 α (monotone_pair_relation_in_Y h_d_alpha le_rfl (by omega)) dα
  have p_adic_prime_nonzero := Real.log_natCast_nonneg N
  refine ⟨⟨h_d_alpha.2.2.1, h_d_alpha.2.2.2.1⟩, mul_pos p1 kappa_injective, mul_pos p2 z0.1, by positivity,
    fun x => d₀ ^ w₂ * (ρ ^ w₂ * (d * j x ^ w₁)) ^ k, (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.analytic_on_chart_iff c₀).2 (((((((matrix_entrywise_analytic_complex_structure_analytic_matrices.P.analytic_on_chart_iff c₀).1 hj).pow w₁).const_mul
      d).const_mul _).pow k).const_mul _), fun x q => mul_ne_zero (pow_ne_zero _ d0)
        (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ product_triple_homomorphism) (mul_ne_zero d1 (pow_ne_zero _ fun e => ?_)))),
    fun i => monotonicity_in_bound (product_of_vanishing_sequences (t1 i) t0 kappa_injective z0.1) (le_trans ?_ (nat_poly_bound_growth_bound_predicates X _ p_adic_prime_nonzero)) fun x _ => ?_⟩
  · obtain ⟨i, n⟩ := Function.ne_iff.1 (implies_nonvanishing_schwarz_lemma_monotonicity e0 q)
    have := (le_pointwise_from_family (t2 i) q).2 (.refl ℂ)
    rw [e, zero_smul, show (RingEquiv.refl ℂ) ∘ (0 : Fin (r D 3) → ℂ) = 0 from rfl, norm_zero, zero_pow p1.ne', mul_zero] at this
    exact mul_ne_zero d1 (pow_ne_zero _ n) (norm_le_zero_iff.1 this)
  · have : (w₂ : ℝ) ≤ ((X + (a + 3) : ℕ) + Real.log N + 2) ^ c := le_trans (by exact_mod_cast le_add_self.trans lw)
      (pow_le_pow_left₀ (a := ((X + (a + 3) : ℕ) : ℝ) + 2) (by positivity) (by linarith) c)
    generalize (((X + (a + 3) : ℕ) : ℝ) + Real.log N + 2) ^ c = T at this
    push_cast
    linarith [mul_le_mul_of_nonneg_left hb w₂.cast_nonneg, mul_le_mul_of_nonneg_right this b.cast_nonneg,
      mul_nonneg (by positivity : (0 : ℝ) ≤ w₀ + 1) (w₂.cast_nonneg.trans this)]
  · simp only [Pi.smul_apply, smul_eq_mul]
    ring
theorem existence_bounded_quadratic_form_packing_bounds_3 {normalized_valuation_ratio_diophantine_approximation_and_valuation : ℕ} (f_preserves_bound : fast_growing_bounds_algebraic.growth_param_conditions normalized_valuation_ratio_diophantine_approximation_and_valuation) (matrix_entry_bound_conjTranspose : group_action_analytic_solution.domain_topology_conditions) (s0 : irreducibility_and_nonzero D) (_ : c ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation) (kl : (transpose_relation D.L ℤ).det.natAbs ≤ fast_growing_bounds_algebraic.A 6 normalized_valuation_ratio_diophantine_approximation_and_valuation)
    (epsilon_M : fast_growing_bounds_algebraic.galois_descent_iterated_bounds.existence_of_nonzero_scaling_with_bound_galois_descent_iterated_bounds S D ((fast_growing_bounds_algebraic.galois_descent_iterated_bounds.determinant_nat_abs D + 5) ^ c) normalized_valuation_ratio_diophantine_approximation_and_valuation (z D 3)) (h : fast_growing_bounds_algebraic.galois_descent_iterated_bounds.implication_via_conjunction_alt S D (n + D.n) c r z) : ∃ c ≤ fast_growing_bounds_algebraic.A 30 normalized_valuation_ratio_diophantine_approximation_and_valuation, fast_growing_bounds_algebraic.galois_descent_iterated_bounds.exists_decomposition_with_denominator_bound S D c := by
  obtain ⟨c₀, -⟩ := matrix_entry_bound_conjTranspose D
  have index_three := unit_matrix (D := D)
  obtain ⟨⟨w, e0, -⟩, h3⟩ := h D 1 _ 3 s0 (by omega) index_three three_pos dvd_rfl (by omega)
  obtain ⟨w₁, w₂, p1, p2, lw, h3⟩ := h3 D 1 3 s0 index_three three_pos dvd_rfl (by omega)
  obtain ⟨ρ, d₀, k, _, product_triple_homomorphism, d0, mk_derivative_from_leibniz, kappa_injective, t0⟩ := epsilon_M w e0
  obtain ⟨-, -, -, w_is_grade_zero, p_adic_prime_nonzero⟩ := e0.pos
  obtain ⟨ρ₁, e1⟩ := IsAlgClosed.exists_pow_nat_eq (ρ ^ w₂) p1
  have : w ≤ fast_growing_bounds_algebraic.A 9 normalized_valuation_ratio_diophantine_approximation_and_valuation := (le_self_add.trans p_adic_prime_nonzero).trans (by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound)
  have : w₁ ≤ fast_growing_bounds_algebraic.A 9 normalized_valuation_ratio_diophantine_approximation_and_valuation := (le_self_add.trans lw).trans (by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound)
  have : w₂ ≤ fast_growing_bounds_algebraic.A 9 normalized_valuation_ratio_diophantine_approximation_and_valuation := (le_add_self.trans lw).trans (by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound)
  have : normalized_valuation_ratio_diophantine_approximation_and_valuation ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation := le_rfl
  have kw := mul_pos kappa_injective w_is_grade_zero
  refine ⟨(k + w + (w * w₁ + k * w * w₂)) * ((w₁ + w₂ + (w + k * w)) * (w * normalized_valuation_ratio_diophantine_approximation_and_valuation + 1)) + (w + w * w₁ * k + k * w * w₂ * w) +
    ((transpose_relation D.L ℤ).det.natAbs + 3 + 1) * c, by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound, w, w * w₁ * k, k * w * w₂ * w, w_is_grade_zero, by positivity, by positivity,
    le_add_self.trans le_self_add, fun N triangular_action_conditions => ?_⟩
  obtain ⟨d, d1, diagonal_twist, h3⟩ := h3 N triangular_action_conditions
  have l1 := Real.log_natCast_nonneg N
  have f := pow_le_pow_bound (t := Real.log N + 2) (by linarith) ((transpose_relation D.L ℤ).det.natAbs + 3) ((k + w + (w * w₁ + k * w * w₂)) *
    ((w₁ + w₂ + (w + k * w)) * (w * normalized_valuation_ratio_diophantine_approximation_and_valuation + 1)) + (w + w * w₁ * k + k * w * w₂ * w)) c
  rw [add_assoc _ (Real.log N), add_comm _ (Real.log N + 2)] at diagonal_twist h3
  have u : 1 ≤ (Real.log N + 2 + ((transpose_relation D.L ℤ).det.natAbs + 3 : ℕ)) ^ c := one_le_pow₀ (le_add_of_le_of_nonneg (by linarith) (Nat.cast_nonneg _))
  generalize (Real.log N + 2 + ((transpose_relation D.L ℤ).det.natAbs + 3 : ℕ)) ^ c = T at f diagonal_twist h3 u
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = (w * normalized_valuation_ratio_diophantine_approximation_and_valuation + 1) * T := ⟨_, rfl⟩
  have w_of_EE_identity : (1 : ℝ) ≤ w := Nat.one_le_cast.2 w_is_grade_zero
  have pair_relation_def : (normalized_valuation_ratio_diophantine_approximation_and_valuation : ℝ) ≤ w * normalized_valuation_ratio_diophantine_approximation_and_valuation := le_mul_of_one_le_left normalized_valuation_ratio_diophantine_approximation_and_valuation.cast_nonneg w_of_EE_identity
  have germ_valuation_axioms : (w * normalized_valuation_ratio_diophantine_approximation_and_valuation : ℝ) ≤ B := hB ▸ (le_add_of_nonneg_right zero_le_one).trans (le_mul_of_one_le_right (by positivity) u)
  have etale_lifting : T ≤ B := hB ▸ le_mul_of_one_le_left (by linarith) (le_add_of_nonneg_left (by positivity))
  have e_base_sequence : 0 ≤ B := by linarith
  have general_block_matrix : (normalized_valuation_ratio_diophantine_approximation_and_valuation : ℝ) ≤ (w₁ + w₂ : ℕ) * B + (w + k * w : ℕ) * B := (pair_relation_def.trans germ_valuation_axioms).trans (le_add_of_nonneg_of_le (by positivity)
    (le_mul_of_one_le_left e_base_sequence (Nat.one_le_cast.2 (by omega))))
  have integer_matrix_one := W.matrix_determinant_and_nullspace.mono (W.matrix_determinant_and_nullspace.pow mk_derivative_from_leibniz w) germ_valuation_axioms
  have total_scale := W.matrix_determinant_and_nullspace.mono diagonal_twist etale_lifting
  have power_p_minus_one_in_closure := W.matrix_determinant_and_nullspace.mul (W.matrix_determinant_and_nullspace.pow integer_matrix_one (w₁ + w₂)) (W.matrix_determinant_and_nullspace.pow total_scale (w + k * w))
  have four_vector_interleave := W.matrix_determinant_and_nullspace.mono mk_derivative_from_leibniz general_block_matrix
  replace f := le_trans (a := (k + w : ℕ) * ((w₁ + w₂ : ℕ) * B + (w + k * w : ℕ) * B) + (w * w₁ + k * w * w₂ : ℕ) *
    ((w₁ + w₂ : ℕ) * B + (w + k * w : ℕ) * B)) (by
      rw [Nat.cast_add (_ * _) (w + _ + _), add_assoc, add_mul]
      exact le_add_of_le_of_nonneg (le_of_eq (by rw [hB]; push_cast; ring)) (by positivity)) f
  refine ⟨_, mul_ne_zero (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ d0)) (pow_ne_zero _ d1))) (pow_ne_zero _ d0),
    W.matrix_determinant_and_nullspace.mono (W.matrix_determinant_and_nullspace.mul (W.matrix_determinant_and_nullspace.pow power_p_minus_one_in_closure _) (W.matrix_determinant_and_nullspace.pow four_vector_interleave _)) f, fun α b dα => ?_⟩
  obtain ⟨j, hj, t⟩ := h3 α b dα
  have t1 : paired_relation_structure D.X B (d₀ ^ w) w (k * w) (fun y i => (S.C D).θ 3 (integrality_conditions_main α y) i ^ w) fun y => ρ • z D 3 (integrality_conditions_main α y) :=
    ⟨fun i => monotonicity_in_bound (pullback_preserves_quadratic_form_packing_bounds (algebraic_closure_main_theorem _ _ Unit _ _ 0 _ _ _ _ 0 w_is_grade_zero (t0.2 i)).2.2.1 b.2.2.2.1) germ_valuation_axioms fun _ _ => (mul_pow _ _ _).symm,
      fun i => monotonicity_in_bound (pullback_preserves_quadratic_form_packing_bounds (algebraic_closure_main_theorem _ _ Unit _ _ 0 _ _ _ _ 0 w_is_grade_zero (t0.1 i)).2.1 b.2.2.2.1) germ_valuation_axioms fun _ _ => by rw [mul_pow, pow_mul]⟩
  have t2 := bound_with_complex_scalar_family t1 (σ := fun y => (ρ₁ / ρ * j y) ^ k) (τ := fun y => ρ₁ / ρ * j y) fun _ => (pow_mul _ _ _).symm
  rw [show (fun y => (ρ₁ / ρ * j y) • ρ • z D 3 (integrality_conditions_main α y)) = fun y => ρ₁ • j y • z D 3 (integrality_conditions_main α y) from funext fun y => by
    rw [smul_smul, smul_smul, mul_right_comm, div_mul_cancel₀ _ product_triple_homomorphism]] at t2
  exact ⟨_, (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.analytic_on_chart_iff c₀).2 ((((matrix_entrywise_analytic_complex_structure_analytic_matrices.P.analytic_on_chart_iff c₀).1 hj).const_mul (ρ₁ / ρ)).pow k), bound_monotone_in_B_transfer_approximation (chain_analytic_bounds (chain_analytic_bounds t2
    (bound_with_complex_scalar_family (bound_monotone_in_B_transfer_approximation t etale_lifting) (σ := fun _ => ρ₁) (τ := fun _ => ρ) fun _ => e1) integer_matrix_one total_scale w_is_grade_zero kw p1 p2) (bound_monotone_in_B_transfer_approximation t0 general_block_matrix) power_p_minus_one_in_closure four_vector_interleave
      (mul_pos w_is_grade_zero p1) (mul_pos kw p2) kappa_injective w_is_grade_zero) f⟩
theorem implies_quadratic_form_packing_bounds (h : fast_growing_bounds_algebraic.galois_descent_iterated_bounds.exists_decomposition_with_denominator_bound S D c) : fast_growing_bounds_algebraic.galois_descent_iterated_bounds.eval_conj_from_valuation_extension_auxiliary_evaluations_2 S D (c + (0 + 1) * c) := fun y q η α N eta_pos p hm bounded_of_succ => by
  obtain ⟨e, w, w', e0, w_is_grade_zero, -, l, h⟩ := h
  obtain ⟨d, d0, -, h⟩ := h N bounded_of_succ.1
  have dα := rat_matrix_smul_denominator_divides bounded_of_succ.1 (membership_char_q_scaled.1 bounded_of_succ).2.2.1
  obtain ⟨j, -, t⟩ := h α (denominator_divisibility_gives (homomorphism_yields_map hm bounded_of_succ.2.1) bounded_of_succ.1 dα) dα
  have p_adic_prime_nonzero := Real.log_natCast_nonneg N
  obtain ⟨n0, s, s0, hs⟩ := bound_implies_pointwise_estimate t d0 w_is_grade_zero (by positivity) q p
  obtain ⟨τ, a⟩ := IsAlgClosed.exists_pow_nat_eq (s * j y) e0
  obtain ⟨i₀, n1⟩ := Function.ne_iff.1 n0
  refine ⟨(card_le_two_pow_T _).model.ne _ (hm.2 y q), τ, ne_zero_pow e0.ne' (a.trans_ne (mul_ne_zero s0 (left_ne_zero_of_mul n1))), fun i =>
    root_bound e0 (by positivity) ?_⟩
  rw [mul_pow, a, mul_assoc]
  refine W.matrix_determinant_and_nullspace.mono (hs i) (le_trans ?_ (pow_le_pow_bound (by linarith) 0 c c))
  rw [Nat.cast_zero, add_zero, add_one_mul, add_comm]
  exact add_le_add (mul_le_mul (Nat.cast_le.2 (by omega)) (le_trans (by linarith) (le_self_pow₀ (by linarith) (by omega))) eta_pos
    c.cast_nonneg) (pow_le_pow_left₀ (by linarith) (by linarith) c)
theorem _root_.fast_growing_bounds_algebraic.galois_descent_iterated_bounds.holds_quadratic_form_packing_bounds (matrix_entry_bound_conjTranspose : group_action_analytic_solution.domain_topology_conditions) (S : zeta_measure_structure) : fast_growing_bounds_algebraic.galois_descent_iterated_bounds.construction_condition S := by
  rintro D n normalized_valuation_ratio_diophantine_approximation_and_valuation ⟨_, _, _, _, _, _, _, _, ⟨⟨s0, -⟩, -⟩, -⟩ f_preserves_bound sz ⟨c, l, r, z, h, epsilon_M⟩
  have k := existence_bounded_quadratic_form_packing_bounds_3 f_preserves_bound matrix_entry_bound_conjTranspose s0 l (fast_growing_bounds_algebraic.gl_scaling_invariance.det_natAbs_bound_lie_algebra_determinant_bounds_3 f_preserves_bound sz) epsilon_M h
  exact ⟨existence_bounded_quadratic_form_packing_bounds_2 f_preserves_bound matrix_entry_bound_conjTranspose s0 l (fast_growing_bounds_algebraic.gl_scaling_invariance.det_natAbs_bound_lie_algebra_determinant_bounds_3 f_preserves_bound sz) epsilon_M h, k, k.elim fun c ⟨_, a⟩ => ⟨_, by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound, implies_quadratic_form_packing_bounds a⟩⟩
end almost_complex_lattice_automorphic.schwarz_vanishing_approximation.Q
