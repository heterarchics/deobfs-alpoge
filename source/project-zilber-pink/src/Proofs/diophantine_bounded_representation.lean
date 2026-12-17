import Proofs.matrix_factorization_diophantine
import Proofs.growth_bound_predicates_2
import Proofs.bounded_diophantine_approx
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.Sc]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.R
open Matrix Complex almost_complex_lattice_automorphic.L
open matrix_quadratic_form_bounds (triplet_structure matrix_over fin_g_coproduct symm_implies cast_to_complex tau_matrix extract_row_from_torus toR omega_is_good int_matrix_to_real_matrix_quadratic_form_bounds anti_commutes_with_J conjugate_tau period_domain_axiom_holds_matrix_quadratic_form_bounds helper_lemma)
open matrix_quadratic_form_bounds.torus_fourier_theta_series (real_cast_bound_at_level)
open W (bounded_integral_element_conjecture_hypothesis_coercions nonvanishing_up_to_scalar symplectic_structure over_morphism_component_properties integrality_conditions_main section_data irreducibility_and_nonzero denominators_bounded_by)
open matrix_entrywise_analytic_complex_structure_analytic_matrices (inner_product_of_Z_up proj_second_component integer_cast_bound_at_level)
open matrix_quadratic_form_bounds.gaussian_sum_period_domain.T (determinant_mul_lie_lattice_entry_bounds inverse_representative_determinant_product toR_jacobian_eq up)
open matrix_entrywise_analytic_complex_structure_analytic_matrices.P (zero_mem_V det_conjugation_identity_galois_analytic_approximation digit_weighted_with_piecewise_gamma E prod_X_sub_C)
open good_tuple_structure_polynomial_representation_and_determinant_solvers (special_theta_set)
open W (multiplicative_submultiplicative)
open almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.T (poly_eval_comp)
variable {D : data_bundle_almost_complex_lattice_automorphic} {g B : ℕ} {q : ℚ} {l : sq_matrix D.n ℚ} {r : Fin D.n → matrix_over g ℚ} {τ : vec_2 D.n ℝ → triplet_structure g} {x y v : vec_2 D.n ℝ} {ξ : vec_2 D.n ℂ}
  {σ : triplet_structure g} {T : ℝ} {B₀ : period_domain_seminorm_axiom_bundle D.L D.y₀}
section
variable (hB : matrix_factorization_of_submodule D.L D.y₀ D.y₀ B₀)
include hB
end
section
variable (h : transfer_structure_embedding_tower_proportionality D l r τ B q) (hB : matrix_factorization_of_submodule D.L D.y₀ D.y₀ B₀) {𝒥 : vec_2 D.n ℝ → ℂ} {p b : ℕ}
include h hB
end
section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
end
theorem matrix_inductive_bound_step (sp : hypothesis_dim12_skew_alg) (n : ℕ) : fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.root_system_parameters (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds n) (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.tower_10_pow_100 9) fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds fun (c : ℕ) => ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Q A : Matrix ι ι ℝ) (U : Set (Matrix ι ι ℤ))
    (P P' : Matrix ι ι ℤ) (T : ℝ), Fintype.card ι ≤ n → 2 ≤ T → P * P' = 1 → Q.PosDef → A ^ 3 = -A → A ∈ Submodule.span ℝ (int_matrix_to_real_matrix_quadratic_form_bounds '' U) →
    (∀ u ∈ U, (∀ i j, |((P' * u * P) i j : ℝ)| ≤ T) ∧ (∀ u' ∈ U, u * u' = u' * u) ∧ (int_matrix_to_real_matrix_quadratic_form_bounds u)ᵀ * Q = -(Q * int_matrix_to_real_matrix_quadratic_form_bounds u)) →
    theta_function_properties_trace_identities_and_valuation_bounds (T ^ c) P P' (I • real_cast_bound_at_level A) := by
  obtain ⟨c₀, sp⟩ := fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.bounded_choice_functional sp n
  refine ⟨3 * c₀ + 3, fun ι _ _ Q A U P P' T n1 t e hQ hA hs hU => ?_⟩
  obtain ⟨c, c1, sp⟩ := sp _ n1
  let ε := (Fintype.equivFin ι).symm
  have e' : int_matrix_to_real_matrix_quadratic_form_bounds P * int_matrix_to_real_matrix_quadratic_form_bounds P' = 1 := by rw [← determinant_mul_lie_lattice_entry_bounds, e]; exact Matrix.map_one _ Int.cast_zero Int.cast_one
  have k : ∀ u : Matrix ι ι ℤ, int_matrix_to_real_matrix_quadratic_form_bounds ((P' * u * P).submatrix ε ε) = (int_matrix_to_real_matrix_quadratic_form_bounds P' * int_matrix_to_real_matrix_quadratic_form_bounds u * int_matrix_to_real_matrix_quadratic_form_bounds P).submatrix ε ε := fun u => by
    rw [← determinant_mul_lie_lattice_entry_bounds, ← determinant_mul_lie_lattice_entry_bounds]; rfl
  have star_pair_index : ∀ {X Y : Matrix ι ι ℝ}, X = -Y → X.submatrix ε ε = -Y.submatrix ε ε := fun h => h ▸ rfl
  have T1 := (Nat.floor_le (zero_le_two.trans t)).trans_eq (pow_one T).symm
  obtain ⟨d, d0, d1, d2⟩ := sp (((int_matrix_to_real_matrix_quadratic_form_bounds P)ᴴ * Q * int_matrix_to_real_matrix_quadratic_form_bounds P).submatrix ε ε) ((int_matrix_to_real_matrix_quadratic_form_bounds P' * A * int_matrix_to_real_matrix_quadratic_form_bounds P).submatrix ε ε)
    ((fun u => (P' * u * P).submatrix ε ε) '' U) ⌊T⌋₊ ((hQ.conjTranspose_mul_mul_same (mulVec_injective_iff_isUnit.2
      (IsUnit.of_mul_eq_one _ e'))).submatrix ε.injective) (by
      rw [pow_three, submatrix_mul_equiv, submatrix_mul_equiv]
      refine star_pair_index ?_
      linear_combination (norm := noncomm_ring) int_matrix_to_real_matrix_quadratic_form_bounds P' * (hA + A * e' * A * int_matrix_to_real_matrix_quadratic_form_bounds P * int_matrix_to_real_matrix_quadratic_form_bounds P' * A + A * A * e' * A) * int_matrix_to_real_matrix_quadratic_form_bounds P)
    (Submodule.mem_comap (f := (reindexLinearEquiv ℝ ℝ ε.symm ε.symm).toLinearMap ∘ₗ LinearMap.mulRight ℝ (int_matrix_to_real_matrix_quadratic_form_bounds P) ∘ₗ
      LinearMap.mulLeft ℝ (int_matrix_to_real_matrix_quadratic_form_bounds P')).1 (Submodule.span_le.2 (by
        rintro _ ⟨u, m, rfl⟩
        exact Submodule.subset_span ⟨_, ⟨u, m, rfl⟩, k u⟩) hs)) (by
      rintro _ ⟨u, m, rfl⟩
      refine ⟨fun i j => ?_, ?_, ?_⟩
      · rw [Int.natCast_floor_eq_floor (zero_le_two.trans t), Int.le_floor, Int.cast_abs]
        exact (hU u m).1 _ _
      · rintro _ ⟨u', m', rfl⟩
        rw [submatrix_mul_equiv, submatrix_mul_equiv]
        congr 1
        linear_combination (norm := noncomm_ring) P' * ((hU u m).2.1 u' m' + u * e * u' - u' * e * u) * P
      · have e2 := congrArg transpose e'
        rw [transpose_mul, transpose_one] at e2
        rw [k, transpose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv, conjTranspose_eq_transpose_of_trivial, transpose_mul,
          transpose_mul]
        refine star_pair_index ?_
        linear_combination (norm := noncomm_ring) (int_matrix_to_real_matrix_quadratic_form_bounds P)ᵀ * ((hU u m).2.2 + (int_matrix_to_real_matrix_quadratic_form_bounds u)ᵀ * e2 * Q + Q * e' * int_matrix_to_real_matrix_quadratic_form_bounds u) * int_matrix_to_real_matrix_quadratic_form_bounds P)
  have matrix_left_inverse : ∀ i j, (complex_exponential_at_rational P' * I • real_cast_bound_at_level A * complex_exponential_at_rational P) i j = I * (int_matrix_to_real_matrix_quadratic_form_bounds P' * A * int_matrix_to_real_matrix_quadratic_form_bounds P).submatrix ε ε (ε.symm i) (ε.symm j) := fun i j => by
    rw [submatrix_apply, ε.apply_symm_apply, ε.apply_symm_apply, mul_smul_comm, smul_mul_assoc, ← matrix_quadratic_form_bounds.torus_fourier_theta_series.ofReal_conj_compatibility, ← matrix_quadratic_form_bounds.torus_fourier_theta_series.ofReal_conj_compatibility,
      ← map_mul, ← map_mul]
    rfl
  refine ⟨?_, d, d0, le_trans (by exact_mod_cast d1) ((up t (Nat.cast_nonneg _) T1 c).trans (computable_pred_nat_le_computable_function_closure_5 t (by omega))), fun i j => ?_⟩
  · convert ((integer_matrix_subring_membership _ P).mul (show holomorphic_function monotone_sub.toSubring _ from fun i j => (matrix_left_inverse i j).symm ▸ imaginary_parts_zero_implies_star_commute (d2 _ _).2)).mul (integer_matrix_subring_membership _ P') using 1
    rw [← mul_assoc, ← mul_assoc, mul_assoc _ (complex_exponential_at_rational P), ← map_mul, e, map_one, one_mul, mul_one]
  · rw [Matrix.smul_apply, matrix_left_inverse, pow_one]
    exact W.matrix_determinant_and_nullspace.mono (d2 _ _).1 ((mul_le_mul_of_nonneg_left ((Real.log_le_self (by positivity)).trans ((pow_one _).ge.trans
      (up t (Nat.cast_nonneg _) T1 1))) c.cast_nonneg).trans ((poly_eval_comp _ _ t).trans (computable_pred_nat_le_computable_function_closure_5 t (by omega))))
theorem diagonalization_iteration_step (gamma_existence_2 : fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.self_referential_property) (nu : metric_dominations_property) (combine_tori : polynomial_bound_property_matrix_determinant_diophantine_approximation_2) (scalar_mul_preserves_valuation : bounded_integer_orthogonality_property) (sp : hypothesis_dim12_skew_alg) : bounded_complexity_statement (term_lkhxgh := (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.tower_10_pow_100 14)) (Sₜ := fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.bound_predicate.top) fun c q D _ l r τ B => ∃ m V R, bounded_representation_data l r m V R ∧
    ∀ (Z : ℕ) (T : ℝ), (B + Z + 2) ^ c ≤ T → (2 ≤ T ∧ m ≤ T ∧ B + q ≤ T) ∧ ∀ y ∈ symplectic_structure D (over_morphism_component_properties l), multiplicative_submultiplicative D Z y → ∃ P δ, bounded_commutator_data D τ y T P δ ∧
      theta_function_properties_trace_identities_and_valuation_bounds T P.1 P⁻¹.1 (adjoin_matrix D.L (unit_conjugate y)) ∧ theta_function_properties_trace_identities_and_valuation_bounds T δ⁻¹.1 δ.1 (I • real_cast_bound_at_level (cast_to_complex (τ y))) := fun n g q => by
  obtain ⟨c, opaque_existence_theorem⟩ := opaque_existence_theorem gamma_existence_2 combine_tori n g q
  obtain ⟨c', tr⟩ := bounded_approximation_existence_diophantine_bounded_representation nu scalar_mul_preserves_valuation n
  obtain ⟨c₁, sp⟩ := matrix_inductive_bound_step sp (n + (g + g))
  obtain ⟨_, -, nu⟩ := nu n
  refine ⟨c * ((n + (c' + 1) * n + (c' + 2)) * c₁ + 1), fun D l r τ B n1 s1 matrix_right_inverse h => ?_⟩
  obtain ⟨m, V, R, z, opaque_existence_theorem⟩ := opaque_existence_theorem D l r τ B n1 s1 matrix_right_inverse h
  refine ⟨m, V, R, z, fun Z T' l' => ?_⟩
  obtain ⟨⟨t, t1, t2, sum_bounded_by_next_growth, opaque_implication_3⟩, opaque_existence_theorem⟩ := opaque_existence_theorem Z
  rw [pow_mul] at l'
  generalize ((B : ℝ) + Z + 2) ^ c = T at *
  have l1 := (le_self_pow₀ (one_le_two.trans t) (Nat.add_one_ne_zero _)).trans l'
  have choice_q_H_pi_bound := (pow_mul _ _ _).ge.trans ((computable_pred_nat_le_computable_function_closure_5 t (Nat.le_succ _)).trans l')
  have t' := t.trans (le_self_pow₀ (one_le_two.trans t) (n := n + (c' + 1) * n + (c' + 2)) (by omega))
  have monomial_to_poly : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {P P' : Matrix ι ι ℤ} {H}, theta_function_properties_trace_identities_and_valuation_bounds ((T ^ (n + (c' + 1) * n + (c' + 2))) ^ c₁) P P' H →
      theta_function_properties_trace_identities_and_valuation_bounds T' P P' H := fun ⟨a, d, bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ => ⟨a, d, bound_iterated, k_leq_R_bound.trans choice_q_H_pi_bound, fun i j => W.matrix_determinant_and_nullspace.mono (card_le_two_pow_T i j) (by rwa [pow_one, pow_one])⟩
  refine ⟨⟨t.trans l1, t2.trans l1, opaque_implication_3.trans l1⟩, fun y hy s => ?_⟩
  obtain ⟨P, δ, opaque_existence_theorem⟩ := opaque_existence_theorem y hy s.1
  obtain ⟨U, u⟩ := tr D g l r τ B q m V R y Z _ P n1 h z hy s t t1 t2 sum_bounded_by_next_growth opaque_existence_theorem.hP
  obtain ⟨U', u1, double_submodule_via_product⟩ := commutative_matrix_set_from_good_vectors h z hy u t t2 opaque_implication_3
  obtain ⟨delta_x_expansion_sum, -, delta_eq_difference, -⟩ := (period_domain_axiom_holds_matrix_quadratic_form_bounds g).1 _ (reindexed_product_function h hy)
  have cs := (nu D n1 y hy.1 y hy.1).2.2.2.2.2.2.2
  refine ⟨P, δ, opaque_existence_theorem.mono (by linarith) l1, ?_, monomial_to_poly (sp _ _ _ U' _ _ _ (by simp) t' (matrix_quadratic_form_bounds.gaussian_sum_period_domain.T.approx_mul_inv δ) delta_eq_difference
    (by rw [pow_three, delta_x_expansion_sum, mul_neg_one]) u1 fun A a => ⟨fun i j => ?_, (double_submodule_via_product A a).2.2.2, ?_⟩)⟩
  · rw [adjoin_matrix, ad_complex_lifts_real]
    refine monomial_to_poly (sp _ _ _ (ad D.L ℤ '' U) _ _ _ (by simp; omega) t' P.mul_inv (posDef_simultaneous_diagonalization_lie (X_mem_domain_of_L hy.1)) (X_mem_domain_of_L hy.1).1
      (Submodule.mem_comap (f := ad_linear_map_simultaneous_diagonalization_lie D.L ℝ).1 (Submodule.span_le.2 ?_ u.1)) ?_)
    · rintro _ ⟨a, m, rfl⟩
      exact Submodule.subset_span ⟨_, ⟨a, m, rfl⟩, (ad_cast_compat a).symm⟩
    rintro _ ⟨a, m, rfl⟩
    obtain ⟨-, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := u.2 a m
    refine ⟨fun i j => ?_, ?_, ?_⟩
    · rw [mul_assoc]
      refine (restrict_upper hy.1 (fun v w => (cs v w).2) t t1 (k := c' + 1) (fun i => (opaque_existence_theorem.hP i).trans (le_self_pow₀ (one_le_two.trans t)
        (by omega))) (w := ad D.L ℤ a *ᵥ P.1ᵀ j) ?_ i).trans (computable_pred_nat_le_computable_function_closure_5 t (by nlinarith))
      rw [matrix_mul_cast_commutes, show (ad D.L ℤ a).map _ = _ from (ad_cast_compat a).symm]
      exact (cs _ _).1.trans (product_bound_by_power_diophantine_bounded_representation t a3 ((opaque_existence_theorem.hP j).trans_eq (pow_one T).symm) (bounded_pairwise_distance hy.1 _))
    · rintro _ ⟨a', m', rfl⟩
      exact matrix_injective_from_charpoly (by rw [determinant_mul_lie_lattice_entry_bounds, determinant_mul_lie_lattice_entry_bounds, ← ad_cast_compat, ← ad_cast_compat, ← sub_eq_zero, ← ad_antisymmetry_lie_algebra_adjoint_properties, a_le_t_minus_invR_times_J_with_Q a' m', ad_zero_simultaneous_diagonalization_lie])
    · have := ad_antisymmetry_lie_algebra_adjoint_properties (L := D.L) y (int_to_real_matrix_map a)
      rw [a2, ad_zero_simultaneous_diagonalization_lie] at this
      rw [← ad_cast_compat, almost_complex_lattice_automorphic.L.neg_j_times_tau, left_mult_conjugation]
      linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) (2 : ℝ) • (transpose_relation D.L ℝ * (this * ad D.L ℝ y + ad D.L ℝ y * this)) -
        ad_transpose_anti_commute (L := D.L) (int_to_real_matrix_map a) * (1 + (2 : ℝ) • ad D.L ℝ y ^ 2)
  · have := opaque_existence_theorem.hA _ (double_submodule_via_product A a).1 i j
    rw [← determinant_mul_lie_lattice_entry_bounds, ← determinant_mul_lie_lattice_entry_bounds, trace_JAJA_eq_integer (reindexed_product_function h hy) (double_submodule_via_product A a).1 (double_submodule_via_product A a).2.1] at this
    exact abs_bound_from_square t (this.trans ((mul_le_mul_of_nonneg_left (double_submodule_via_product A a).2.2.1 (by linarith)).trans ((pow_succ' _ _).ge.trans (computable_pred_nat_le_computable_function_closure_5 t (by omega)))))
  · have : _ = _ := (double_submodule_via_product A a).1
    rw [matrix_quadratic_form_bounds.neg_j_times_tau]
    linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) -this * cast_to_complex (τ y) - J (Fin g) ℝ * (double_submodule_via_product A a).2.1
theorem bounded_element_existence_diophantine_bounded_representation (coefficient_true_branch : hypothesis_c_matrix_determinant_diophantine_approximation) (trace_norm_lt_one_implies_x_small : hypothesis_eigenvalue_fixed_point) : bounded_complexity_statement (term_lkhxgh := (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.tower_10_pow_100 33)) (Sₜ := fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.bound_predicate.top) fun c _ D _ l _ _ B => ∀ y ∈ symplectic_structure D (over_morphism_component_properties l), ∃ x ∈ symplectic_structure D (over_morphism_component_properties l), ∃ Z ≤ (B + 2) ^ c, multiplicative_submultiplicative D Z x :=
  fun n g q => by
  obtain ⟨c, coefficient_true_branch⟩ := coefficient_true_branch n
  obtain ⟨c', trace_norm_lt_one_implies_x_small⟩ := trace_norm_lt_one_implies_x_small n
  refine ⟨(2 * c + 3) * c', fun D l r τ B n1 s1 matrix_right_inverse h y hy => ?_⟩
  obtain ⟨y, hy, one_point_weighted_sum_probabilistic_independence_bounds, -⟩ := coefficient_true_branch D B n1 s1 matrix_right_inverse B l y h.inv.1 h.inv.2.2.1 hy
  obtain ⟨x, s, -, f⟩ := trace_norm_lt_one_implies_x_small D B n1 s1 matrix_right_inverse ((B + B + 2) ^ c + B) (fun _ => l) y (by positivity)
    (fun _ => ⟨h.inv.1, h.inv.2.2.1.imp fun _ k => ⟨k.1, k.2.1.trans (by omega), k.2.2⟩, hy.2⟩)
    ⟨one_point_weighted_sum_probabilistic_independence_bounds.1, fun a n => (one_point_weighted_sum_probabilistic_independence_bounds.2 a n).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) (bounded_pairwise_distance one_point_weighted_sum_probabilistic_independence_bounds.1 _))⟩
  refine ⟨x, ⟨s.1.1, f 0⟩, _, ?_, s⟩
  rw [pow_mul, pow_add, pow_mul]
  refine Nat.pow_le_pow_left ?_ _
  have := Nat.pow_le_pow_left (show B + B + 2 ≤ (B + 2) ^ 2 by nlinarith) c
  have := Nat.one_le_pow c ((B + 2) ^ 2) (by positivity)
  nlinarith [Nat.zero_le (B ^ 3 * ((B + 2) ^ 2) ^ c), Nat.zero_le (B ^ 2 * ((B + 2) ^ 2) ^ c)]
end almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.R
