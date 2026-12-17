import Proofs.witt_vector_coefficient
import Proofs.derivation_taylor_expansion
import Proofs.weighted_homogeneity_operators
import Proofs.weighted_homogeneous_ideal_decomposition

noncomputable section
namespace multivariate_polynomial_homogeneous.heights_valuations_kahler
open MvPolynomial

section Helpers
variable {K : Type} [Field K]

private theorem rename_composition_lemma (Δ : MvPolynomial (Fin 2) K) :
    lift_to_power_ring K (rename ![(0 : Fin 3), 2] Δ) =
      rename (fun i => (![(0 : Fin 3), 2] i, (0 : Fin 2))) Δ := by
  change rename (fun j => (j, (0 : Fin 2))) (rename ![(0 : Fin 3), 2] Δ) = _
  rw [rename_rename]
  rfl

private theorem weighted_homogeneous_component_vanishes (p : ℕ) (Δ : MvPolynomial (Fin 2) K) :
    pderiv_difference_derivation p K (lift_to_power_ring K (rename ![(0 : Fin 3), 2] Δ)) = 0 := by
  classical
  refine derivation_eq_zero_of_forall_mem_vars fun v boolean_component_weight => ?_
  rw [rename_composition_lemma] at boolean_component_weight
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (vars_rename _ _ boolean_component_weight)
  fin_cases i <;> simp [partial_derivative_formula, pderiv_X]

private theorem homogeneous_maps_to_weighted_homogeneous (a p : ℕ) {Δ : MvPolynomial (Fin 2) K}
    {δ : ℕ} (hΔ : Δ.IsHomogeneous δ) :
    (lift_to_power_ring K (rename ![(0 : Fin 3), 2] Δ)).IsWeightedHomogeneous (combined_weight a p) δ := by
  classical
  rw [rename_composition_lemma]
  intro d hd
  obtain ⟨u, rfl, hu⟩ := coeff_rename_ne_zero _ _ _ hd
  rw [← hΔ hu, Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index (h := fun v c => c • combined_weight a p v)
      (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)]
  refine Finsupp.sum_congr fun i _ => ?_
  fin_cases i <;> simp [combined_weight, weight_vector_a_root_height_bound_homogenization]

end Helpers

private theorem binomial_weighted_lower_bound (p a M : ℕ) (ha : 1 ≤ a) :
    p * (expanded_degree_bound a (M + 1) + 1) ≤
      (degree_param_root_height_bound_homogenization p a (M + 1) + ceil_ratio_p_over_4N p (M + 1)) *
        eight_a_n_squared a (M + 1) := by
  have hk : p ≤ 4 * (M + 1) * ceil_ratio_p_over_4N p (M + 1) := by
    have h := Nat.lt_div_mul_add (a := p + 4 * (M + 1) - 1) (show 0 < 4 * (M + 1) by omega)
    rw [ceil_ratio_p_over_4N]
    generalize (p + 4 * (M + 1) - 1) / (4 * (M + 1)) = q at h ⊢
    generalize hs : q * (4 * (M + 1)) = s at h
    rw [mul_comm, hs]
    omega
  simp only [expanded_degree_bound, degree_param_root_height_bound_homogenization, eight_a_n_squared, Nat.add_sub_cancel]
  nlinarith [Nat.mul_le_mul_right (2 * a * (M + 1)) hk]

theorem weighted_homogeneous_ideal_membership_decomposition {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {a N δ : ℕ}
    {kronecker_delta_index period_matrix_col0 Q : mv_poly_fin3_fin2_root_height_bound_homogenization K} {Δ : MvPolynomial (Fin 2) K} (ha : 1 ≤ a) (hN : 1 ≤ N)
    (hg : pderiv_difference_derivation p K kronecker_delta_index ≠ 0) (hw1 : pderiv_difference_derivation p K period_matrix_col0 = -(kronecker_delta_index ^ (p - 1) * pderiv_difference_derivation p K kronecker_delta_index))
    (h_approx_bound_5 : (pderiv_difference_derivation p K kronecker_delta_index).IsWeightedHomogeneous (combined_weight a p) (a * (N - 1)))
    (special_eigenvector_prop : kronecker_delta_index.IsWeightedHomogeneous (combined_weight a p) (a * N))
    (h_special_eigenvector : period_matrix_col0.IsWeightedHomogeneous (combined_weight a p) (p * (a * N)))
    (hQ : Q.IsWeightedHomogeneous (combined_weight a p) (degree_param_root_height_bound_homogenization p a N))
    (hΔ : Δ.IsHomogeneous δ)
    (hmem : lift_to_power_ring K (MvPolynomial.rename ![(0 : Fin 3), 2] Δ) ^ p * Q ∈
      Ideal.span {MvPolynomial.X (0, 0) ^ (degree_param_root_height_bound_homogenization p a N + ceil_ratio_p_over_4N p N), kronecker_delta_index,
        period_matrix_col0}) :
    ∃ P A schwarz_lemma_monotonicity modular_form_fourier_parity : mv_poly_fin3_fin2_root_height_bound_homogenization K, P.IsWeightedHomogeneous (combined_weight a p) (p
      * expanded_degree_bound a N) ∧
      (∀ ξ : Fin 3 × Fin 2 → K, MvPolynomial.eval ξ kronecker_delta_index = 0 →
        MvPolynomial.eval ξ P = MvPolynomial.eval ξ (pderiv_difference_derivation p K kronecker_delta_index) ^ (2 * p) *
          MvPolynomial.eval ξ Q ^ eight_a_n_squared a N) ∧
      lift_to_power_ring K (MvPolynomial.rename ![(0 : Fin 3), 2] Δ) ^ (p * eight_a_n_squared a N) * P =
        A * MvPolynomial.X (0, 0) ^ (p * (expanded_degree_bound a N + 1)) + schwarz_lemma_monotonicity * kronecker_delta_index ^ p + modular_form_fourier_parity * period_matrix_col0 ∧
      A.IsWeightedHomogeneous (combined_weight a p)
        (p * (eight_a_n_squared a N * δ + expanded_degree_bound a N) - p * (expanded_degree_bound a N + 1)) ∧
      schwarz_lemma_monotonicity.IsWeightedHomogeneous (combined_weight a p)
        (p * (eight_a_n_squared a N * δ + expanded_degree_bound a N) - p * (a * N)) ∧
      modular_form_fourier_parity.IsWeightedHomogeneous (combined_weight a p)
        (p * (eight_a_n_squared a N * δ + expanded_degree_bound a N) - p * (a * N)) := by
  classical
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_le
  have hL : pderiv_difference_derivation p K (lift_to_power_ring K (rename ![(0 : Fin 3), 2] Δ) ^
      (p * eight_a_n_squared a (M + 1))) = 0 := by
    rw [Derivation.leibniz_pow, weighted_homogeneous_component_vanishes, smul_zero, smul_zero]
  have hX : ∀ k, pderiv_difference_derivation p K (X ((0 : Fin 3), (0 : Fin 2)) ^ k) = 0 := fun k => by
    simp [Derivation.leibniz_pow, partial_derivative_formula, pderiv_X]
  have sup_tangent_det_pos : (taylor_like_expansion p (pderiv_difference_derivation p K) (pderiv_difference_derivation p K kronecker_delta_index) kronecker_delta_index
      (Q ^ eight_a_n_squared a (M + 1))).IsWeightedHomogeneous (combined_weight a p)
        (p * expanded_degree_bound a (M + 1)) := by
    have h_weighted_hom : kronecker_delta_index.IsWeightedHomogeneous (fun v => (combined_weight a p v : ℤ))
        (((a * (M + 1 - 1) : ℕ) : ℤ) + a) := by
      convert (weighted_homogeneous_nat_to_int_cast _ _ _).2 special_eigenvector_prop using 1
      push_cast [Nat.add_sub_cancel]
      ring
    have h := composite_operator_weighted_degree hp a ((weighted_homogeneous_nat_to_int_cast _ _ _).2 h_approx_bound_5)
      h_weighted_hom ((weighted_homogeneous_nat_to_int_cast _ _ _).2 (hQ.pow (eight_a_n_squared a (M + 1))))
    rw [← weighted_homogeneous_nat_to_int_cast]
    convert h using 1
    simp only [expanded_degree_bound, degree_param_root_height_bound_homogenization, smul_eq_mul, Nat.add_sub_cancel]
    push_cast
    ring
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ ξ : Fin 3 × Fin 2 → K, eval ξ kronecker_delta_index = 0 →
      eval ξ (taylor_like_expansion p (pderiv_difference_derivation p K) (pderiv_difference_derivation p K kronecker_delta_index) kronecker_delta_index (Q ^ eight_a_n_squared a (M + 1))) =
        eval ξ (pderiv_difference_derivation p K kronecker_delta_index) ^ (2 * p) * eval ξ Q ^ eight_a_n_squared a (M + 1) := by
    intro ξ hξ
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1
      (operator_minus_power_in_ideal (pderiv_difference_derivation p K) p (pderiv_difference_derivation p K kronecker_delta_index) kronecker_delta_index (Q ^ eight_a_n_squared a (M + 1)))
    have h := congrArg (eval ξ) hr
    simp only [map_mul, map_sub, map_pow, hξ, mul_zero] at h
    exact sub_eq_zero.1 h.symm
  obtain ⟨α, z, hz, alpha_vanishes⟩ := Ideal.mem_span_insert.1 hmem
  have hdiff : (lift_to_power_ring K (rename ![(0 : Fin 3), 2] Δ) ^ p * Q) ^ eight_a_n_squared a (M + 1) -
      (α * X ((0 : Fin 3), (0 : Fin 2)) ^ (degree_param_root_height_bound_homogenization p a (M + 1) +
        ceil_ratio_p_over_4N p (M + 1))) ^ eight_a_n_squared a (M + 1) ∈ Ideal.span {kronecker_delta_index, period_matrix_col0} :=
    Ideal.mem_of_dvd _ (sub_dvd_pow_sub_pow _ _ _) (by rwa [alpha_vanishes, add_sub_cancel_left])
  obtain ⟨schwarz_lemma_monotonicity, modular_form_fourier_parity, hE⟩ := Ideal.mem_span_pair.1 hdiff
  have v_le_bound_expr : lift_to_power_ring K (rename ![(0 : Fin 3), 2] Δ) ^ (p * eight_a_n_squared a (M + 1)) *
      taylor_like_expansion p (pderiv_difference_derivation p K) (pderiv_difference_derivation p K kronecker_delta_index) kronecker_delta_index (Q ^ eight_a_n_squared a (M + 1)) =
      X ((0 : Fin 3), (0 : Fin 2)) ^ ((degree_param_root_height_bound_homogenization p a (M + 1) +
        ceil_ratio_p_over_4N p (M + 1)) * eight_a_n_squared a (M + 1)) *
          taylor_like_expansion p (pderiv_difference_derivation p K) (pderiv_difference_derivation p K kronecker_delta_index) kronecker_delta_index (α ^ eight_a_n_squared a (M + 1)) +
        (taylor_like_expansion p (pderiv_difference_derivation p K) (pderiv_difference_derivation p K kronecker_delta_index) kronecker_delta_index (kronecker_delta_index * schwarz_lemma_monotonicity) +
          taylor_like_expansion p (pderiv_difference_derivation p K) (pderiv_difference_derivation p K kronecker_delta_index) kronecker_delta_index (period_matrix_col0 * modular_form_fourier_parity)) := by
    rw [← operator_mul_scalar_linearity _ _ _ _ hL, ← operator_mul_scalar_linearity _ _ _ _ (hX _),
      ← operator_additivity, ← operator_additivity]
    congr 1
    rw [pow_mul, pow_mul, ← mul_pow, ← mul_pow]
    linear_combination -hE
  set I := Ideal.span (Set.range
    ![X ((0 : Fin 3), (0 : Fin 2)) ^ (p * (expanded_degree_bound a (M + 1) + 1)), kronecker_delta_index ^ p, period_matrix_col0])
  have h0 : X ((0 : Fin 3), (0 : Fin 2)) ^ (p * (expanded_degree_bound a (M + 1) + 1)) ∈ I :=
    Ideal.subset_span ⟨0, rfl⟩
  have h1 : Ideal.span {kronecker_delta_index ^ p, period_matrix_col0} ≤ I :=
    Ideal.span_le.2 (Set.insert_subset_iff.2 ⟨Ideal.subset_span ⟨1, rfl⟩,
      Set.singleton_subset_iff.2 (Ideal.subset_span ⟨2, rfl⟩)⟩)
  have h_mem_iff_mul_eq_zero : lift_to_power_ring K (rename ![(0 : Fin 3), 2] Δ) ^ (p * eight_a_n_squared a (M + 1)) *
      taylor_like_expansion p (pderiv_difference_derivation p K) (pderiv_difference_derivation p K kronecker_delta_index) kronecker_delta_index (Q ^ eight_a_n_squared a (M + 1)) ∈ I := by
    rw [v_le_bound_expr]
    refine add_mem (Ideal.mul_mem_right _ _ (Ideal.mem_of_dvd _ (pow_dvd_pow _
      (binomial_weighted_lower_bound p a M ha)) h0)) (add_mem ?_ (h1 ?_))
    · exact h1 (Ideal.span_mono (Set.singleton_subset_iff.2 (Set.mem_insert _ _))
        (operator_product_in_ideal_power _ p _ kronecker_delta_index schwarz_lemma_monotonicity rfl))
    · exact operator_product_in_mixed_ideal _ p _ kronecker_delta_index period_matrix_col0 modular_form_fourier_parity hw1
  have h_subspace_bound : ∀ i, (![X ((0 : Fin 3), (0 : Fin 2)) ^ (p * (expanded_degree_bound a (M + 1) + 1)),
      kronecker_delta_index ^ p, period_matrix_col0] i).IsWeightedHomogeneous (combined_weight a p)
        (![p * (expanded_degree_bound a (M + 1) + 1), p * (a * (M + 1)), p * (a * (M + 1))] i) := by
    intro i
    fin_cases i
    · simpa [combined_weight, weight_vector_a_root_height_bound_homogenization] using
        (isWeightedHomogeneous_X K (combined_weight a p) ((0 : Fin 3), (0 : Fin 2))).pow
          (p * (expanded_degree_bound a (M + 1) + 1))
    · simpa using special_eigenvector_prop.pow p
    · exact h_special_eigenvector
  have hLP := ((homogeneous_maps_to_weighted_homogeneous a p hΔ).pow
    (p * eight_a_n_squared a (M + 1))).mul sup_tangent_det_pos
  rw [smul_eq_mul, mul_assoc, ← mul_add] at hLP
  obtain ⟨c, hc, h_aeval_eq_submodule⟩ := homogeneous_ideal_membership_decomposition_multivariate_polynomial_homogeneous _ _ _ h_subspace_bound hLP h_mem_iff_mul_eq_zero
  refine ⟨_, c 0, c 1, c 2, sup_tangent_det_pos, homogeneous_form_eval_diophantine_approximation_main_2, ?_, (h_aeval_eq_submodule 0).1, (h_aeval_eq_submodule 1).1, (h_aeval_eq_submodule 2).1⟩
  rw [hc, Fin.sum_univ_three]
  rfl

end multivariate_polynomial_homogeneous.heights_valuations_kahler
