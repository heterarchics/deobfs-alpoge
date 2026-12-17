import Proofs.poly_mod_reduction
import Proofs.polynomial_height_bound
import Proofs.witt_weighted_homogeneity
import Proofs.poly_derivative_coefficients
import Proofs.witt_vector_derivatives
import Proofs.weighted_homogeneous_rename
import Proofs.witt_vector_valuation_bound
import Proofs.valuation_submodule_homogenization

noncomputable section
namespace multivariate_polynomial_homogeneous.heights_valuations_kahler
open Polynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2)

private theorem ball_monotone_inclusion {p : ℕ} {K : Type} [CommRing K] {ω : Fin 5 → ℝ} {x y : ℝ} (h : x ≤ y) :
    weight_le_submodule_graded_ideal_witt_constructions_2 p constant_two_weight K ω x ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p constant_two_weight K ω y :=
  MvPolynomial.restrictSupport_mono K fun _ hu => le_trans hu h

private theorem combinatorial_degree_lower_bound {a N : ℕ} (ha : 1 ≤ a) (hN : 2 ≤ N) :
    2 * eight_a_n_squared a N * (a * N * (N - 1)) + 3 * expanded_degree_bound a N + 2 +
        (eight_a_n_squared a N * (a * N * (N - 1)) + expanded_degree_bound a N) ≤
      final_degree_threshold a N := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  simp only [final_degree_threshold, expanded_degree_bound, eight_a_n_squared, Nat.add_sub_cancel]
  have h1 : a * (M + 1) ^ 2 ≤ a ^ 2 * (M + 1) ^ 4 := by
    calc a * (M + 1) ^ 2 ≤ (a * (M + 1) ^ 2) * (a * (M + 1) ^ 2) :=
          Nat.le_mul_of_pos_right _ (by positivity)
      _ = a ^ 2 * (M + 1) ^ 4 := by ring
  nlinarith [Nat.mul_le_mul_left a (show M ≤ (M + 1) ^ 2 by nlinarith)]

private theorem mv_rename_aeval_identity {K : Type} [CommRing K]
    (f : MvPolynomial (Fin 2) K) :
    mv_rename_algebra_map K (lift_to_power_ring K (MvPolynomial.rename ![(0 : Fin 3), 2] f)) =
      MvPolynomial.aeval
        ![MvPolynomial.X (pair_index_construction_root_height_bound_homogenization 0 0), MvPolynomial.X (pair_index_construction_root_height_bound_homogenization 2 0)] f := by
  have h : (mv_rename_algebra_map K).comp ((lift_to_power_ring K).comp (MvPolynomial.rename ![(0 : Fin 3), 2])) =
      MvPolynomial.aeval
        ![MvPolynomial.X (pair_index_construction_root_height_bound_homogenization 0 0), MvPolynomial.X (pair_index_construction_root_height_bound_homogenization 2 0)] := by
    refine MvPolynomial.algHom_ext fun i => ?_
    fin_cases i <;> simp [mv_rename_algebra_map, lift_to_power_ring, fin3_to_fin5_embedding]
  exact DFunLike.congr_fun h f

theorem main_conjecture_implies_p_adic_condition (h : main_conjecture_statement_root_height_bound_homogenization) : p_adic_auxiliary_condition := by
  intro a N p _ hp G m0 ζ α β lam hG hD height_zero_one_bound hΔ hx hm hrel
  have ha : 1 ≤ a := hD.one_le
  have hN : 2 ≤ N := hD.two_le
  have h12 : 12 * a * N ^ 2 < p := by
    refine lt_of_le_of_lt ?_ hp
    simp only [final_degree_threshold, expanded_degree_bound, eight_a_n_squared]
    nlinarith [Nat.zero_le (a * N ^ 2 * (a * N)), Nat.zero_le (a * (N - 1)),
      Nat.zero_le (a ^ 2 * N ^ 4)]
  set grothendieck_group := G.map (MvPolynomial.map (witt_constant_coeff_ring_hom (p := p) (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)))
  set Δ := bounded_height_framework.D.project_x grothendieck_group (derivative grothendieck_group)
  set ξ := witt_vector_coeff_extraction_root_height_bound_homogenization ζ
  have hw := specialization_weighted_homogeneous hG
  obtain ⟨C0, valuation_compat_2, hc0, hc1, h_bound_22⟩ := witt_frobenius_coefficient_decomposition (p := p) (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) hw
  have hL : main_hypothesis_structure_root_height_bound_homogenization p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) a N G C0 := ⟨hG, ⟨α, β, lam, hD⟩, height_zero_one_bound, valuation_compat_2, hc1, h_bound_22⟩
  obtain ⟨b, hA⟩ := witt_vector_to_polynomial_lift hL
  have h_is_homogeneous : Δ.IsHomogeneous (a * N * (N - 1)) := by
    have := resultant_homogeneous hD.monic_homog_deg_cond
      (derivative_coeff_weighted_homogeneous hD.monic_homog_deg_cond)
      (fun _ hi => derivative_coeff_vanishes_high_degree hD.monic_homog_deg_cond hi)
    rwa [show N * (a * (N - 1)) = a * N * (N - 1) by ring] at this
  have hW : witt_coefficient_extraction_root_height_bound_homogenization p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) G 0 = lift_to_power_ring (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (eval_G_at_X1 grothendieck_group) := by
    rw [witt_coefficient_extraction_root_height_bound_homogenization, hc0, map_commutes_root_height_bound_homogenization]
  have h_w_nonneg : MvPolynomial.eval ξ (lift_to_power_ring (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (eval_G_at_X1 grothendieck_group)) = 0 := by
    rw [← hW]; exact eval_vanishing_preservation G m0 ζ (hrel 0) 0 (by norm_num)
  have implies_sum_bounds := eval_vanishing_preservation G m0 ζ (hrel 0) 1 (by norm_num)
  have hx' : ξ (0, 0) ≠ 0 := hx
  have delta_ne_zero_3 : MvPolynomial.eval ![ξ (0, 0), ξ (2, 0)] Δ ≠ 0 := hΔ
  obtain ⟨h_witness_33, h_approx_bound_5, special_eigenvector_prop, h_special_eigenvector, existence_special_eigenvector⟩ := main_frobenius_congruence hL hw hA h_is_homogeneous ξ
  obtain ⟨hat, special_eigenvector, hg⟩ := existence_special_eigenvector h_w_nonneg hx' delta_ne_zero_3
  obtain ⟨q, qs, vanishing_of_t_entries, R, R', h_mem_3, local_smoothness, kernel_nonzero⟩ := main_existence_theorem_root_height_bound_homogenization hA h12 hat special_eigenvector
    (t1 := MvPolynomial.eval ξ (cross_difference_poly p) / ξ (0, 0) ^ (2 * p))
  have cost_structure_3 : degree_bound_pair p a N 0 R R' :=
    ⟨local_smoothness.1.mono (by omega), local_smoothness.2.mono (by omega)⟩
  obtain ⟨q', h_q_exists_5, h_q_prime, reduction_coord_bound, hq', h_dichotomy, h_coord_height_3⟩ := auxiliary_polynomial_construction_root_height_bound_homogenization hA h12 h_mem_3 cost_structure_3
  obtain ⟨log_height_bound_2, h_comap_iff, probabilistic_bound⟩ :=
    h p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) a N G C0 b hL h12 hA q' h_q_exists_5 h_q_prime R R' reduction_coord_bound local_smoothness hq' h_dichotomy h_coord_height_3
  have h_q_ne_bot := probabilistic_bound ξ h_w_nonneg implies_sum_bounds hx' delta_ne_zero_3 kernel_nonzero
  have hg0 : pderiv_difference_derivation p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (lift_to_power_ring (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (eval_G_at_X1 grothendieck_group)) ≠ 0 := by
    intro h0; apply hg; rw [h0, map_zero]
  obtain ⟨P, A, schwarz_lemma_monotonicity, modular_form_fourier_parity, h_nonvanishing_3, h_parity_cond, h_poly_decomp, h_submodule_le, h_schwarz_bound, h_bound_44⟩ :=
    weighted_homogeneous_ideal_membership_decomposition ha (by omega) hg0 h_witness_33 h_approx_bound_5 special_eigenvector_prop h_special_eigenvector log_height_bound_2 h_is_homogeneous h_comap_iff
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have total_coeff_degree_inst := weighted_homogeneous_in_two_witt_subspaces ha h_nonvanishing_3
  rw [Nat.cast_mul, mul_div_cancel_left₀ _ hp0.ne'] at total_coeff_degree_inst
  have h_product_bound : ∀ (e : ℕ) (E : mv_poly_fin3_fin2_root_height_bound_homogenization (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)), E.IsWeightedHomogeneous (combined_weight a p) e →
      e ≤ p * (eight_a_n_squared a N * (a * N * (N - 1)) + expanded_degree_bound a N) →
      mv_rename_algebra_map (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) E ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p constant_two_weight (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1
        ((eight_a_n_squared a N * (a * N * (N - 1)) + expanded_degree_bound a N : ℕ) : ℝ) := by
    intro e E hE he
    refine ball_monotone_inclusion ?_ (weighted_homogeneous_in_two_witt_subspaces ha hE).2
    rw [div_le_iff₀ hp0, mul_comm]
    exact_mod_cast he
  have heq := congrArg (mv_rename_algebra_map (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) h_poly_decomp
  simp only [map_mul, map_pow, map_add] at heq
  rw [mv_rename_aeval_identity, ← hW, coeff_extraction_formula_root_height_bound_homogenization G m0,
    coeff_extraction_formula_root_height_bound_homogenization G m0, pow_mul (mv_rename_algebra_map (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (MvPolynomial.X (0, 0))),
    ← frobenius_on_variable_zero] at heq
  have h_witt_vector_prop_3 := main_membership_result_root_height_bound_homogenization hm (zeroth_coeff_of G m0) h_is_homogeneous height_zero_one_bound
    total_coeff_degree_inst.2 (h_product_bound _ A h_submodule_le (Nat.sub_le _ _)) (h_product_bound _ schwarz_lemma_monotonicity h_schwarz_bound (Nat.sub_le _ _))
    (h_product_bound _ modular_form_fourier_parity h_bound_44 (Nat.sub_le _ _)) heq (k := final_degree_threshold a N)
    (by unfold final_degree_threshold; omega) (combinatorial_degree_lower_bound ha hN)
  refine ⟨mv_rename_algebra_map (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) P, ball_monotone_inclusion ?_ total_coeff_degree_inst.2, total_coeff_degree_inst.1, h_witt_vector_prop_3, ?_⟩
  · exact_mod_cast (by unfold final_degree_threshold; omega : expanded_degree_bound a N ≤ _)
  · rw [ev_equals_mvPolynomial_eval, h_parity_cond _ h_w_nonneg]
    exact mul_ne_zero (pow_ne_zero _ hg) (pow_ne_zero _ h_q_ne_bot)

end multivariate_polynomial_homogeneous.heights_valuations_kahler
