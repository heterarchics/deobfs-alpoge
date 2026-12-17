import Proofs.weighted_homogeneous_rename
import Proofs.witt_vector_norm_filtration
import Proofs.witt_polynomial_weight
import Proofs.frobenius_rename_vanishing
import Proofs.polynomial_norm_bounds
import Proofs.graded_polynomial_condition

noncomputable section
namespace bounded_height_framework.D
open Polynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2)

theorem degree_bound_inequality_root_height_bounds_3 {a N : ℕ} (ha : 1 ≤ a) (hN : 2 ≤ N) :
    2 * spectral_decomposition_core a N * (a * N * (N - 1)) + 3 * bound_intermediate a N + 2 + (spectral_decomposition_core a N * (a * N * (N - 1)) + bound_intermediate a N) ≤ bound_upper_root_height_bounds_3 a N := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have hM : 1 ≤ M := by omega
  simp only [spectral_decomposition_core, bound_intermediate, bound_upper_root_height_bounds_3, Nat.add_sub_cancel]
  have h1 : a * (M + 1) ^ 2 ≤ a ^ 2 * (M + 1) ^ 4 := by
    have : 1 ≤ a * (M + 1) ^ 2 := Nat.one_le_iff_ne_zero.2 (by positivity)
    calc a * (M + 1) ^ 2 ≤ (a * (M + 1) ^ 2) * (a * (M + 1) ^ 2) := Nat.le_mul_of_pos_right _ this
      _ = a ^ 2 * (M + 1) ^ 4 := by ring
  have h2 : a * M ≤ a ^ 2 * (M + 1) ^ 4 := by
    calc a * M ≤ a * (M + 1) ^ 2 := Nat.mul_le_mul_left _ (by nlinarith)
      _ ≤ _ := h1
  nlinarith [h1, h2]

theorem rename_aeval_commute {K : Type} [CommRing K] (f : MvPolynomial (Fin 2) K) :
    rename_to_witt_poly K (rename_to_fin3_fin2_root_height_bounds_3 K (MvPolynomial.rename ![(0 : Fin 3), 2] f)) =
      MvPolynomial.aeval ![MvPolynomial.X (index_pair_to_var 0 0), MvPolynomial.X (index_pair_to_var 2 0)] f := by
  have h : (rename_to_witt_poly K).comp ((rename_to_fin3_fin2_root_height_bounds_3 K).comp (MvPolynomial.rename ![(0 : Fin 3), 2])) =
      MvPolynomial.aeval ![MvPolynomial.X (index_pair_to_var 0 0), MvPolynomial.X (index_pair_to_var 2 0)] := by
    refine MvPolynomial.algHom_ext fun i => ?_
    fin_cases i <;> simp [rename_to_witt_poly, rename_to_fin3_fin2_root_height_bounds_3, fin_three_to_fin_five_embedding]
  exact DFunLike.congr_fun h f

theorem homogeneous_resultant_main (hW : witt_polynomial_properties) (hP : ideal_membership_decomposition_root_height_bounds_3) (hF : submodule_membership_from_decomposition_root_height_bounds_3_2)
    (hR : ∀ (K : Type) [Field K] (a N w : ℕ) (G H : (analytic_growth_bounds K)[X]), quotient_etale_pderiv_vanishing a N G →
      (∀ i, (H.coeff i).IsHomogeneous (w - a * i)) → (∀ i, w < a * i → H.coeff i = 0) →
      (residue_map_abbrev G H).IsHomogeneous (N * w)) : main_hypothesis_conjunction_root_height_bounds_3 := by
  intro h0 _ _ _ _ _ h5 reduction_coordinate_height_dichotomy h7 z_sub_x_ne_zero h_sub_ne_zero eval_sum_result_2 h_extra_hyp_3 hd_one_one h_last_hyp_3 a N p _ hp G m0 ζ α β lam hG hD height_zero_one_bound hΔ hx hm hrel
  have ha : 1 ≤ a := hD.a1
  have hN : 2 ≤ N := hD.N2
  have h12 : 12 * a * N ^ 2 < p := by
    refine lt_of_le_of_lt ?_ hp
    unfold bound_upper_root_height_bounds_3 bound_intermediate spectral_decomposition_core
    nlinarith [Nat.zero_le (a * N ^ 2 * (a * N)), Nat.zero_le (a * (N - 1)), Nat.zero_le (a ^ 2 * N ^ 4)]
  obtain ⟨hhom, logHeight_nat_bound, h_next_component, homogeneous_eval, homogeneous_form_eval_diophantine_approximation_main_2, house_zero_eq_zero_house_function_and_theta_polynomials, total_coeff_degree, scaled_eval_bound_2⟩ := hW p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) a N G m0 ζ hG
  obtain ⟨C0, valuation_compat_4, hc0, hc1, h_bound_44⟩ := h7 p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) a (a * N) (eval_substitute_x1 G) hhom
  have h_inj_result : Lift p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) a N G C0 := ⟨hG, ⟨α, β, lam, hD⟩, height_zero_one_bound, valuation_compat_4, hc1, h_bound_44⟩
  obtain ⟨b, h_periodic_affine⟩ := z_sub_x_ne_zero p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) a N G C0 h_inj_result
  have h_is_homogeneous_3 : (residue_map_abbrev (G.map (MvPolynomial.map witt_vector_constant_coeff)) (derivative (G.map (MvPolynomial.map witt_vector_constant_coeff)))).IsHomogeneous
      (a * N * (N - 1)) := by
    have h := hR (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) a N (a * (N - 1)) _ _ hD.form (derivative_coeff_homogeneous_degree_root_height_bounds_3_3 hD.form)
      (derivative_coeff_vanishes hD.form)
    rwa [show N * (a * (N - 1)) = a * N * (N - 1) by ring] at h
  have h_w_nonneg : MvPolynomial.eval (witt_coeff_extraction_root_height_bounds_3 ζ) (rename_to_fin3_fin2_root_height_bounds_3 (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (eval_substitute_x1 (G.map (MvPolynomial.map witt_vector_constant_coeff)))) = 0 := by
    have h := house_zero_eq_zero_house_function_and_theta_polynomials (hrel 0) 0 (by norm_num)
    unfold coeff_of_eval2_result at h
    rwa [hc0, logHeight_nat_bound] at h
  have implies_sum_bounds := house_zero_eq_zero_house_function_and_theta_polynomials (hrel 0) 1 (by norm_num)
  have hx' : witt_coeff_extraction_root_height_bounds_3 ζ (0, 0) ≠ 0 := hx
  have delta_ne_zero_4 : MvPolynomial.eval ![witt_coeff_extraction_root_height_bounds_3 ζ (0, 0), witt_coeff_extraction_root_height_bounds_3 ζ (2, 0)]
      (residue_map_abbrev (G.map (MvPolynomial.map witt_vector_constant_coeff)) (derivative (G.map (MvPolynomial.map witt_vector_constant_coeff)))) ≠ 0 := hΔ
  obtain ⟨h_witness_125, h_approx_bound_14, special_eigenvector_prop, h_special_eigenvector_2, existence_special_eigenvector⟩ := mv_poly_rename_to_fin p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) a N G C0 b (witt_coeff_extraction_root_height_bounds_3 ζ) h_inj_result hhom h_periodic_affine h_is_homogeneous_3
  obtain ⟨hat, special_eigenvector, hg⟩ := existence_special_eigenvector h_w_nonneg hx' delta_ne_zero_4
  obtain ⟨q, qs, vanishing_of_t_entries, R, R', h_mem_5, local_smoothness_2, kernel_nonzero⟩ := h5 (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p a N _ b _ _ h_periodic_affine h12 _ _
    (MvPolynomial.eval (witt_coeff_extraction_root_height_bounds_3 ζ) (analytic_diophantine_approximation p) / witt_coeff_extraction_root_height_bounds_3 ζ (0, 0) ^ (2 * p)) hat special_eigenvector
  have cost_structure : bounded_val_structure p a N 0 R R' :=
    ⟨(h0 (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) a).2.2.1 _ _ _ (by omega) local_smoothness_2.1, (h0 (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) a).2.2.1 _ _ _ (by omega) local_smoothness_2.2⟩
  obtain ⟨q', h_q_exists_11, h_q_prime_3, reduction_coord_bound, hq', h_dichotomy, h_coord_height⟩ := reduction_coordinate_height_dichotomy (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p a N _ b _ _ h_periodic_affine h12 q qs vanishing_of_t_entries R R' h_mem_5 cost_structure
  obtain ⟨log_height_bound_2, h_comap_iff, probabilistic_bound⟩ := h_sub_ne_zero p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) a N G C0 b h_inj_result h12 h_periodic_affine q' h_q_exists_11 h_q_prime_3 R R' reduction_coord_bound local_smoothness_2 hq' h_dichotomy h_coord_height
  have h_q_ne_bot := probabilistic_bound (witt_coeff_extraction_root_height_bounds_3 ζ) h_w_nonneg implies_sum_bounds hx' delta_ne_zero_4 kernel_nonzero
  have hg0 : defining_derivation p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (rename_to_fin3_fin2_root_height_bounds_3 (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (eval_substitute_x1 (G.map (MvPolynomial.map witt_vector_constant_coeff)))) ≠ 0 := by
    intro h; apply hg; rw [h, map_zero]
  obtain ⟨P, A, schwarz_lemma_monotonicity, weighted_finsupp_sum_def, h_nonvanishing_17, h_parity_cond, h_poly_decomp, hA, h_e_eq_zero, fourier_parity⟩ := hP p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) a N (a * N * (N - 1)) _ (coeff_of_eval2_result p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) G 1)
    (combined_polynomial_root_height_bounds_3 p a N q' h_q_exists_11 h_q_prime_3) _ eval_sum_result_2 h_extra_hyp_3 hd_one_one ha (by omega) hg0 h_witness_125 h_approx_bound_14 special_eigenvector_prop h_special_eigenvector_2 log_height_bound_2 h_is_homogeneous_3 h_comap_iff
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have total_coeff_degree_inst := total_coeff_degree ha _ P h_nonvanishing_17
  have quadratic_form_real_part_nonnegativity : ((p * bound_intermediate a N : ℕ) : ℝ) / p = bound_intermediate a N := by
    push_cast; field_simp
  rw [quadratic_form_real_part_nonnegativity] at total_coeff_degree_inst
  have h_product_bound_3 : ∀ (e : ℕ) (E : complex_p_adic_instances (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)), E.IsWeightedHomogeneous (extended_weight_root_height_bounds_3 a p) e →
      e ≤ p * (spectral_decomposition_core a N * (a * N * (N - 1)) + bound_intermediate a N) →
      rename_to_witt_poly (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) E ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p uniform_degree_two (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 ((spectral_decomposition_core a N * (a * N * (N - 1)) + bound_intermediate a N : ℕ) : ℝ) := by
    intro e E hE he
    refine height_set_monotone_gamma (total_coeff_degree ha e E hE).2 ?_
    rw [div_le_iff₀ hp0]
    have : (e : ℝ) ≤ ((p * (spectral_decomposition_core a N * (a * N * (N - 1)) + bound_intermediate a N) : ℕ) : ℝ) := by exact_mod_cast he
    push_cast at this ⊢
    linarith
  have h_rewrite_eq : rename_to_witt_poly (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (rename_to_fin3_fin2_root_height_bounds_3 (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (eval_substitute_x1 (G.map (MvPolynomial.map witt_vector_constant_coeff)))) =
      (eval2_witt_map_root_height_bounds_3 p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) G m0 0).coeff 0 := by
    rw [← h_next_component 0 (by norm_num)]
    unfold coeff_of_eval2_result
    rw [hc0, logHeight_nat_bound]
  have heq := congrArg (rename_to_witt_poly (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) h_poly_decomp
  simp only [map_mul, map_pow, map_add] at heq
  rw [rename_aeval_commute, h_rewrite_eq, h_next_component 1 (by norm_num), pow_mul (rename_to_witt_poly (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (MvPolynomial.X (0, 0))), ← scaled_eval_bound_2] at heq
  have h_witt_vector_prop_3 := hF p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (eval2_witt_map_root_height_bounds_3 p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) G m0) (witt_vector_constant_coeff m0) _ (rename_to_witt_poly _ P) (rename_to_witt_poly _ A) (rename_to_witt_poly _ schwarz_lemma_monotonicity) (rename_to_witt_poly _ weighted_finsupp_sum_def)
    (a * N * (N - 1)) (spectral_decomposition_core a N) (bound_intermediate a N) (spectral_decomposition_core a N * (a * N * (N - 1)) + bound_intermediate a N) (bound_upper_root_height_bounds_3 a N) h_last_hyp_3 hm homogeneous_eval h_is_homogeneous_3 height_zero_one_bound
    total_coeff_degree_inst.2 (h_product_bound_3 _ A hA (Nat.sub_le _ _)) (h_product_bound_3 _ schwarz_lemma_monotonicity h_e_eq_zero (Nat.sub_le _ _)) (h_product_bound_3 _ weighted_finsupp_sum_def fourier_parity (Nat.sub_le _ _)) heq
    (by unfold bound_upper_root_height_bounds_3; omega) (degree_bound_inequality_root_height_bounds_3 ha hN)
  refine ⟨rename_to_witt_poly _ P, height_set_monotone_gamma total_coeff_degree_inst.2 (by exact_mod_cast (by unfold bound_upper_root_height_bounds_3; omega : bound_intermediate a N ≤ bound_upper_root_height_bounds_3 a N)), total_coeff_degree_inst.1,
    h_witt_vector_prop_3, ?_⟩
  rw [homogeneous_form_eval_diophantine_approximation_main_2, h_parity_cond _ h_w_nonneg]
  exact mul_ne_zero (pow_ne_zero _ hg) (pow_ne_zero _ h_q_ne_bot)

theorem resultant_homogeneity_main_conclusion : main_hypothesis_conjunction_root_height_bounds_3 :=
  homogeneous_resultant_main main_structural_result_root_height_bounds_3 ideal_membership_decomposition_holds submodule_membership_from_decomposition_root_height_bounds_3_3 fun _ _ _ _ _ _ _ hG hH h_apply_27 => resultant_is_homogeneous_root_height_bounds_3 hG hH h_apply_27

end bounded_height_framework.D
