import Proofs.abelian_variety_heights
import Proofs.valuation_weight_bounds
set_option autoImplicit false

noncomputable section
open MvPolynomial Matrix theta_abelian_variety_heights theta_abelian_variety_heights.P.dynamical_system_structure
open Fintype (card)

theorem theta_abelian_variety_heights.P.rational_theta_series (growack_function_properties_holds : theta_abelian_variety_heights.growack_function_properties) (growack_properties_imply_nullstellensatz_bound : theta_abelian_variety_heights.nullstellensatz_degree_bound_theta_abelian_variety_heights) : theta_abelian_variety_heights.existence_filter_structure := by
  intro ι κ μ _ _ _ R δ β F G hR hz
  let s : κ ⊕ μ → MvPolynomial ι Q := Sum.elim (fun i => bounded_degree_evaluation_transfer (F i)) fun i => bounded_degree_evaluation_transfer (G i)
  obtain ⟨t, trdeg_bound_via_alg_hom, hm⟩ := growack_properties_imply_nullstellensatz_bound ι R (Set.range s) (by omega) (by
      rintro _ ⟨i | i, rfl⟩
      exacts [⟨δ, by omega, homogeneous_poly_is_homogeneous_valuation_weight_bounds_2 _⟩, ⟨β, by omega, homogeneous_poly_is_homogeneous_valuation_weight_bounds_2 _⟩]) fun y h =>
    hz y (funext fun i => (homogeneous_poly_eval_dot_product y (G i)).symm.trans (h _ ⟨.inr i, rfl⟩))
      (funext fun i => (homogeneous_poly_eval_dot_product y (F i)).symm.trans (h _ ⟨.inl i, rfl⟩))
  have x1 := growack_function_properties_holds.2.1 1 R
  have C0prime_lower_bound := growack_function_properties_holds.2.2.1 1 R (iterated_power_tower_bounded_height_finiteness 1 R) le_rfl
  rw [one_add_one_eq_two] at C0prime_lower_bound
  generalize iterated_power_tower_bounded_height_finiteness 1 R = x at trdeg_bound_via_alg_hom x1 C0prime_lower_bound
  generalize iterated_power_tower_bounded_height_finiteness 2 R = Y at C0prime_lower_bound ⊢
  have weighted_assignment_eval : 4 ≤ x ∧ card ι ≤ x ∧ δ ≤ x ∧ β ≤ x := by
    clear C0prime_lower_bound
    omega
  have x0 : 0 < x := lt_of_lt_of_le four_pos weighted_assignment_eval.1
  obtain ⟨W, _, _, c, γ, j, M, power_of_two_bound_approximation_framework, c1, c2, matrix_divisibility_implies_subspace_preservation, hM, d0⟩ := index_type_constructor t s hm
  obtain ⟨n1, real_combined_power_bound⟩ := le_of_le_default x t (card ι) (card W) weighted_assignment_eval.1 trdeg_bound_via_alg_hom weighted_assignment_eval.2.1 power_of_two_bound_approximation_framework
  replace n1 := n1.trans C0prime_lower_bound
  replace real_combined_power_bound := real_combined_power_bound.trans C0prime_lower_bound
  clear C0prime_lower_bound
  refine ⟨M.det, d0, fun k hk => ?_, fun v => ?_⟩
  · rw [det_apply']
    refine sum_mem fun σ _ => mul_mem (intCast_mem k _) (prod_mem fun i _ => ?_)
    rw [hM]
    generalize j (σ i) = q
    rcases q with l | l
    exacts [monomial_times_homogeneous_coeff_in_ideal k _ (fun w => hk (some (.inl (l, w)))) _ _, monomial_times_homogeneous_coeff_in_ideal k _ (fun w => hk (some (.inr (l, w)))) _ _]
  have height_bound_implications : 1 ≤ valuation_subring_not_mem_iff v (co F G) := (map_one v).ge.trans (valuation_le_supremum v (co F G) none)
  have theta_nonvanishing_bound := zero_le_one.trans height_bound_implications
  have power_sum_product_bound : ∀ e ≤ x, wt v (card ι ^ e) * valuation_subring_not_mem_iff v (co F G) ≤ wt v (x ^ x) * valuation_subring_not_mem_iff v (co F G) := fun e h =>
    mul_le_mul_of_nonneg_right (wt_monotone v ((Nat.pow_le_pow_left weighted_assignment_eval.2.1 e).trans (Nat.pow_le_pow_right x0 h))) theta_nonvanishing_bound
  have en : ∀ a b, v (M a b) ≤ wt v (x ^ x) * valuation_subring_not_mem_iff v (co F G) := fun a b => by
    rw [hM]
    generalize j a = q
    rcases q with l | l
    · exact (fixed_point_norm_bound v (F l) _ theta_nonvanishing_bound (fun w => valuation_le_supremum v (co F G) (some (.inl (l, w)))) _ _).trans (power_sum_product_bound δ weighted_assignment_eval.2.2.1)
    · exact (fixed_point_norm_bound v (G l) _ theta_nonvanishing_bound (fun w => valuation_le_supremum v (co F G) (some (.inr (l, w)))) _ _).trans (power_sum_product_bound β weighted_assignment_eval.2.2.2)
  have weighted_finsupp_sum_def : 1 ≤ wt v (x ^ x) * valuation_subring_not_mem_iff v (co F G) := height_bound_implications.trans (le_mul_of_one_le_left theta_nonvanishing_bound (wt_ge_one v (pow_pos x0 x)))
  have tot : wt v (card W).factorial * (wt v (x ^ x) * valuation_subring_not_mem_iff v (co F G)) ^ card W ≤ wt v Y * valuation_subring_not_mem_iff v (co F G) ^ Y := by
    rw [mul_pow, ← mul_assoc, ← weight_multiplicative_valuation_weight_bounds_2]
    exact mul_le_mul (wt_monotone v real_combined_power_bound) (pow_le_pow_right₀ height_bound_implications n1) (pow_nonneg theta_nonvanishing_bound _) (weight_nonneg_valuation_weight_bounds_2 v _)
  generalize wt v (x ^ x) * valuation_subring_not_mem_iff v (co F G) = E at en weighted_finsupp_sum_def tot
  generalize wt v Y * valuation_subring_not_mem_iff v (co F G) ^ Y = K at tot ⊢
  refine ⟨(determinant_bound_by_T v M (fun _ => E) en).trans (by rw [Finset.prod_const, Finset.card_univ]; exact tot), fun y residual_vector hG => ?_⟩
  obtain ⟨i0, kernel_preservation_bounded_height_polynomials_and_eigenform_exi⟩ := Function.ne_iff.1 residual_vector
  have : Nonempty ι := ⟨i0⟩
  obtain ⟨i, hi⟩ : ∃ i, v (y i) = valuation_subring_not_mem_iff v y := exists_eq_ciSup_of_finite (f := fun i => v (y i))
  have m0 : 0 < valuation_subring_not_mem_iff v y := (v.pos kernel_preservation_bounded_height_polynomials_and_eigenform_exi).trans_le (valuation_le_supremum v y i0)
  obtain ⟨w, hw⟩ := c2 (Finsupp.single i t) (Finsupp.degree_single _ _)
  obtain ⟨z, hz⟩ : ∃ z : W → Q, ∀ b, z b = eval y (monomial (c b) 1) := ⟨_, fun _ => rfl⟩
  have indicator_pair_gaussian_flat_zeta_2 : v (z w) = valuation_subring_not_mem_iff v y ^ t := by rw [hz, hw, ← X_pow_eq_monomial, map_pow, eval_X, map_pow, hi]
  have hom : ∀ (P : MvPolynomial ι Q) d, P.IsHomogeneous d → ∑ b, z b • P.coeff (c b) = if d = t then eval y P else 0 := fun P d hP => by
    split_ifs with q
    · rw [q] at hP
      refine Eq.trans ?_ (congrArg (eval y) (matrix_divisibility_implies_subspace_preservation P hP)).symm
      rw [map_sum]
      exact Finset.sum_congr rfl fun b _ => by rw [hz, eval_monomial, eval_monomial, one_mul, smul_eq_mul, mul_comm]
    · exact Finset.sum_eq_zero fun b _ => by rw [hP.coeff_eq_zero fun e => q (e.symm.trans (c1 b)), smul_zero]
  have e_base_sequence : 0 ≤ valuation_subring_not_mem_iff v y ^ t * valuation_subring_not_mem_iff v (F *ᵥ product_powers δ y) / valuation_subring_not_mem_iff v y ^ δ :=
    div_nonneg (mul_nonneg (pow_pos m0 t).le (finite_place_log_norm_nonneg v _)) (pow_pos m0 δ).le
  have hb : ∀ a, v (∑ b, z b • M a b) ≤ valuation_subring_not_mem_iff v y ^ t * valuation_subring_not_mem_iff v (F *ᵥ product_powers δ y) / valuation_subring_not_mem_iff v y ^ δ := fun a => by
    simp only [hM]
    generalize j a = q
    rcases q with l | l
    · change v (∑ b, z b • (monomial (γ a) 1 * bounded_degree_evaluation_transfer (F l)).coeff (c b)) ≤ _
      rw [hom _ _ ((isHomogeneous_monomial 1 rfl).mul (homogeneous_poly_is_homogeneous_valuation_weight_bounds_2 (F l)))]
      split_ifs with q
      · rw [map_mul, map_mul, homogeneous_poly_eval_dot_product, le_div_iff₀ (pow_pos m0 δ), ← q, pow_add, mul_right_comm]
        exact mul_le_mul (mul_le_mul_of_nonneg_right (valuation_monomial_eval_bound v y _) (pow_pos m0 δ).le) (valuation_le_supremum v (F *ᵥ product_powers δ y) l) (v.nonneg _)
          (mul_nonneg (pow_pos m0 _).le (pow_pos m0 δ).le)
      · exact (map_zero v).trans_le e_base_sequence
    · change v (∑ b, z b • (monomial (γ a) 1 * bounded_degree_evaluation_transfer (G l)).coeff (c b)) ≤ _
      rw [hom _ _ ((isHomogeneous_monomial 1 rfl).mul (homogeneous_poly_is_homogeneous_valuation_weight_bounds_2 (G l)))]
      have g_at_base : G l ⬝ᵥ product_powers β y = 0 := congrFun hG l
      rw [map_mul, homogeneous_poly_eval_dot_product, g_at_base, mul_zero, ite_self]
      exact (map_zero v).trans_le e_base_sequence
  have dl := determinant_bound_by_T v (M.updateCol w fun a => ∑ b, z b • M a b)
    (fun b => E * if b = w then valuation_subring_not_mem_iff v y ^ t * valuation_subring_not_mem_iff v (F *ᵥ product_powers δ y) / valuation_subring_not_mem_iff v y ^ δ else 1) fun a b => by
      rw [updateCol_apply]
      split_ifs
      · exact (hb a).trans (le_mul_of_one_le_left e_base_sequence weighted_finsupp_sum_def)
      · exact (en a b).trans_eq (mul_one E).symm
  rw [det_updateCol_sum, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Finset.prod_ite_eq', if_pos (Finset.mem_univ _),
    smul_eq_mul, map_mul, indicator_pair_gaussian_flat_zeta_2, ← mul_assoc] at dl
  have d2 := dl.trans (mul_le_mul_of_nonneg_right tot e_base_sequence)
  rw [← mul_div_assoc, le_div_iff₀ (pow_pos m0 δ), mul_assoc, mul_left_comm K] at d2
  exact le_of_mul_le_mul_left d2 (pow_pos m0 t)
