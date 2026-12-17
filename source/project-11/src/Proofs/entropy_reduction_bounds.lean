module

public import Proofs.graph_kernel_submodule
public import Proofs.adjugate_truncation_surjectivity

@[expose] public section

open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace matrix_submodule_construction
open adelic_structure matrix_step_filtration_foundations matroid_structure_entropy_decomposition_determinant_2.Sub

theorem two_r_times_five_phi_bound {e R H m : ℕ} (he : e ≤ 3 * m) (hR : R ≤ m) (hm : 1 ≤ m) (hH : 1 ≤ H) :
    error_term_def e (2 * R) ((2 * H) ^ (e - 1)) ≤ 90 * m ^ 2 * Real.log (2 * H * m) := by
  have hm' : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
  have h_apply_2 : (1 : ℝ) ≤ H := Nat.one_le_cast.2 hH
  have lam_ge_100 : (2 * m : ℝ) ≤ 2 * H * m := by nlinarith
  have log_nonneg_5 : 0 ≤ Real.log (2 * H) := Real.log_nonneg (by linarith)
  have log_inv_le_one : Real.log (2 * H) ≤ Real.log (2 * H * m) := Real.log_le_log (by positivity) (by nlinarith)
  have log_ineq : Real.log (2 * (7 * m : ℕ)) ≤ 4 * Real.log (2 * H * m) := by
    rw [show (4 : ℝ) = (4 : ℕ) by norm_num, ← Real.log_pow]
    refine Real.log_le_log (by positivity) (le_trans ?_ (pow_le_pow_left₀ (by positivity) lam_ge_100 4))
    rw [mul_pow]
    push_cast
    linarith [le_self_pow₀ hm' four_ne_zero]
  have count : ((2 * R : ℕ) * (e - 1 : ℕ) : ℝ) ≤ 6 * m ^ 2 := by
    have : 2 * R * (e - 1) ≤ 2 * m * (3 * m) := Nat.mul_le_mul (by omega) (by omega)
    exact (by exact_mod_cast this : ((2 * R : ℕ) * (e - 1 : ℕ) : ℝ) ≤ 2 * m * (3 * m)).trans_eq (by ring)
  have first := mul_le_mul count log_inv_le_one log_nonneg_5 (by positivity)
  have second : entropy_bound_m (e + 2 * (2 * R)) ≤ 28 * m ^ 2 * Real.log (2 * H * m) := by
    refine (scaled_c0_times_lambda_sq_is_monotone (show e + 2 * (2 * R) ≤ 7 * m by omega)).trans ?_
    have h₁ := mul_le_mul_of_nonneg_left log_ineq (Nat.cast_nonneg (7 * m))
    have h₂ := mul_le_mul_of_nonneg_right (le_self_pow₀ hm' two_ne_zero) (log_nonneg_5.trans log_inv_le_one)
    rw [entropy_bound_m]
    push_cast at h₁ ⊢
    linarith
  rw [error_term_def, Real.log_pow, ← mul_assoc]
  linarith

variable {A : adelic_structure} {k : ℕ} (E : bounded_matrix_family A k)

abbrev conditional_mid (e : ℕ) : A.M.Sub (Fin e ⊕ sigma_type_of_fin_pairs E.R) := sub_equiv_congr ⊤ (lam E.z E.R)
abbrev matrix_from_cokernel (e : ℕ) : Matrix (sigma_type_of_fin_pairs E.R) (Fin e ⊕ sigma_type_of_fin_pairs E.R) ℤ := encoding_to (co E.degree_shifted_map E.R e)

theorem as_of (e : ℕ) : E.step_infimum_submodule e = (lam E.z E.R).reindex_T (matrix_map_int_to_ring ℚ (co E.degree_shifted_map E.R e)) :=
  decomposition_eval_eq_infimum E.tomatrix_step_function_data_structure E.cast E.one e

theorem reduction_eval_compatibility {P : Nat.Primes} {E' : matrix_step_function_data_structure (A.res P).M k} (h : E.reduction_compatibility_submodule_elimination_and_entropy P E') (e : ℕ) :
    E'.step_infimum_submodule e = (A.red P (lam E.z E.R)).reindex_T (matrix_map_int_to_ring _ (co E.degree_shifted_map E.R e)) := by
  rw [decomposition_eval_eq_infimum E' h.1 E.one, red_commutes_lam, h.2.2, funext h.2.1]

theorem reduction_mass_monotone {P : Nat.Primes} {E' : matrix_step_function_data_structure (A.res P).M k} (h : E.reduction_compatibility_submodule_elimination_and_entropy P E') (e : ℕ) :
    A.red P (E.step_infimum_submodule e) ≤ E'.step_infimum_submodule e := by
  rw [as_of, reduction_eval_compatibility E h, ← top_inf_eq (reindex_T _ (lam E.z E.R))]
  exact (red_inf_le_inf_map P _ ⊤ _).trans inf_le_right

variable (d : entropy_structure A)

include d in
theorem reduction_degree_difference_bound {P : Nat.Primes} {E' : matrix_step_function_data_structure (A.res P).M k} (h : E.reduction_compatibility_submodule_elimination_and_entropy P E') (e : ℕ) :
    finite_strict_complete_distance.log_cubed_bound (E'.step_infimum_submodule e) - finite_strict_complete_distance.log_cubed_bound (E.step_infimum_submodule e) ≤ A.local_relative_measure P (matrix_from_cokernel E e) (conditional_mid E e) := by
  rw [as_of, reduction_eval_compatibility E h]
  exact dim_reduction_inequality _ d (lam_satisfies_property E) P

theorem weighted_sum_lower_bound_with_primes (ν : geometric_data A) {e m : ℕ} (hR : 1 ≤ E.total_rank_sum) (he : e ≤ 3 * m) (hm : E.total_rank_sum ≤ m)
    (s : Finset Nat.Primes) (hs : Disjoint s ν.supp) :
    ∑ v, -d.deficiency_minus_weighted_log ν (E.z v) - d.degree_plus_weighted_log ν (mapped_sub (matrix_from_cokernel E e) (conditional_mid E e)) + ∑ ℓ ∈ s, Real.log ℓ * A.local_relative_measure ℓ (matrix_from_cokernel E e) (conditional_mid E e) -
      90 * m ^ 2 * Real.log (2 * E.H * m) ≤ d.degree_plus_weighted_log ν (E.step_infimum_submodule e) := by
  have hH := height_at_least_one_height_and_prime_bounds E hR
  have one : (1 : ℝ) ≤ (2 * E.H) ^ (e - 1) := one_le_pow₀ (by linarith [(Nat.one_le_cast (α := ℝ)).2 hH])
  have law := dim_sum_inequality_with_error (co E.degree_shifted_map E.R e) d ν (lam_satisfies_property E) one (co_rational_bound E e) s hs
  rw [degree_valuation_sum, Fintype.card_fin, sigma_type_card, ← matrix_step_function_data_structure.total_rank_sum, ← as_of] at law
  linarith [two_r_times_five_phi_bound he hm (hR.trans hm) hH]

theorem weighted_sum_lower_bound_simple (ν : geometric_data A) {e : ℕ} (he : 2 * E.total_rank_sum ≤ e) :
    ∑ v, -d.deficiency_minus_weighted_log ν (E.z v) - 90 * e ^ 2 * Real.log (2 * E.H * e) ≤ d.degree_plus_weighted_log ν (E.step_infimum_submodule e) := by
  rcases Nat.eq_zero_or_pos E.total_rank_sum with hR | hR
  · have empty : IsEmpty (sigma_type_of_fin_pairs E.R) := Fintype.card_eq_zero_iff.1 (by rw [sigma_type_card, ← matrix_step_function_data_structure.total_rank_sum, hR])
    have top : lam E.z E.R = ⊤ := by rw [lam, ← pi_submodule_top_eq_top, Subsingleton.elim (fun _ : sigma_type_of_fin_pairs E.R => _) _]
    have log : 0 ≤ Real.log (2 * E.H * e) := by exact_mod_cast Real.log_natCast_nonneg (2 * E.H * e)
    rw [← degree_valuation_sum, as_of, top, sub_comap_top, d.degree_top_eq_zero_height_and_prime_bounds_3, d.degree_top_eq_zero_height_and_prime_bounds_3, zero_sub, neg_nonpos]
    positivity
  · have law := weighted_sum_lower_bound_with_primes E d ν (e := e) (m := e) hR (by omega) (by omega) ∅ (Finset.disjoint_empty_left _)
    rwa [mapped_sub, matrix_extend_commutes_with_base_change, top_map_graph_surjective _ _ (co_map_surjective E.tomatrix_step_function_data_structure E.cast E.one he), d.degree_top_eq_zero_height_and_prime_bounds_3, sub_zero,
      Finset.sum_empty, add_zero] at law

theorem degree_lower_bound_with_prime_set (hR : 1 ≤ E.total_rank_sum) {e : ℕ} (he : e ≤ 2 * E.total_rank_sum + 1) (s : Finset Nat.Primes) :
    ∑ v, -d.D (E.z v) + ∑ P ∈ s, A.local_relative_measure P (matrix_from_cokernel E e) (conditional_mid E e) * Real.log P -
      90 * E.total_rank_sum ^ 2 * Real.log (2 * E.H * E.total_rank_sum) ≤ d.deg (E.step_infimum_submodule e) := by
  have law := weighted_sum_lower_bound_with_primes E d (geometric_data.triv A) (e := e) hR (by omega) le_rfl s (Finset.disjoint_empty_right _)
  simp only [d.trivial_degree_eq_deg, d.trivial_defect_eq_D, mul_comm (Real.log _) (A.local_relative_measure _ _ _)] at law
  linarith [d.nonpos _ (vanishing_map_forward (matrix_map_int_to_ring ℚ (matrix_from_cokernel E e)) (vanishing_product top_vanishing (lam_satisfies_property E)))]

end matrix_submodule_construction
end entropy_decomposition_determinant
