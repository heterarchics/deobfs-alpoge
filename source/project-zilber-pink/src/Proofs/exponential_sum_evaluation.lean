module
public import Proofs.matrix_submodule_rank_2
public import Proofs.adjugate_matrix_submodule

@[expose] public section

open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace matrix_submodule_construction
open matroid_structure_entropy_decomposition_determinant_3 matrix_step_filtration_foundations matroid_structure_entropy_decomposition_determinant_4.Sub

theorem real_inequality_bound_log_real_inequality_bounds {e R H m : ℕ} (he : e ≤ 3 * m) (hR : R ≤ m) (hm : 1 ≤ m) (hH : 1 ≤ H) :
    error_term_def e (2 * R) ((2 * H) ^ (e - 1)) ≤ 90 * m ^ 2 * Real.log (2 * H * m) := by
  unfold error_term_def entropy_bound_m
  rw [Real.log_pow]
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h_apply_11 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have quadratic_fourier_bound : (R : ℝ) ≤ m := by exact_mod_cast hR
  have coroot_commutes_with_other_e : ((e - 1 : ℕ) : ℝ) ≤ 3 * m := by exact_mod_cast (show e - 1 ≤ 3 * m by omega)
  set n := e + 2 * (2 * R)
  have hn : (n : ℝ) ≤ 7 * m := by exact_mod_cast (show n ≤ 7 * m by omega)
  set L := Real.log (2 * H * m)
  have h0 : 0 ≤ Real.log (2 * (H : ℝ)) := Real.log_nonneg (by linarith)
  have h_intertwining : Real.log (2 * (H : ℝ)) ≤ L := Real.log_le_log (by linarith) (by nlinarith)
  have h4 : Real.log (2 * n) ≤ 4 * L := by
    rw [show 4 * L = Real.log ((2 * H * m) ^ 4) by rw [Real.log_pow]; norm_num; rfl]
    rcases Nat.eq_zero_or_pos n with h | h
    · rw [h, Nat.cast_zero, mul_zero, Real.log_zero]; exact Real.log_nonneg
        (one_le_pow₀ (by nlinarith))
    apply Real.log_le_log (by positivity)
    nlinarith [le_self_pow₀ hm' (show 4 ≠ 0 by norm_num),
      pow_le_pow_left₀ (by positivity) (show 2 * (m : ℝ) ≤ 2 * H * m by nlinarith) 4]
  have h1 := mul_le_mul (by linarith : 2 * (R : ℝ) ≤ 2 * m) (mul_le_mul coroot_commutes_with_other_e h_intertwining h0 (by positivity))
    (by positivity) (by positivity)
  have h3 := (mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg n)).trans
    (mul_le_mul_of_nonneg_right hn (by linarith : 0 ≤ 4 * L))
  have h5 : (m : ℝ) * L ≤ m ^ 2 * L := mul_le_mul_of_nonneg_right (by nlinarith) (h0.trans h_intertwining)
  push_cast at h1 ⊢
  nlinarith

variable {A : matroid_structure_entropy_decomposition_determinant_3} {k : ℕ} (E : bounded_matrix_family A k)

abbrev conditional_mid (e : ℕ) : A.M.Sub (Fin e ⊕ branch_cover_hypotheses_bundle E.R) := finsum_is_O_of_each_is_O ⊤ (lam E.z E.R)
abbrev matrix_from_cokernel (e : ℕ) : Matrix (branch_cover_hypotheses_bundle E.R) (Fin e ⊕ branch_cover_hypotheses_bundle E.R) ℤ := matrix_injection (co E.parameterized_level_map E.R e)

theorem as_of (e : ℕ) : E.atom_collection e = (lam E.z E.R).preimage_2 (matrix_map_int_to_ring ℚ (co E.parameterized_level_map E.R e)) :=
    decomposition_eval_eq_infimum E.tomatrix_step_function_data_structure E.cast E.one e

theorem reduced_evaluation_compatibility {P : Nat.Primes} {E' : matrix_step_function_data_structure (A.res P).M k} (h : E.matrix_family_local_compat P E') (e : ℕ) :
    E'.atom_collection e = (A.red P (lam E.z E.R)).preimage_2 (matrix_map_int_to_ring _ (co E.parameterized_level_map E.R e)) := by
  obtain ⟨hg, hz, hR⟩ := h
  rw [decomposition_eval_eq_infimum E' hg E.one e, red_lam_commute, show E'.z = _ from funext hz, hR]

theorem reduction_degree_bound {P : Nat.Primes} {E' : matrix_step_function_data_structure (A.res P).M k} (h : E.matrix_family_local_compat P E') (e : ℕ) :
    A.red P (E.atom_collection e) ≤ E'.atom_collection e := by
  have key := red_commut_with_map P (co E.parameterized_level_map E.R e) ⊤ (lam E.z E.R)
  rw [top_inf_eq, ← as_of] at key
  exact (reduced_evaluation_compatibility E h e).symm ▸ key.trans inf_le_right

variable (d : entropy_structure A)

include d in
theorem evaluation_difference_bound_matrix_submodule_construction {P : Nat.Primes} {E' : matrix_step_function_data_structure (A.res P).M k} (h : E.matrix_family_local_compat P E') (e : ℕ) :
    finite_strict_complete_distance.theta_log_map (E'.atom_collection e) - finite_strict_complete_distance.theta_log_map (E.atom_collection e) ≤ A.local_relative_measure P (matrix_from_cokernel E e) (conditional_mid E e) := by
  rw [reduced_evaluation_compatibility E h, as_of]
  exact rank_reduction_bound _ d (lam_z_in E) P

theorem degree_lower_bound_with_primes (ν : geometric_data A) {e m : ℕ} (hR : 1 ≤ E.is_real_vector) (he : e ≤ 3 * m) (hm : E.is_real_vector ≤ m)
    (s : Finset Nat.Primes) (hs : Disjoint s ν.supp) :
    ∑ v, -d.corrected_integral_def ν (E.z v) - d.degree_plus_weighted_log ν (g_S_bound (matrix_from_cokernel E e) (conditional_mid E e)) + ∑ ℓ ∈ s, Real.log ℓ * A.local_relative_measure ℓ
        (matrix_from_cokernel E e) (conditional_mid E e) -
      90 * m ^ 2 * Real.log (2 * E.H * m) ≤ d.degree_plus_weighted_log ν (E.atom_collection e) := by
  have hH : (1 : ℝ) ≤ E.H := by exact_mod_cast H_at_least_one E hR
  have key := valuation_inequality_with_prime_sum (co E.parameterized_level_map E.R e) d ν (lam_z_in E)
    (one_le_pow₀ (by linarith : (1 : ℝ) ≤ 2 * E.H)) (bound_matrix_submodule_construction E e) s hs
  rw [sum_neg_matrix_submodule_construction, ← as_of, Fintype.card_fin, card_fintype_eq_double_sum] at key
  have := real_inequality_bound_log_real_inequality_bounds (R := ∑ v, E.R v) (H := E.H) he hm (hR.trans hm) (by exact_mod_cast hH)
  dsimp only [matrix_from_cokernel, conditional_mid]
  linarith

theorem degree_lower_bound_large_e (ν : geometric_data A) {e : ℕ} (he : 2 * E.is_real_vector ≤ e) :
    ∑ v, -d.corrected_integral_def ν (E.z v) - 90 * e ^ 2 * Real.log (2 * E.H * e) ≤ d.degree_plus_weighted_log ν (E.atom_collection e) := by
  rcases Nat.eq_zero_or_pos E.is_real_vector with h0 | hR
  ·
    have is_homogeneous_2 : lam E.z E.R = ⊤ := by
      have : IsEmpty (branch_cover_hypotheses_bundle E.R) := ⟨fun ⟨v, j⟩ => by
        have := j.isLt; have := Finset.sum_eq_zero_iff.mp h0 v (Finset.mem_univ v); omega⟩
      exact (congrArg matrix_step_filtration_foundations.singletons_iInf (funext isEmptyElim : _ = fun _ => ⊤)).trans matrix_step_filtration_foundations.pi_map_top
    have hs := sum_neg_matrix_submodule_construction E d ν
    rw [is_homogeneous_2, d.degree_top_is_zero] at hs
    rw [as_of, is_homogeneous_2, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_top, d.degree_top_is_zero, ← hs]
    have := Real.log_natCast_nonneg (2 * E.H * e)
    push_cast at this
    nlinarith [sq_nonneg (e : ℝ)]
  have h_zero_locus_prop : g_S_bound (matrix_from_cokernel E e) (conditional_mid E e) = ⊤ := by
    change matroid_structure_entropy_decomposition_determinant_4.Sub.map (matrix_map_int_to_ring ℚ (matrix_injection _)) _ = ⊤
    rw [map_commutes_with_adjugate]
    exact top_map_preservation _ _ (co_map_top_is_top E.tomatrix_step_function_data_structure E.cast E.one he)
  have key := degree_lower_bound_with_primes E d ν (e := e) (m := e) hR
      (by omega) (by omega) ∅ (Finset.disjoint_empty_left _)
  rw [h_zero_locus_prop, d.degree_top_is_zero, Finset.sum_empty] at key
  linarith

theorem degree_lower_bound_bounded_e (hR : 1 ≤ E.is_real_vector) {e : ℕ} (he : e ≤ 2 * E.is_real_vector + 1) (s : Finset Nat.Primes) :
    ∑ v, -d.D (E.z v) + ∑ P ∈ s, A.local_relative_measure P (matrix_from_cokernel E e) (conditional_mid E e) * Real.log P -
      90 * E.is_real_vector ^ 2 * Real.log (2 * E.H * E.is_real_vector) ≤ d.deg (E.atom_collection e) := by
  have key := degree_lower_bound_with_primes E d (geometric_data.triv A) (e := e) (m := E.is_real_vector) hR (by omega) le_rfl s
    (Finset.disjoint_empty_right s)
  simp only [d.trivial_degree_equals_deg, d.trivial_equals_D, mul_comm (Real.log _) (A.local_relative_measure _ _ _)] at key
  have h_zero_locus_prop : d.deg (g_S_bound (matrix_from_cokernel E e) (conditional_mid E e)) ≤ 0 :=
    d.nonpos _ (good_closed_under_matrix_map _ (good_closed_under_sum_type top_submodule_is_good (lam_z_in E)))
  linarith

end matrix_submodule_construction
end entropy_decomposition_determinant
