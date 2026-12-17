import Proofs.complex_matrix_inverse

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.analytic_diophantine_approximation.symplectic_change_of_basis
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L Matrix Complex
variable {D : data_bundle_almost_complex_lattice_automorphic} (K : galois_descent_framework.matrix_inverse_data D) {e Ψ g g' g₂ g₂' z z' : sq_matrix D.n ℂ} {J J' J₂ j_matrix : sq_matrix K.N ℂ} (m : approx_condition_D e Ψ) (p : triplet_structure e g g' J J')
include m
omit K in
theorem approx_condition_D.pp : e * D.filter_add_step D.y₀ = 0 ∧ e * D.pm D.y₀ = 0 ∧ D.pm D.y₀ * e = 0 := by
  have a : D.embed_right_real D.y₀ * e = 0 := (m.c _).symm.trans m.y0_in_domain_X
  simp only [data_bundle_almost_complex_lattice_automorphic.filter_add_step, data_bundle_almost_complex_lattice_automorphic.pm, sq, mul_neg, mul_smul_comm, smul_mul_assoc, mul_add, mul_sub, sub_mul, mul_assoc, matrix_mul_right_cancel m.y0_in_domain_X, m.y0_in_domain_X, a,
    zero_mul, mul_zero, smul_zero, add_zero, sub_zero, neg_zero, and_self]
theorem approx_condition_D.term_soudpy : e * term_soudpy K = 0 ∧ e * K.B = 0 ∧ K.A * e = 0 :=
  ⟨by rw [← proj_y0_mul_eq, matrix_mul_right_cancel m.pp.1, Matrix.zero_mul], by rw [← K.op.2.2.2.2, matrix_mul_right_cancel m.pp.2.1, Matrix.zero_mul],
    by rw [← A_times_pm_y0_eq_A, Matrix.mul_assoc, m.pp.2.2, Matrix.mul_zero]⟩
omit K in
theorem approx_condition_D.e2 {x : vec_2 D.n ℂ} (h : e *ᵥ x = 0) : e * D.e2 x = e ∧ D.e2 x * e = e := by
  have a : e * ad D.L ℂ x = 0 := matrix_bilinear_form_injective fun u v => by
    rw [← mulVec_mulVec, ad_antisymmetric_simultaneous_diagonalization_lie, mulVec_neg, mulVec_mulVec, m.c, ← mulVec_mulVec, h, mulVec_zero, neg_zero, zero_mulVec]
  have b := (m.c x).symm.trans a
  simp only [data_bundle_almost_complex_lattice_automorphic.e2, sq, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, matrix_mul_right_cancel a, a, b, zero_mul, mul_zero,
    smul_zero, add_zero, and_self]
include p
theorem modular_e6 : e * R (g * (term_soudpy K * Jᵀ)) (g * (K.B * J')) = 0 ∧ (R' (g * (term_soudpy K * Jᵀ)) (g * (K.B * J')))ᵀ * transpose_relation D.L ℂ * e = 0 :=
  e_annihilates_R_when_kernel m.c (by rw [matrix_mul_right_cancel p.eg.1, matrix_mul_right_cancel (m.term_soudpy K).1, Matrix.zero_mul]) (by rw [matrix_mul_right_cancel p.eg.1, matrix_mul_right_cancel (m.term_soudpy K).2.1, Matrix.zero_mul])
theorem reindexed_product_function : let S := S' (g * (term_soudpy K * Jᵀ)) (g * (K.B * J')); e * S = 0 ∧ S * e = 0 ∧ e * (g * Ψ * g') = e ∧ g * Ψ * g' * e = e ∧
    S * (g * Ψ * g') = 1 - e ∧ g * Ψ * g' * S = 1 - e := by
  intro S
  have a : e * S = 0 := (matrix_mul_right_cancel (modular_e6 K m p).1 _).trans (Matrix.zero_mul _)
  have b : S * e = 0 := (Matrix.mul_assoc _ _ _).trans (by rw [(modular_e6 K m p).2, Matrix.mul_zero])
  have u := mul_eq_one_comm.1 p.gg
  have c : g * Ψ * g' * (S + e) = 1 := by
    rw [← mul_one (S + e), ← p.gg, ← mul_assoc (S + e), add_mul, S_prime_transform_law p.hm p.gg, p.eg.1.trans p.eg.2.symm, ← mul_add, S_prime_formula K p.pair_element,
      sub_add_eq_add_sub, mul_assoc, mul_assoc, mul_assoc, matrix_mul_right_cancel u, one_mul, matrix_mul_right_cancel m.embed_to_r_vector, one_mul]
  have d := mul_eq_one_comm.1 c
  have f : e * (g * Ψ * g') = e := by
    have := congrArg (e * ·) d
    simpa only [← mul_assoc e (S + e), mul_add, a, m.exp_decay_factor, zero_add, mul_one] using this
  have f' : g * Ψ * g' * e = e := by
    have := congrArg (· * e) c
    simpa only [mul_assoc _ (S + e), add_mul, b, m.exp_decay_factor, zero_add, one_mul] using this
  exact ⟨a, b, f, f', by rw [← d, add_mul, f, add_sub_cancel_right], by rw [← c, mul_add, f', add_sub_cancel_right]⟩
theorem one_2 : exists_renaming_subgroup K e g J J' * dual_block_matrix_construction K e Ψ g g' J J' = 1 := by
  rw [exists_renaming_subgroup, dual_block_matrix_construction, fromCols_mul_fromRows, ← Matrix.mul_assoc, m.exp_decay_factor]
  exact (congrArg (· + e) (reindexed_product_function K m p).2.2.2.2.1).trans (sub_add_cancel _ _)
theorem rel (q : triplet_structure e g₂ g₂' J₂ j_matrix) (h : parabolic_automorphism_structure D.L z) (u : z * z' = 1) (hs : g₂ * (term_soudpy K * J₂ᵀ) = z * (g * (term_soudpy K * Jᵀ)))
    (hy : g₂ *ᵥ unit_conjugate D.y₀ = z *ᵥ g *ᵥ unit_conjugate D.y₀) : e * z = z * e ∧ exists_renaming_subgroup K e g₂ J₂ j_matrix = (z * (1 - e) + e) * exists_renaming_subgroup K e g J J' ∧
      dual_block_matrix_construction K e Ψ g₂ g₂' J₂ j_matrix * (z * (1 - e) + e) = dual_block_matrix_construction K e Ψ g g' J J' ∧
        (z * (1 - e) + e)ᵀ * transpose_relation D.L ℂ * (z * (1 - e) + e) = transpose_relation D.L ℂ := by
  have sum_problem_instance_parameters := mul_eq_one_comm.1 q.gg
  have ht : g₂ * (K.B * j_matrix) = z * (g * (K.B * J')) := by
    obtain ⟨k, hk⟩ : ∃ k, k = g₂' * (z * g) := ⟨_, rfl⟩
    have kappa_injective : parabolic_automorphism_structure D.L k := hk ▸ (q.hm.action_preserves_membership q.gg).mul (h.mul p.hm)
    have ceil_t_pow := kappa_injective.transpose_relation (g' := g' * (z' * g₂)) (by rw [hk]; simp only [mul_assoc, matrix_mul_right_cancel p.gg, matrix_mul_right_cancel u, one_mul, sum_problem_instance_parameters])
    have preserves_mem : k * D.embed_right_real D.y₀ = D.embed_right_real D.y₀ * k := by
      have := kappa_injective (unit_conjugate D.y₀)
      rwa [show k *ᵥ unit_conjugate D.y₀ = unit_conjugate D.y₀ by rw [hk, ← mulVec_mulVec, ← mulVec_mulVec, ← hy, mulVec_mulVec, sum_problem_instance_parameters, one_mulVec]] at this
    have iterate_f_bound : k * D.pm D.y₀ = D.pm D.y₀ * k := by
      simp only [data_bundle_almost_complex_lattice_automorphic.pm, sq, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_assoc, matrix_mul_right_cancel preserves_mem, preserves_mem]
    have global_lift_condition : term_soudpy K * J₂ᵀ = k * (term_soudpy K * Jᵀ) := by rw [hk, Matrix.mul_assoc, Matrix.mul_assoc, ← hs, matrix_mul_right_cancel sum_problem_instance_parameters, Matrix.one_mul]
    have ack_monotone_add : J₂ * (K.A * k) = J * K.A := by
      have := congrArg (fun M => Mᵀ * (transpose_relation D.L ℂ * k)) global_lift_condition
      rw [mul_assoc] at ceil_t_pow
      simpa only [transpose_mul, transpose_transpose, Matrix.mul_assoc, ceil_t_pow, matrix_mul_right_cancel (transpose_L_eq_A K), transpose_L_eq_A] using this
    have ak' : K.A * k = j_matrix * (J * K.A) := by rw [← ack_monotone_add, matrix_mul_right_cancel q.pair_element, Matrix.one_mul]
    have : k * (K.B * J') = K.B * j_matrix := by
      conv_lhs => rw [← K.op.2.2.2.2, Matrix.mul_assoc, matrix_mul_right_cancel iterate_f_bound, ← K.ad_orthogonality.2]
      simp only [Matrix.mul_assoc, matrix_mul_right_cancel ak', matrix_mul_right_cancel K.ad_orthogonality.1, Matrix.one_mul, mul_eq_one_comm.1 p.pair_element, Matrix.mul_one]
    rw [← this, hk]; simp only [Matrix.mul_assoc, matrix_mul_right_cancel q.gg, Matrix.one_mul]
  obtain ⟨a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A, iterate_ack_four_le_ack_six⟩ := reindexed_product_function K m p
  obtain ⟨bound_iterated, k_leq_R_bound, card_le_two_pow_T, block_matrix_assembly, le_two_pow_T, poly_struct_invariance⟩ := reindexed_product_function K m q
  obtain ⟨c1, c2⟩ := modular_e6 K m p
  have abs_le_one_cases := (modular_e6 K m q).2
  rw [exists_renaming_subgroup, dual_block_matrix_construction, exists_renaming_subgroup, dual_block_matrix_construction]
  rw [hs, ht] at bound_iterated k_leq_R_bound le_two_pow_T poly_struct_invariance abs_le_one_cases ⊢
  have s := S_prime_transform_law (s := g * (term_soudpy K * Jᵀ)) (τ := g * (K.B * J')) h u
  generalize g * Ψ * g' = σ, g₂ * Ψ * g₂' = σ₂, S' (g * (term_soudpy K * Jᵀ)) (g * (K.B * J')) = S,
    S' (z * (g * (term_soudpy K * Jᵀ))) (z * (g * (K.B * J'))) = S₂ at *
  have d1 : e * (z * (1 - e)) = 0 := by rw [← ackermann_bound_by_A, matrix_mul_right_cancel s.symm, mul_assoc, matrix_mul_right_cancel bound_iterated, zero_mul]
  have d2 : (1 - e) * (z * e) = 0 := by rw [← poly_struct_invariance, mul_assoc, matrix_mul_right_cancel s, mul_assoc, a2, mul_zero, mul_zero]
  have int_weight_to_lie : e * z = z * e := by
    rw [mul_sub, mul_sub, mul_one, sub_eq_zero] at d1
    rw [sub_mul, one_mul, sub_eq_zero] at d2
    exact d1.trans d2.symm
  have algebraic_extension_formally_etale : (1 - e) * e = 0 := by rw [sub_mul, one_mul, m.exp_decay_factor, sub_self]
  have vector_x : z * (1 - e) = (1 - e) * z := by rw [mul_sub, sub_mul, int_weight_to_lie, mul_one, one_mul]
  have val_D_L := h.transpose_relation u
  have amf_construction : (1 - e)ᵀ * transpose_relation D.L ℂ = transpose_relation D.L ℂ * (1 - e) := by rw [transpose_sub, transpose_one, sub_mul, e_transpose_L_commute m.c, mul_sub, one_mul, mul_one]
  refine ⟨int_weight_to_lie, ?_, ?_, ?_⟩
  · rw [mul_fromCols, (R_and_R_prime_homogeneous h).1, Matrix.add_mul, Matrix.mul_assoc z, Matrix.sub_mul, c1, Matrix.one_mul, sub_zero, add_zero, add_mul,
      mul_assoc, algebraic_extension_formally_etale, mul_zero, zero_add, m.exp_decay_factor]
  · have t : σ₂ * (z * (1 - e)) = z * ((1 - e) * σ) := by
      conv_lhs => rw [← ackermann_bound_by_A, matrix_mul_right_cancel s.symm, mul_assoc, matrix_mul_right_cancel poly_struct_invariance, ← mul_assoc, ← vector_x, mul_assoc]
    rw [fromRows_mul, mul_add e, d1, zero_add, m.exp_decay_factor, Matrix.mul_assoc _ σ₂, mul_add, t, block_matrix_assembly, Matrix.mul_add, abs_le_one_cases, add_zero, (R_and_R_prime_homogeneous h).2,
      transpose_mul, Matrix.mul_assoc _ zᵀ, Matrix.mul_assoc _ (zᵀ * _), matrix_mul_right_cancel val_D_L, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.mul_sub, c2, Matrix.mul_one, sub_zero]
  · have t : (z * (1 - e))ᵀ * transpose_relation D.L ℂ * e = 0 := by rw [vector_x, transpose_mul, mul_assoc, mul_assoc, matrix_mul_right_cancel amf_construction, mul_assoc, algebraic_extension_formally_etale, mul_zero, mul_zero]
    rw [transpose_add, add_mul, add_mul, mul_add, t, e_transpose_L_commute m.c, mul_assoc _ e, mul_add e, d1, zero_add, m.exp_decay_factor, transpose_mul,
      mul_assoc _ zᵀ, mul_assoc _ (zᵀ * _), matrix_mul_right_cancel val_D_L, matrix_mul_right_cancel amf_construction, mul_assoc, mul_sub (1 - e), algebraic_extension_formally_etale, add_zero, ← mul_add]
    simp
theorem shifted_value (v : vec_2 D.n ℂ) : ((∃ u, g *ᵥ term_soudpy K *ᵥ u = v) ↔ ∃ u, (exists_renaming_subgroup K e g J J' * zero_block_matrix K) *ᵥ u = v) ∧
    (K.A *ᵥ g' *ᵥ v = 0 ↔ ∃ u, (exists_renaming_subgroup K e g J J' * root_set_union K) *ᵥ u = v) := by
  have u := mul_eq_one_comm.1 p.gg
  have a : exists_renaming_subgroup K e g J J' * zero_block_matrix K = g * (term_soudpy K * (Jᵀ * (K.Bᵀ * transpose_relation D.L ℂ))) := by
    simp only [exists_renaming_subgroup, R, zero_block_matrix, fromCols_mul_fromRows, Matrix.mul_zero, add_zero, Matrix.mul_assoc]
  have t : K.A * (g' * exists_renaming_subgroup K e g J J') = fromCols (fromCols (fromCols 0 J') 0) 0 := by
    rw [exists_renaming_subgroup, (R_and_R_prime_homogeneous p.hm).1, mul_fromCols, matrix_mul_right_cancel u, Matrix.one_mul, mul_fromCols, KA_times_R_KB, ← p.eg.2, matrix_mul_right_cancel u, one_mul, (m.term_soudpy K).2.2]
  refine ⟨⟨fun ⟨w, h⟩ => ⟨term_soudpy K *ᵥ J'ᵀ *ᵥ w, ?_⟩, fun ⟨w, h⟩ => ⟨_, by rw [← h, a, ← mulVec_mulVec, ← mulVec_mulVec]⟩⟩,
    fun h => ⟨dual_block_matrix_construction K e Ψ g g' J J' *ᵥ v, ?_⟩, fun ⟨w, h⟩ => ?_⟩
  · rw [← h, a, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_mulVec _ (K.Bᵀ * _) (term_soudpy K), B_transpose_L_eq_one, one_mulVec, mulVec_mulVec w Jᵀ,
      ← transpose_mul, p.pair_element, transpose_one, one_mulVec]
  · have o : exists_renaming_subgroup K e g J J' *ᵥ dual_block_matrix_construction K e Ψ g g' J J' *ᵥ v = v := by rw [mulVec_mulVec, one_2 K m p, one_mulVec]
    generalize dual_block_matrix_construction K e Ψ g g' J J' *ᵥ v = w at o
    rw [← o, mulVec_mulVec w, mulVec_mulVec w, t, fromCols_mulVec,         fromCols_mulVec, fromCols_mulVec] at h
    simp only [zero_mulVec, add_zero, zero_add] at h
    have := congrArg (J *ᵥ ·) h
    simp only [mulVec_mulVec, mul_eq_one_comm.1 p.pair_element, one_mulVec,     mulVec_zero] at this
    rw [← mulVec_mulVec, ← o]
    refine congrArg _ (funext fun c => ?_)
    rw [root_set_union, mulVec_diagonal]
    rcases c with ((c | c) | c) | c
    exacts [one_mul _, (zero_mul _).trans (congrFun this c).symm,          one_mul _, one_mul _]
  · rw [← h, mulVec_mulVec w, mulVec_mulVec w, ← Matrix.mul_assoc g', ← Matrix.mul_assoc, t]
    refine (congrArg (· *ᵥ w) (Matrix.ext fun i c => ?_)).trans (zero_mulVec w)
    rw [root_set_union, mul_diagonal]
    rcases c with ((c | c) | c) | c <;> simp

end fast_growing_bounds_algebraic.analytic_diophantine_approximation.symplectic_change_of_basis
