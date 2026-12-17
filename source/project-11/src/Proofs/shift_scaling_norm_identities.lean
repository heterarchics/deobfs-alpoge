module

public import Proofs.step_filtration_morphism
import Proofs.hasse_deriv_submodule_bound
import Proofs.step_function_infimum
import Proofs.orthogonal_pair_projection

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space
namespace matrix_step_filtration_foundations
namespace pair_valuation_existence
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {k : ℕ}

theorem norm_sum_eq_sum_norm {J : Type} [Fintype J] (x : J → M.F) : (pi_submodule x).step_mean = ∑ j, (x j).step_mean := by
  have one : pi_submodule (fun _ : J => (step_function_structure_entropy_decomposition_determinant.const 1 : M.F)) = step_function_structure_entropy_decomposition_determinant.const 1 := step_function_structure_entropy_decomposition_determinant.ext (funext fun a => by
    change singletons_iInf (fun _ => (step_function_structure_entropy_decomposition_determinant.const 1 : M.F).step a) = _
    simp only [step_function_structure_entropy_decomposition_determinant.const_step_eq_ite]
    split_ifs
    exacts [pi_submodule_top_eq_top, map_bot_family_eq_bot])
  simpa only [one, step_function_structure_entropy_decomposition_determinant.pairing_const_left, one_mul] using pi_submodule_dist_eq_sum (fun _ => step_function_structure_entropy_decomposition_determinant.const 1) x

theorem dim_sub_fin_eq_q_times_dim (q : ℕ) : top_val (M.Sub (Fin q)) = q * M.top_val :=
  (finite_strict_complete_distance.val_top_formula (M := M) (ι := Fin q)).trans (by rw [Fintype.card_fin])

theorem norm_shift_additive (z : M.F) (q : ℕ) : (truncate_sequence_matrix_step_filtration_foundations z q).step_mean = (truncate_sequence_matrix_step_filtration_foundations (0 : M.F) q).step_mean + q * z.step_mean := by
  simp only [truncate_sequence_matrix_step_filtration_foundations, norm_sum_eq_sum_norm, step_function_structure_entropy_decomposition_determinant.mass_add_const, step_function_structure_entropy_decomposition_determinant.mass_zero, zero_add, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, add_comm]

theorem step_of_scaled_element (z : M.F) (q : ℕ) (a : ℝ) : (truncate_sequence_matrix_step_filtration_foundations z q).step a = singletons_iInf fun i : Fin q => z.step (a - (i : ℕ)) := rfl

theorem step_shift_commutes_with (z : M.F) (c : ℝ) (q : ℕ) : truncate_sequence_matrix_step_filtration_foundations (z.bounded_shift c) q = (truncate_sequence_matrix_step_filtration_foundations z q).bounded_shift c :=
  step_function_structure_entropy_decomposition_determinant.ext (funext fun a => by simp only [step_of_scaled_element, step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate, sub_right_comm])

theorem smul_commute_monotone_retraction_generator {L : Type*} [valued_complete_lattice L] {t : ℝ≥0} (ht : t ≠ 0) (x : step_function_structure_entropy_decomposition_determinant L) (c : ℝ) :
    t • x.bounded_shift c = (t • x).bounded_shift (t * c) := step_function_structure_entropy_decomposition_determinant.ext (funext fun a => by
  rw [step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate, step_function_structure_entropy_decomposition_determinant.smul_step_eq_step_div ht, step_function_structure_entropy_decomposition_determinant.smul_step_eq_step_div ht, step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate, sub_div,
    mul_div_cancel_left₀ _ (NNReal.coe_ne_zero.2 ht)])

variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)

theorem norm_of_shifted_cocycle_eq_q_times_norm (c : step_function_structure_matrix_step_filtration_foundations M) {p : K × K} (hp : p ≠ 0) (q : ℕ) : (c.truncation_submodule g hg q).step_mean = q * (c.support_pair p).step_mean := by
  rw [step_function_structure_entropy_decomposition_determinant.integral_representation_of_value, step_function_structure_entropy_decomposition_determinant.integral_representation_of_value, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun a => ?_)
  have h₁ : val ((c.truncation_submodule g hg q).step a) = q * (c.step a).rank_in_subset := (c.step a).basis_map_formula hg q
  have h₂ : val ((c.support_pair p).step a) = (c.step a).rank_in_subset := (c.step a).pointwise_equals_global_limit hp
  simp only [h₁, h₂, dim_sub_fin_eq_q_times_dim, mul_sub, mul_ite, mul_zero]
  rfl

include hg in
theorem truncation_preserves_basis_membership (𝔟 : integral_element_structure M) {m n : ℕ} {y : Fin (m + n) → M.W} (hy : y ∈ (𝔟.truncation_submodule g (m + n)).1)
    (h : ∀ i : Fin (m + n), (i : ℕ) < n → y i = 0) :
    (fun j : Fin m => y ⟨n + j, by omega⟩) ∈ (𝔟.truncation_submodule g m).1 := by
  rw [← 𝔟.eval_X_pow_trunc hg m n, matroid_structure_entropy_decomposition_determinant_2.Sub.mem_sub_comap]
  convert hy using 1
  funext r
  simp only [mulVec_apply_x, poly_shift_matrix, ← pow_add, coeff_X_pow]
  rcases lt_or_ge (r : ℕ) n with hr | hr
  · rw [h r hr]
    exact Finset.sum_eq_zero fun j _ => by rw [ite_eq_right (by omega), zero_smul]
  · rw [Finset.sum_eq_single ⟨r - n, by omega⟩ (fun j _ hj => ?_) (by simp)]
    · simp [Nat.add_sub_cancel' hr]
    · rw [ite_eq_right fun h' => hj (Fin.ext (by simp only; omega)), zero_smul]

variable [Infinite K] (D : matrix_step_function_data_structure M k) (hk : 2 ≤ k) (hoff : D.twisted_all_steps_in_complement (matrix_to_pair g)) {ξ : ℝ≥0} (hξ : (k : ℝ) - 2 ≤ ξ)
  (h0 : ξ ≠ 0)
include hk hoff hξ h0

theorem zero_shift_plus_scaled_equals_scaled_cocycle (q : ℕ) : truncate_sequence_matrix_step_filtration_foundations (0 : M.F) q ⊞₂ ξ⁻¹ • D.mk_step_function_data.truncation_submodule g hg q = truncate_sequence_matrix_step_filtration_foundations (ξ⁻¹ • D.mk_step_function_data.support_pair (matrix_to_pair g)) q := by
  refine step_function_structure_entropy_decomposition_determinant.binary_op_characterization (fun a b y hy => ?_) ?_
  · obtain ⟨h₁, h₂⟩ := hy
    rw [step_function_structure_entropy_decomposition_determinant.smul_step_eq_step_div (inv_ne_zero h0)] at h₂
    have low : ∀ i : Fin q, ((i : ℕ) : ℝ) < a → y i = 0 := fun i hi => by
      have := (pi_sub_mem_iff (fun i : Fin q => (0 : M.F).step (a - (i : ℕ))) y).1 h₁ i
      rw [step_function_structure_entropy_decomposition_determinant.zero_step_eq_ite, ite_eq_right (by linarith)] at this
      exact congrFun this ()
    refine (pi_sub_mem_iff (fun i : Fin q => (ξ⁻¹ • D.mk_step_function_data.support_pair (matrix_to_pair g)).step (a + b - (i : ℕ))) y).2 fun i => ?_
    rcases lt_or_ge (i : ℕ) ⌈a⌉₊ with hi | hi
    · rw [low i (Nat.lt_ceil.1 hi)]
      exact zero_mem _
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (hi.trans i.2.le)
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hi
    have tail := step_height_bound_general D hk hg hoff _ m (truncation_preserves_basis_membership hg _ h₂ fun i hi => low i (Nat.lt_ceil.1 hi))
    have := (pi_sub_mem_iff _ _).1 tail ⟨j, by omega⟩
    simp only [← hj, Fin.eta] at this
    rw [step_function_structure_entropy_decomposition_determinant.smul_step_eq_step_div (inv_ne_zero h0)]
    refine (D.mk_step_function_data.support_pair (matrix_to_pair g)).anti ?_ this
    rw [NNReal.coe_inv, div_inv_eq_mul, div_inv_eq_mul, hj, Nat.cast_add]
    nlinarith [Nat.le_ceil a, ξ.coe_nonneg, mul_le_mul_of_nonneg_left hξ (Nat.cast_nonneg j)]
  · rw [norm_shift_additive, step_function_structure_entropy_decomposition_determinant.mass_smul, step_function_structure_entropy_decomposition_determinant.mass_smul, norm_of_shifted_cocycle_eq_q_times_norm hg _ hoff.1, mul_left_comm]

theorem norm_bound_shifted_cocycle (q : ℕ) (y : step_function_structure_entropy_decomposition_determinant (M.Sub (Fin q))) : inner_product_form (D.mk_step_function_data.truncation_submodule g hg q) y / ξ ≤
    inner_product_form (truncate_sequence_matrix_step_filtration_foundations (ξ⁻¹ • D.mk_step_function_data.support_pair (matrix_to_pair g)) q) y - inner_product_form (truncate_sequence_matrix_step_filtration_foundations (0 : M.F) q) y := by
  have := inner_add_le_right y (truncate_sequence_matrix_step_filtration_foundations (0 : M.F) q) (ξ⁻¹ • D.mk_step_function_data.truncation_submodule g hg q)
  rw [zero_shift_plus_scaled_equals_scaled_cocycle hg D hk hoff hξ h0, bregman_smul_right, NNReal.coe_inv, ← div_eq_inv_mul] at this
  simp only [dist_symm_normed_cone_structure _ y]
  linarith

include hg in
theorem cocycle_norm_bound_by_scaled_basis (c : step_function_structure_matrix_step_filtration_foundations M) : D.mk_step_function_data.cofinite_limit_distance c / ξ ≤ c.lipschitz_extension g (ξ⁻¹ • D.mk_step_function_data.support_pair (matrix_to_pair g)) := by
  refine ge_of_tendsto (c.ergodic_avg_limit_c hg _) ((eventually_gt_atTop 0).mono fun q hq => ?_)
  rw [le_div_iff₀ (Nat.cast_pos.2 hq), div_mul_eq_mul_div, mul_comm]
  exact (div_le_div_of_nonneg_right (D.mk_step_function_data.scaled_cross_ratio_lower_bound hg c q) ξ.coe_nonneg).trans (norm_bound_shifted_cocycle hg D hk hoff hξ h0 q _)

include hg in
theorem quadratic_bound_on_cocycle_norm (hM : M.top_val = 1) (z : M.F) :
    norm_from_origin (D.mk_step_function_data.support_pair (matrix_to_pair g)).shift_by_neg_mean ^ 2 / ξ - dist z.shift_by_neg_mean (ξ⁻¹ • (D.mk_step_function_data.support_pair (matrix_to_pair g)).shift_by_neg_mean) * norm_from_origin (D.mk_step_function_data.support_pair (matrix_to_pair g)).shift_by_neg_mean
      + z.step_mean * (D.mk_step_function_data.support_pair (matrix_to_pair g)).step_mean ≤ D.mk_step_function_data.lipschitz_extension g z := by
  refine ge_of_tendsto (D.mk_step_function_data.ergodic_avg_limit_c hg _) ((eventually_gt_atTop 0).mono fun q hq => ?_)
  have key := norm_bound_shifted_cocycle hg D hk hoff hξ h0 q ((D.mk_step_function_data.truncation_submodule g hg q).bounded_shift (-(D.mk_step_function_data.support_pair (matrix_to_pair g)).step_mean))
  have scaled_square_minus_one := norm_of_shifted_cocycle_eq_q_times_norm hg D.mk_step_function_data hoff.1 q
  have param_b_n_k_exp := D.mk_step_function_data.up_squared_equals_j_times hg q
  rw [D.mk_step_function_data.self_cross_ratio_is_square hoff.1] at param_b_n_k_exp
  set h := D.mk_step_function_data.support_pair (matrix_to_pair g)
  set H := D.mk_step_function_data.truncation_submodule g hg q
  have m0 : (H.bounded_shift (-h.step_mean)).step_mean = 0 := by rw [step_function_structure_entropy_decomposition_determinant.mass_add_const, scaled_square_minus_one, dim_sub_fin_eq_q_times_dim, hM]; ring
  have h_inner_product_eq : inner_product_form H (H.bounded_shift (-h.step_mean)) = q * norm_from_origin h.shift_by_neg_mean ^ 2 := by
    rw [step_function_structure_entropy_decomposition_determinant.pairing_add_const_left, inner_self_eq_norm_sq_normed_cone_structure_2, param_b_n_k_exp, scaled_square_minus_one, step_function_structure_entropy_decomposition_determinant.proj_norm_sq_decomposition (L := M.Sub Unit) hM]; ring
  have n0 : norm_from_origin (H.bounded_shift (-h.step_mean)) ^ 2 = q * norm_from_origin h.shift_by_neg_mean ^ 2 := by
    rw [← inner_self_eq_norm_sq_normed_cone_structure_2, step_function_structure_entropy_decomposition_determinant.pairing_add_const_right, m0, h_inner_product_eq, mul_zero, add_zero]
  have realized_L_lipschitz := bregman_one_sided_lipschitz (H.bounded_shift (-h.step_mean)) (truncate_sequence_matrix_step_filtration_foundations (ξ⁻¹ • h.shift_by_neg_mean) q) (truncate_sequence_matrix_step_filtration_foundations z.shift_by_neg_mean q)
  have bound : norm_from_origin (H.bounded_shift (-h.step_mean)) * dist (truncate_sequence_matrix_step_filtration_foundations (ξ⁻¹ • h.shift_by_neg_mean) q) (truncate_sequence_matrix_step_filtration_foundations z.shift_by_neg_mean q) =
      q * (dist z.shift_by_neg_mean (ξ⁻¹ • h.shift_by_neg_mean) * norm_from_origin h.shift_by_neg_mean) := by
    refine (sq_eq_sq₀ (mul_nonneg (norm_nonneg_normed_cone_structure_2 _) dist_nonneg)
      (mul_nonneg q.cast_nonneg (mul_nonneg dist_nonneg (norm_nonneg_normed_cone_structure_2 _)))).1 ?_
    rw [mul_pow, n0, iterate_dist_sq_scaling, dist_comm]; ring
  have e₁ : inner_product_form (H.bounded_shift (-h.step_mean)) (truncate_sequence_matrix_step_filtration_foundations (ξ⁻¹ • h.shift_by_neg_mean) q) = inner_product_form (truncate_sequence_matrix_step_filtration_foundations (ξ⁻¹ • h) q) (H.bounded_shift (-h.step_mean)) := by
    rw [step_function_structure_entropy_decomposition_determinant.shift_by_neg_mean, smul_commute_monotone_retraction_generator (inv_ne_zero h0), step_shift_commutes_with, step_function_structure_entropy_decomposition_determinant.pairing_add_const_left, m0, mul_zero, add_zero,
      dist_symm_normed_cone_structure]
  have e₂ : inner_product_form (H.bounded_shift (-h.step_mean)) (truncate_sequence_matrix_step_filtration_foundations z.shift_by_neg_mean q) = inner_product_form (truncate_sequence_matrix_step_filtration_foundations z q) H - h.step_mean * (truncate_sequence_matrix_step_filtration_foundations z q).step_mean := by
    rw [step_function_structure_entropy_decomposition_determinant.shift_by_neg_mean, step_shift_commutes_with, step_function_structure_entropy_decomposition_determinant.pairing_add_const_left, m0, mul_zero, add_zero, step_function_structure_entropy_decomposition_determinant.pairing_add_const_right, dist_symm_normed_cone_structure]; ring
  rw [bound, e₁, e₂, norm_shift_additive] at realized_L_lipschitz
  rw [h_inner_product_eq, step_function_structure_entropy_decomposition_determinant.pairing_add_const_left (truncate_sequence_matrix_step_filtration_foundations 0 q), mul_div_assoc] at key
  rw [le_div_iff₀ (Nat.cast_pos.2 hq)]
  linarith

end pair_valuation_existence
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
