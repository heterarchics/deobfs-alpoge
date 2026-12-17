module

public import Proofs.zmod_matrix_sum_bound
public import Proofs.projection_orth_decomp
public import Proofs.joint_measure_shifts
public import Proofs.step_function_lipschitz
public import Proofs.coprime_matrix_submodule

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant normed_smul_metric_space matrix_step_filtration_foundations

theorem norm_smul_commute {L : Type*} [valued_complete_lattice L] {t : ℝ≥0} (ht : t ≠ 0) (x : step_function_structure_entropy_decomposition_determinant L) : (t • x).is_rat_of = t • x.is_rat_of := by
  apply step_function_structure_entropy_decomposition_determinant.ext
  funext a
  simp only [step_function_structure_entropy_decomposition_determinant.is_rat_of, step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate, step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply ht, step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous]
  congr 1
  field_simp

variable {A : matroid_structure_entropy_decomposition_determinant_3}

theorem scaled_element_close {h : A.M.F} {total_rank_sum R₀ k : ℕ} (hk : 1 ≤ k) (hh : is_step_function_matrix_step_filtration_foundations h total_rank_sum) (h_matrix_eq : total_rank_sum ≤ k * R₀) :
    dist (trunc_id_of_bounded (R₀ + 1) ((k : ℝ≥0)⁻¹ • h)) ((k : ℝ≥0)⁻¹ • h) ≤ 1 := by
  have transition_matrix_existence : ((k : ℝ≥0)⁻¹) ≠ 0 := inv_ne_zero (by exact_mod_cast (show k ≠ 0 by omega))
  have h_k_le_d : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have h_rank_sum_2 : (total_rank_sum : ℝ) ≤ k * R₀ := by exact_mod_cast h_matrix_eq
  have from_membership : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have equivariant_data : ((k : ℝ≥0)⁻¹ • h).is_rat_trunc ((R₀ + 1 : ℕ) : ℝ≥0) = (k : ℝ≥0)⁻¹ • h := by
    apply step_function_structure_entropy_decomposition_determinant.ext
    funext a
    rw [step_function_structure_entropy_decomposition_determinant.restrict_step_eq_ite]
    have hs : ((k : ℝ≥0)⁻¹ • h).step a = h.step (a * k) := by
      rw [step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply transition_matrix_existence]
      congr 1
      simp [div_eq_mul_inv]
    split_ifs with h1 h2
    · rw [hs]
      refine (top_le_iff.1 ?_).symm
      rw [← hh.2.1]
      apply h.anti
      have : a ≤ -((R₀ : ℝ) + 1) := by have h_coeff_eq_5 := h1; push_cast at h_coeff_eq_5; linarith
      nlinarith
    · rfl
    · rw [hs]
      refine (le_bot_iff.1 ?_).symm
      rw [← hh.2.2]
      apply h.anti
      have : ((R₀ : ℝ) + 1) < a := by have h2' := h2; push_neg at h2'; push_cast at h2'; linarith
      nlinarith
  unfold trunc_id_of_bounded
  rw [equivariant_data, dist_comm]
  refine (step_function_structure_entropy_decomposition_determinant.approx_point_within_delta one_pos _).trans ?_
  rw [probabilistic_independence_bounds.submodule_index_one A]
  simp

theorem constant_on_nonzero {k : ℕ} (D : matrix_step_function_data_structure A.M k) {p p' : ℚ × ℚ} (hp : p ≠ 0) (hp' : p' ≠ 0) :
    norm_from_origin (D.mk_step_function_data.support_pair p).is_rat_of = norm_from_origin (D.mk_step_function_data.support_pair p').is_rat_of := by
  have hm : top_val (A.M.Sub Unit) = 1 := probabilistic_independence_bounds.submodule_index_one A
  have h1 := step_function_structure_entropy_decomposition_determinant.proj_norm_sq_decomp hm (D.mk_step_function_data.support_pair p)
  have h2 := step_function_structure_entropy_decomposition_determinant.proj_norm_sq_decomp hm (D.mk_step_function_data.support_pair p')
  rw [D.mk_step_function_data.norm_of_nonzero_pair_eq_sqrt hp, D.equals_sum hp] at h1
  rw [D.mk_step_function_data.norm_of_nonzero_pair_eq_sqrt hp', D.equals_sum hp'] at h2
  exact (pow_left_inj₀ (norm_nonneg_normed_cone_structure_3 _) (norm_nonneg_normed_cone_structure_3 _) two_ne_zero).1 (h1.trans h2.symm)

theorem norm_bounded_by_radius {k : ℕ} (D : matrix_step_function_data_structure A.M k) {p : ℚ × ℚ} (hp : p ≠ 0) : norm_from_origin (D.mk_step_function_data.support_pair p).is_rat_of ≤ D.total_rank_sum :=
  euclidean_step_telescoping_bounds.le_R (D.bound_at_infinity hp)

theorem D_bounded_by_kR0 {k : ℕ} (D : matrix_step_function_data_structure A.M k) {R₀ : ℕ} (hR : ∀ v, D.R v ≤ R₀) : D.total_rank_sum ≤ k * R₀ := by
  unfold matrix_step_function_data_structure.total_rank_sum
  calc ∑ v, D.R v ≤ ∑ _v : Fin k, R₀ := Finset.sum_le_sum fun v _ => hR v
    _ = k * R₀ := by simp

theorem step_at_most_is_top {k : ℕ} (D : matrix_step_function_data_structure A.M k) {a : ℝ} (ha : a ≤ -(D.total_rank_sum : ℝ)) : D.mk_step_function_data.step a = integral_element_structure.const ⊤ := by
  show D.make_bound_element (D.top_index a) = integral_element_structure.const ⊤
  have hc : ⌈a⌉ ≤ -(D.total_rank_sum : ℤ) := Int.ceil_le.2 (by exact_mod_cast ha)
  have hi : 2 * D.total_rank_sum < D.top_index a := by unfold matrix_step_function_data_structure.top_index; omega
  apply integral_element_structure.ext
  funext e'
  rw [integral_element_structure.const_top_eval]
  exact D.diag_eq_top_when_large hi e'

theorem step_above_is_bottom {k : ℕ} (D : matrix_step_function_data_structure A.M k) {a : ℝ} (ha : (D.total_rank_sum : ℝ) < a) : D.mk_step_function_data.step a = integral_element_structure.const ⊥ := by
  show D.make_bound_element (D.top_index a) = integral_element_structure.const ⊥
  have hc : (D.total_rank_sum : ℤ) < ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast ha)
  have hi : D.top_index a = 0 := by unfold matrix_step_function_data_structure.top_index; omega
  rw [hi]
  apply integral_element_structure.ext
  funext e'
  rw [integral_element_structure.const_bot_eval_is_bot]
  exact D.diag_zero_eq_bot e'

theorem basis_bound_le_one (𝔟 : integral_element_structure A.M) : 𝔟.rank_in_subset ≤ 1 := by
  rw [← 𝔟.norm_of_eq_step_size (p := ((1 : ℚ), (0 : ℚ))) (by simp)]
  calc finite_strict_complete_distance.is_pow_of_succ (𝔟.support_pair (1, 0)) ≤ finite_strict_complete_distance.is_pow_of_succ (⊤ : A.M.Sub Unit) := finite_strict_complete_distance.val_strictMono_x.monotone le_top
    _ = 1 := by rw [finite_strict_complete_distance.rank_top_formula, A.mass]; simp

end additive_combinatorics_sieve
