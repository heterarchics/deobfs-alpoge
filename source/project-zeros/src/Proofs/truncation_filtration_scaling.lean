module
public import Proofs.step_function_transforms
import Proofs.hasse_deriv_bounds
import Proofs.step_function_convolution_2
import Proofs.projection_orth_decomp

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space
namespace matrix_step_filtration_foundations
namespace pair_valuation_existence
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {k : ℕ}

theorem sum_of_components {J : Type} [Fintype J] (x : J → M.F) : (pi_submodule x).step_mean = ∑ j, (x j).step_mean := by
  have h1 : (pi_submodule fun _ : J => (step_function_structure_entropy_decomposition_determinant.const 1 : M.F)) = step_function_structure_entropy_decomposition_determinant.const 1 := by
    refine step_function_structure_entropy_decomposition_determinant.ext (funext fun a => (step_function_props.step_eval_eq (pi_map_step_mem _) a).trans ?_)
    simp only [step_function_structure_entropy_decomposition_determinant.const_step_eq_ite]
    split_ifs <;> simp [pi_map_top, pi_bot_x]
  have h2 := pi_map_norm_sq_eq_sum (fun _ : J => (step_function_structure_entropy_decomposition_determinant.const 1 : M.F)) x
  rw [h1, step_function_structure_entropy_decomposition_determinant.pairing_const_left, one_mul] at h2
  simp [h2, step_function_structure_entropy_decomposition_determinant.pairing_const_left]

theorem sub_module_scales (q : ℕ) : top_val (M.Sub (Fin q)) = q * M.top_val := by
  have h : top_val (M.Sub (Fin q)) = finite_strict_complete_distance.is_pow_of_succ (singletons_iInf fun _ : Fin q => (⊤ : M.Sub Unit)) := by
    rw [pi_map_top]
    rfl
  rw [h, card_pi_unit_eq_sum]
  simp [finite_strict_complete_distance.top_val]

theorem additive_polynomial_basis_filtration_scaling (z : M.F) (q : ℕ) : (truncate_sequence_matrix_step_filtration_foundations z q).step_mean = (truncate_sequence_matrix_step_filtration_foundations (0 : M.F) q).step_mean + q * z.step_mean := by
  show (pi_submodule _).step_mean = (pi_submodule _).step_mean + _
  rw [sum_of_components, sum_of_components]
  simp [step_function_structure_entropy_decomposition_determinant.shift_mean_adds_constant, step_function_structure_entropy_decomposition_determinant.F_map_mean_zero, Finset.sum_add_distrib]
  ring

theorem step_shift (z : M.F) (q : ℕ) (a : ℝ) : (truncate_sequence_matrix_step_filtration_foundations z q).step a = singletons_iInf fun i : Fin q => z.step (a - (i : ℕ)) := by
  refine (step_function_props.step_eval_eq (pi_map_step_mem _) a).trans ?_
  simp only [step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate]

theorem commutes_with_polynomial_basis_filtration_scaling (z : M.F) (c : ℝ) (q : ℕ) : truncate_sequence_matrix_step_filtration_foundations (z.translate_step c) q = (truncate_sequence_matrix_step_filtration_foundations z q).translate_step c := by
  refine step_function_structure_entropy_decomposition_determinant.ext (funext fun a => ?_)
  rw [step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate, step_shift, step_shift]
  simp only [step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate, sub_right_comm]

theorem nnreal_smul_eval_comm {L : Type*} [valued_complete_lattice L] {t : ℝ≥0} (ht : t ≠ 0) (x : step_function_structure_entropy_decomposition_determinant L) (c : ℝ) :
    t • x.translate_step c = (t • x).translate_step (t * c) := by
  refine step_function_structure_entropy_decomposition_determinant.ext (funext fun a => ?_)
  rw [step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply ht, step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate, step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate, step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply ht]
  rw [sub_div, mul_div_cancel_left₀ _ (by exact_mod_cast ht)]

variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)

theorem linear_polynomial_basis_filtration_scaling (c : step_function_structure_matrix_step_filtration_foundations M) {p : K × K} (hp : p ≠ 0) (q : ℕ) : (c.truncation_submodule g hg q).step_mean = q * (c.support_pair p).step_mean := by
  rw [step_function_structure_entropy_decomposition_determinant.value_as_integral, step_function_structure_entropy_decomposition_determinant.value_as_integral, ← integral_const_mul]
  congr 1
  funext a
  have h1 : (c.truncation_submodule g hg q).step a = (c.step a).truncation_submodule g q := step_function_props.step_eval_eq _ a
  have h2 : (c.support_pair p).step a = (c.step a).support_pair p := step_function_props.step_eval_eq _ a
  have h3 : val ((c.step a).truncation_submodule g q) = q * val ((c.step a).support_pair p) := by
    show finite_strict_complete_distance.is_pow_of_succ _ = _ * finite_strict_complete_distance.is_pow_of_succ _
    rw [integral_element_structure.degree_of_group_action _ hg, integral_element_structure.norm_of_eq_step_size _ hp]
  have h4 : top_val (M.Sub Unit) = M.top_val := rfl
  rw [h1, h2, h3, sub_module_scales, h4]
  split_ifs <;> ring

include hg in
theorem basis_tail_membership (𝔟 : integral_element_structure M) {m n : ℕ} {y : Fin (m + n) → M.W} (hy : y ∈ (𝔟.truncation_submodule g (m + n)).1)
    (h : ∀ i : Fin (m + n), (i : ℕ) < n → y i = 0) :
    (fun j : Fin m => y ⟨n + j, by omega⟩) ∈ (𝔟.truncation_submodule g m).1 := by
  rw [← integral_element_structure.shift_index_identity 𝔟 hg m n]
  refine matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x.2 ?_
  convert hy using 1
  funext i
  simp only [base_tag_true, LinearMap.coe_mk, AddHom.coe_mk, poly_coeff_matrix_matrix_step_filtration_foundations, ← pow_add, Polynomial.coeff_X_pow]
  by_cases hi : (i : ℕ) < n
  · rw [h i hi]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [ite_eq_right (by omega), zero_smul]
  · rw [Finset.sum_eq_single ⟨i - n, by omega⟩ (fun j _ hj => by
      rw [ite_eq_right (fun e => hj (Fin.ext (by simp only; omega))), zero_smul]) (by simp)]
    rw [ite_eq_left (by simp only; omega), one_smul]
    congr 1
    ext
    simp only
    omega

variable [Infinite K] (D : matrix_step_function_data_structure M k) (hk : 2 ≤ k) (hoff : D.twisted_all_steps_in_complement (matrix_to_pair g)) {ξ : ℝ≥0} (hξ : (k : ℝ) - 2 ≤ ξ)
  (h0 : ξ ≠ 0)
include hk hoff hξ h0

theorem zero_plus_scaled_decomposition (q : ℕ) : truncate_sequence_matrix_step_filtration_foundations (0 : M.F) q ⊞₂ ξ⁻¹ • D.mk_step_function_data.truncation_submodule g hg q = truncate_sequence_matrix_step_filtration_foundations (ξ⁻¹ • D.mk_step_function_data.support_pair (matrix_to_pair g)) q := by
  refine step_function_structure_entropy_decomposition_determinant.convolution_eq_of_step_bound (fun a b => ?_) ?_
  · rw [matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le]
    rintro y ⟨hy0, h_alg_map_mem_2⟩
    rw [step_shift] at hy0
    rw [step_shift, pi_mem_iff_forall]
    have left_kernel_of_one_minus_eps : (ξ⁻¹ • D.mk_step_function_data.truncation_submodule g hg q).step b = (D.mk_step_function_data.step (b * ξ)).truncation_submodule g q := by
      rw [step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply (inv_ne_zero h0), NNReal.coe_inv, div_inv_eq_mul]
      exact step_function_props.step_eval_eq _ _
    rw [left_kernel_of_one_minus_eps] at h_alg_map_mem_2
    have hz : ∀ i : Fin q, (i : ℝ) < a → y i = 0 := fun i hi => by
      have := (pi_mem_iff_forall _ y).1 hy0 i
      rw [step_function_structure_entropy_decomposition_determinant.zero_step_in_distinguished_subset, ite_eq_right (by linarith), matroid_structure_entropy_decomposition_determinant_4.Sub.sub_bot_coe] at this
      exact congrFun ((Submodule.mem_bot K).1 this) ()
    obtain ⟨n, hnq, valuation_subring_matrix_transfer, lie_adjoint_and_bilinear_forms⟩ : ∃ n ≤ q, (∀ i : Fin q, (i : ℕ) < n → y i = 0) ∧
        ∀ i : Fin q, n ≤ (i : ℕ) → a ≤ n := by
      refine ⟨min ⌈a⌉₊ q, min_le_right _ _, fun i hi => hz i ?_, fun i hi => ?_⟩
      · exact Nat.lt_ceil.1 (lt_of_lt_of_le hi (min_le_left _ _))
      · rw [min_eq_left (by omega)]
        exact Nat.le_ceil a
    obtain ⟨m, rfl⟩ : ∃ m, q = m + n := ⟨q - n, by omega⟩
    have ht := basis_tail_membership hg (D.mk_step_function_data.step (b * ξ)) h_alg_map_mem_2 valuation_subring_matrix_transfer
    have hl := (pi_mem_iff_forall _ _).1 (matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le.1 (step_height_bound_under_shift D hk hg hoff (b * ξ) m) ht)
    intro i
    rw [step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply (inv_ne_zero h0), NNReal.coe_inv, div_inv_eq_mul]
    by_cases hi : (i : ℕ) < n
    · rw [valuation_subring_matrix_transfer i hi]
      exact Submodule.zero_mem _
    · have opaque_X_property_from_group_data : (n : ℝ) ≤ i := by exact_mod_cast not_lt.1 hi
      have han := lie_adjoint_and_bilinear_forms i (not_lt.1 hi)
      have hj := hl ⟨i - n, by omega⟩
      have hyi : y ⟨n + (i - n), by     omega⟩ = y i := congrArg y (Fin.ext (by simp only; omega))
      rw [hyi] at hj
      refine matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le.1 ((D.mk_step_function_data.support_pair (matrix_to_pair g)).anti ?_) hj
      simp only [Nat.cast_sub (not_lt.1 hi)]
      nlinarith
  · rw [additive_polynomial_basis_filtration_scaling, step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, linear_polynomial_basis_filtration_scaling hg D.mk_step_function_data hoff.1 q]
    exact le_of_eq (by push_cast; ring)

theorem norm_inequality_polynomial_basis_filtration_scaling (q : ℕ) (y : step_function_structure_entropy_decomposition_determinant (M.Sub (Fin q))) : inner_product_form (D.mk_step_function_data.truncation_submodule g hg q) y / ξ ≤
    inner_product_form (truncate_sequence_matrix_step_filtration_foundations (ξ⁻¹ • D.mk_step_function_data.support_pair (matrix_to_pair g)) q) y - inner_product_form (truncate_sequence_matrix_step_filtration_foundations (0 : M.F) q) y := by
  rw [← zero_plus_scaled_decomposition hg D hk hoff hξ h0 q]
  have h1 := additive_pairing y (truncate_sequence_matrix_step_filtration_foundations (0 : M.F) q) (ξ⁻¹ • D.mk_step_function_data.truncation_submodule g hg q)
  rw [inner_smul_right_normed_cone_structure] at h1
  rw [inner_symm_normed_cone_structure (D.mk_step_function_data.truncation_submodule g hg q), inner_symm_normed_cone_structure _ y, inner_symm_normed_cone_structure _ y, div_eq_inv_mul]
  push_cast at h1
  linarith

include hg in
theorem dual_norm_bound (c : step_function_structure_matrix_step_filtration_foundations M) : D.mk_step_function_data.cofinite_limit_distance c / ξ ≤ c.lipschitz_extension g (ξ⁻¹ • D.mk_step_function_data.support_pair (matrix_to_pair g)) := by
  refine ge_of_tendsto (step_function_structure_matrix_step_filtration_foundations.evaluation_tendsto hg c _) ?_
  filter_upwards [eventually_ge_atTop 1] with q hq
  have h1 := norm_inequality_polynomial_basis_filtration_scaling hg D hk hoff hξ h0 q (c.truncation_submodule g hg q)
  have h2 := step_function_structure_matrix_step_filtration_foundations.scaled_cross_discriminant_bound hg D.mk_step_function_data c q
  rw [le_div_iff₀ (by exact_mod_cast hq), div_mul_eq_mul_div, mul_comm]
  exact le_trans (by gcongr) h1

include hg in
theorem quadratic_lower_bound_polynomial_basis_filtration_scaling (hM : M.top_val = 1) (z : M.F) :
    norm_from_origin (D.mk_step_function_data.support_pair (matrix_to_pair g)).is_rat_of ^ 2 / ξ - dist z.is_rat_of (ξ⁻¹ • (D.mk_step_function_data.support_pair (matrix_to_pair g)).is_rat_of) * norm_from_origin (D.mk_step_function_data.support_pair (matrix_to_pair g)).is_rat_of
      + z.step_mean * (D.mk_step_function_data.support_pair (matrix_to_pair g)).step_mean ≤ D.mk_step_function_data.lipschitz_extension g z := by
  have hm : top_val (M.Sub Unit) = 1 := hM
  have bound_add_diophantine_approximation_bounds_7 : ∀ (x : M.F) (t : ℝ), D.mk_step_function_data.lipschitz_extension g (x.translate_step t) = D.mk_step_function_data.lipschitz_extension g x + t *
      (D.mk_step_function_data.support_pair (matrix_to_pair g)).step_mean :=
    fun x t => by
    refine tendsto_nhds_unique (step_function_structure_matrix_step_filtration_foundations.evaluation_tendsto hg D.mk_step_function_data _) ?_
    refine ((step_function_structure_matrix_step_filtration_foundations.evaluation_tendsto hg D.mk_step_function_data x).add_const _).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with q hq
    rw [commutes_with_polynomial_basis_filtration_scaling, step_function_structure_entropy_decomposition_determinant.mean_shift_linearity, linear_polynomial_basis_filtration_scaling hg D.mk_step_function_data hoff.1 q]
    field_simp
    ring
  have hct := dual_norm_bound hg D hk hoff hξ h0 D.mk_step_function_data
  rw [step_function_structure_matrix_step_filtration_foundations.self_discriminant_is_square D.mk_step_function_data hoff.1] at hct
  set h := D.mk_step_function_data.support_pair (matrix_to_pair g)
  have hw : (ξ⁻¹ • h).is_rat_of = ξ⁻¹ • h.is_rat_of := by
    rw [step_function_structure_entropy_decomposition_determinant.is_rat_of, step_function_structure_entropy_decomposition_determinant.is_rat_of, nnreal_smul_eval_comm (inv_ne_zero h0), step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous]
    congr 1
    ring
  have aux_result : norm_from_origin h ^ 2 = norm_from_origin h.is_rat_of ^ 2 + h.step_mean ^ 2 := by rw [step_function_structure_entropy_decomposition_determinant.proj_norm_sq_decomp hm]; ring
  have height_bound_with_discriminant_height_and_lattice_definitions : 0 ≤ norm_from_origin h := dist_nonneg
  have hdist : ∀ s : ℝ, dist ((ξ⁻¹ • h).translate_step s) z ^ 2 =
      dist z.is_rat_of (ξ⁻¹ • h.is_rat_of) ^ 2 + ((ξ : ℝ)⁻¹ * h.step_mean + s - z.step_mean) ^ 2 := fun s => by
    rw [step_function_structure_entropy_decomposition_determinant.dist_sq_decomposition_orthogonal_pair_lattice_steps hm, step_function_structure_entropy_decomposition_determinant.valuation_scalar_invariant hm, hw, step_function_structure_entropy_decomposition_determinant.shift_mean_adds_constant, step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, hm,
        dist_comm]
    push_cast
    ring
  set A := norm_from_origin h.is_rat_of
  set m := h.step_mean
  set μ := z.step_mean
  set d := dist z.is_rat_of (ξ⁻¹ • h.is_rat_of)
  have hA : 0 ≤ A := dist_nonneg
  have hd : 0 ≤ d := dist_nonneg
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  set ε := δ / (d + 1)
  have hε : 0 < ε := by positivity
  have h_dist_bound_28 : d * ε ≤ δ := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  have hA' : 0 < A + ε := by positivity
  set S := √((A + ε) ^ 2 + m ^ 2)
  have hS : S ^ 2 = (A + ε) ^ 2 + m ^ 2 := Real.sq_sqrt (by positivity)
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  set s := d * m / (A + ε) + μ - (ξ : ℝ)⁻¹ * m with hs
  have hlip := step_function_structure_matrix_step_filtration_foundations.sup_norm_lipschitz_z hg D.mk_step_function_data ((ξ⁻¹ • h).translate_step s) z
  rw [step_function_structure_matrix_step_filtration_foundations.self_discriminant_is_square D.mk_step_function_data hoff.1, Real.sqrt_sq height_bound_with_discriminant_height_and_lattice_definitions, bound_add_diophantine_approximation_bounds_7] at hlip
  have hD : dist ((ξ⁻¹ • h).translate_step s) z ≤ d * S / (A + ε) := by
    refine (sq_le_sq₀ dist_nonneg (by positivity)).1 (le_of_eq ?_)
    rw [hdist, div_pow, mul_pow, hS, hs]
    field_simp
    ring
  have h_aeval_in_set : norm_from_origin h ≤ S := (sq_le_sq₀ height_bound_with_discriminant_height_and_lattice_definitions hS0).1 (by rw [hS, aux_result]; nlinarith)
  have e1 : dist ((ξ⁻¹ • h).translate_step s) z * norm_from_origin h ≤ d * S / (A + ε) * S := mul_le_mul hD h_aeval_in_set height_bound_with_discriminant_height_and_lattice_definitions
      (by positivity)
  have e2 : d * S / (A + ε) * S = d * (A + ε) + d * m ^ 2 / (A + ε) := by
    rw [div_mul_eq_mul_div, mul_assoc, ← sq, hS]
    field_simp
  have eval_rename_sum_inr_eq_aeval_map : s * m = d * m ^ 2 / (A + ε) + μ * m - (ξ : ℝ)⁻¹ * m ^ 2 := by rw [hs]; ring
  have bounded_rational_projection_from_linear_map : norm_from_origin h ^ 2 / ξ = A ^ 2 / ξ + (ξ : ℝ)⁻¹ * m ^ 2 := by rw [aux_result]; ring
  linarith

end pair_valuation_existence
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
