module
public import Proofs.mapped_step_submodule
import Proofs.step_join_preservation
import Proofs.submodule_step_bound
import Proofs.frobenius_submodule_bound
import Proofs.cocycle_truncation
import Proofs.trunc_coeff_matrix

@[expose] public section

noncomputable section

namespace spectral_character_approximation.arithmetic_geometry_heights.distance_approximation_bounds.step_function_submodule_bounds.step_function_ceil_properties

open entropy_decomposition_determinant entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3 entropy_decomposition_determinant.matrix_step_filtration_foundations Matrix Polynomial normed_smul_metric_space

variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

theorem le_nat_iff_ceil_le_nat (a : ℝ) (m : ℕ) : a ≤ (m : ℝ) ↔ ((⌈a⌉ : ℤ) : ℝ) ≤ (m : ℝ) := by
  have h1 : ((m : ℤ) : ℝ) = (m : ℝ) := Int.cast_natCast m
  rw [← h1, Int.cast_le, Int.ceil_le]

theorem le_int_iff_ceil_le_int (a : ℝ) (m : ℤ) : a ≤ (m : ℝ) ↔ ((⌈a⌉ : ℤ) : ℝ) ≤ (m : ℝ) := by
  rw [Int.cast_le, Int.ceil_le]

theorem step_function_of_nat_vector (q : ℕ) (a : ℝ) :
    (truncate_sequence_matrix_step_filtration_foundations (0 : M.F) q).step a = singletons_iInf fun j : Fin q => if a ≤ ((j : ℕ) : ℝ) then ⊤ else ⊥ := by
  simp only [truncate_sequence_matrix_step_filtration_foundations, pi_submodule, step_function_props.step_eval_eq, step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate, step_function_structure_entropy_decomposition_determinant.zero_step_in_distinguished_subset, sub_nonpos]

theorem step_eq_at_ceil_step_function_evaluation_ceil_2 (q : ℕ) (a : ℝ) :
    (truncate_sequence_matrix_step_filtration_foundations (0 : M.F) q).step a = (truncate_sequence_matrix_step_filtration_foundations (0 : M.F) q).step ((⌈a⌉ : ℤ) : ℝ) := by
  rw [step_function_of_nat_vector, step_function_of_nat_vector]
  simp only [le_nat_iff_ceil_le_nat a]

theorem floor_expression_formula (κ : ℝ) (b pair_relation_def : ℕ) (θ x : ℝ) :
    floor_shift_function κ b pair_relation_def θ x = (((b : ℤ) * ⌊(x / κ + pair_relation_def + θ) / b⌋ : ℤ) : ℝ) := by
  unfold floor_shift_function
  push_cast
  ring

theorem step_as_supremum_of_weighted_values (c : step_function_structure_matrix_step_filtration_foundations M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {κ : ℝ} (hκ : 0 < κ)
    (b pair_relation_def : ℕ) (θ : ℝ) (q : ℕ) (a : ℝ) :
    (evaluated_family_in_kernel c g hg hκ b pair_relation_def θ q).step a = ⨆ t ∈ {t | a ≤ floor_shift_function κ b pair_relation_def θ t}, (c.step t).truncation_submodule g q := by
  simp only [evaluated_family_in_kernel, step_function_structure_entropy_decomposition_determinant.comp_step_formula, step_function_structure_matrix_step_filtration_foundations.truncation_submodule, step_function_props.step_eval_eq]

theorem step_depends_only_on_ceil_step_function_ceil_properties (c : step_function_structure_matrix_step_filtration_foundations M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {κ : ℝ} (hκ : 0 < κ)
    (b pair_relation_def : ℕ) (θ : ℝ) (q : ℕ) (a : ℝ) :
    (evaluated_family_in_kernel c g hg hκ b pair_relation_def θ q).step a = (evaluated_family_in_kernel c g hg hκ b pair_relation_def θ q).step ((⌈a⌉ : ℤ) : ℝ) := by
  rw [step_as_supremum_of_weighted_values, step_as_supremum_of_weighted_values]
  simp only [Set.mem_setOf_eq, floor_expression_formula, le_int_iff_ceil_le_int a]

end spectral_character_approximation.arithmetic_geometry_heights.distance_approximation_bounds.step_function_submodule_bounds.step_function_ceil_properties

namespace spectral_character_approximation.arithmetic_geometry_heights.distance_approximation_bounds.step_function_submodule_bounds

open entropy_decomposition_determinant entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3 entropy_decomposition_determinant.matrix_step_filtration_foundations Matrix Polynomial normed_smul_metric_space

variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

theorem step_depends_only_on_ceil (c : step_function_structure_matrix_step_filtration_foundations M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {κ : ℝ} (hκ : 0 < κ)
    (b pair_relation_def : ℕ) (θ : ℝ) (q : ℕ) (a : ℝ) :
    (swap_sum_components c g hg hκ b pair_relation_def θ q).step a = (swap_sum_components c g hg hκ b pair_relation_def θ q).step ((⌈a⌉ : ℤ) : ℝ) :=
  step_rounding_join_preservation.step_rounding_preserved_under_join (step_function_ceil_properties.step_eq_at_ceil_step_function_evaluation_ceil_2 q) (step_function_ceil_properties.step_depends_only_on_ceil_step_function_ceil_properties c hg hκ b pair_relation_def θ q) a

theorem step_lower_bound_by_discrete_sum (c : step_function_structure_matrix_step_filtration_foundations M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    {κ : ℝ} (hκ : 0 < κ) {b pair_relation_def : ℕ} (hb : 1 ≤ b) (h_ceil_bound_13 : b ∣ 2 * pair_relation_def) {θ : ℝ} (hθ : 0 ≤ θ) (theta_shift_ne_zero : θ < b)
    (htop : ∀ x ≤ -κ * ((pair_relation_def : ℝ) - b), c.step x = integral_element_structure.const ⊤) {q n : ℕ} (hn : 2 * pair_relation_def ≤ n) (hnq : n ≤ q) :
    mapped_submodule_with_step q pair_relation_def (n - 2 * pair_relation_def) (submodule_from_matrix_and_basis g pair_relation_def b (fun i => c.step (κ * ((i : ℝ) - pair_relation_def - θ)))) ≤
      (swap_sum_components c g hg hκ b pair_relation_def θ q).step (n : ℝ) := by
  have h_nonneg_expression : κ ≠ 0 := hκ.ne'
  have h_exponent_pos : (0 : ℝ) < b := by exact_mod_cast Nat.lt_of_lt_of_le Nat.one_pos hb
  have hxi : ∀ t x : ℝ, x ≤ floor_shift_function κ b pair_relation_def θ t → (c.step t).truncation_submodule g q ≤ (evaluated_family_in_kernel c g hg hκ b pair_relation_def θ q).step x := by
    intro t x hx
    rw [step_function_ceil_properties.step_as_supremum_of_weighted_values]
    exact le_iSup₂_of_le t hx le_rfl
  have floor_shift_eq_b : floor_shift_function κ b pair_relation_def θ (-κ * ((pair_relation_def : ℝ) - b)) = b := by
    unfold floor_shift_function
    rw [neg_mul, neg_div, mul_div_cancel_left₀ _ h_nonneg_expression]
    have h2 : ⌊(-((pair_relation_def : ℝ) - b) + pair_relation_def + θ) / b⌋ = 1 := by
      rw [Int.floor_eq_iff]
      refine ⟨?_, ?_⟩
      · rw [Int.cast_one, le_div_iff₀ h_exponent_pos]; linarith
      · rw [Int.cast_one, div_lt_iff₀ h_exponent_pos]; linarith
    rw [h2]
    push_cast
    ring
  have h_step_eq_top : ∀ x : ℝ, x < 0 → (evaluated_family_in_kernel c g hg hκ b pair_relation_def θ q).step x = ⊤ := by
    intro x hx
    refine top_unique ?_
    have h := hxi (-κ * ((pair_relation_def : ℝ) - b)) x (by rw [floor_shift_eq_b]; linarith)
    rwa [htop _ le_rfl, cocycle_rotation_degree_bounds.const_theta_identity hg, pi_map_top] at h
  have h_pos_zero_two : ∀ i ∈ multiples_up_to_bound pair_relation_def b, i ≤ 2 * pair_relation_def ∧ floor_shift_function κ b pair_relation_def θ (κ * ((i : ℝ) - pair_relation_def - θ)) = i := by
    intro i hi
    simp only [multiples_up_to_bound, Finset.mem_image, Finset.mem_Icc] at hi
    obtain ⟨k, ⟨_, transfer_prop_a⟩, rfl⟩ := hi
    refine ⟨?_, ?_⟩
    · calc k * b ≤ (2 * pair_relation_def / b) * b := Nat.mul_le_mul_right _ transfer_prop_a
        _ ≤ 2 * pair_relation_def := Nat.div_mul_le_self _ _
    · unfold floor_shift_function
      rw [mul_div_cancel_left₀ _ h_nonneg_expression]
      have h3 : (((k * b : ℕ) : ℝ) - pair_relation_def - θ + pair_relation_def + θ) / b = (k : ℝ) := by
        rw [div_eq_iff h_exponent_pos.ne']
        push_cast
        ring
      rw [h3, Int.floor_natCast]
      push_cast
      ring
  have hU : (truncate_sequence_matrix_step_filtration_foundations (0 : M.F) q).step (n : ℝ) ≤ (swap_sum_components c g hg hκ b pair_relation_def θ q).step (n : ℝ) := by
    show _ ≤ (truncate_sequence_matrix_step_filtration_foundations (0 : M.F) q ⊞₂ evaluated_family_in_kernel c g hg hκ b pair_relation_def θ q).step (n : ℝ)
    rw [step_function_structure_entropy_decomposition_determinant.add_step_in_D]
    refine le_iInf₂ fun c' hc' => le_iSup_of_le (n : ℝ) ?_
    rw [h_step_eq_top (c' - n) (by simp only [Set.mem_Iio] at hc'; linarith), inf_top_eq]
  have hV : ∀ i ∈ multiples_up_to_bound pair_relation_def b, ((c.step (κ * ((i : ℝ) - pair_relation_def - θ))).truncation_submodule g i).map
      (poly_coeff_matrix_matrix_step_filtration_foundations ((X : K[X]) ^ (n - i)) i q) ≤ (swap_sum_components c g hg hκ b pair_relation_def θ q).step (n : ℝ) := by
    intro i hi
    obtain ⟨norm_inv_two_i_complex_le_one, hri⟩ := h_pos_zero_two i hi
    have opaque_X_property_from_group_data : i ≤ n := norm_inv_two_i_complex_le_one.trans hn
    have left_kernel_of_one_minus_eps := bottom_submodule_matrix_step_bounds.matrix_basis_map_bound (c.step (κ * ((i : ℝ) - pair_relation_def - θ))) hg opaque_X_property_from_group_data hnq
    have hC := submodule_map_step_bound.map_submodule_bound ((c.step (κ * ((i : ℝ) - pair_relation_def - θ))).truncation_submodule g i) (n - i) q
    have complement_exists_2 : (truncate_sequence_matrix_step_filtration_foundations (0 : M.F) q).step (n : ℝ) ≤ (truncate_sequence_matrix_step_filtration_foundations (0 : M.F) q).step ((n - i : ℕ) : ℝ) :=
      (truncate_sequence_matrix_step_filtration_foundations (0 : M.F) q).anti (by push_cast [opaque_X_property_from_group_data]; linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)])
    have hJC : (c.step (κ * ((i : ℝ) - pair_relation_def - θ))).truncation_submodule g q ⊓ (truncate_sequence_matrix_step_filtration_foundations (0 : M.F) q).step ((n - i : ℕ) : ℝ) ≤
        (swap_sum_components c g hg hκ b pair_relation_def θ q).step (n : ℝ) := by
      show _ ≤ (truncate_sequence_matrix_step_filtration_foundations (0 : M.F) q ⊞₂ evaluated_family_in_kernel c g hg hκ b pair_relation_def θ q).step (n : ℝ)
      rw [step_function_structure_entropy_decomposition_determinant.add_step_in_D]
      refine le_iInf₂ fun c' hc' => le_iSup_of_le ((n - i : ℕ) : ℝ) ?_
      rw [inf_comm]
      refine inf_le_inf_left _ (hxi _ _ ?_)
      rw [hri]
      simp only [Set.mem_Iio] at hc'
      push_cast [opaque_X_property_from_group_data]
      linarith
    calc _ ≤ ((truncate_sequence_matrix_step_filtration_foundations (0 : M.F) q).step (n : ℝ) ⊔ (c.step (κ * ((i : ℝ) - pair_relation_def - θ))).truncation_submodule g q) ⊓
          (truncate_sequence_matrix_step_filtration_foundations (0 : M.F) q).step ((n - i : ℕ) : ℝ) := le_inf (left_kernel_of_one_minus_eps.trans (le_of_eq (sup_comm _ _))) hC
      _ = (truncate_sequence_matrix_step_filtration_foundations (0 : M.F) q).step (n : ℝ) ⊔ (c.step (κ * ((i : ℝ) - pair_relation_def - θ))).truncation_submodule g q ⊓
          (truncate_sequence_matrix_step_filtration_foundations (0 : M.F) q).step ((n - i : ℕ) : ℝ) := sup_inf_assoc_of_le _ complement_exists_2
      _ ≤ _ := sup_le hU hJC
  unfold mapped_submodule_with_step
  rw [Nat.sub_add_cancel hn]
  refine sup_le ?_ hU
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.map_le_comap_iff]
  unfold submodule_from_matrix_and_basis
  refine iSup₂_le fun i hi => ?_
  have norm_inv_two_i_complex_le_one := (h_pos_zero_two i hi).1
  rw [← matroid_structure_entropy_decomposition_determinant_4.Sub.map_le_comap_iff, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp,
    cocycle_rotation_degree_bounds.trunc_mul_trunc_eq_trunc_product _ (by rw [natDegree_X_pow]; omega), ← pow_add,
    show n - 2 * pair_relation_def + (2 * pair_relation_def - i) = n - i by omega]
  exact hV i hi

end spectral_character_approximation.arithmetic_geometry_heights.distance_approximation_bounds.step_function_submodule_bounds
