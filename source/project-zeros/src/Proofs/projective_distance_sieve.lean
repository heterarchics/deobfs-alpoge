module
public import Proofs.step_infimum_distance_metric
public import Proofs.rank_filtration_monotone
public import Proofs.step_function_matrix_poly

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

section Line
variable {K : Type} [Field K]

theorem one_point_linear_form_injective {a b : K} (hab : a ≠ 0 ∨ b ≠ 0) {x y : OnePoint K}
    (hx : a * (matrix_step_filtration_foundations.def_height_bounds_and_constructions_3 x).1 + b * (matrix_step_filtration_foundations.def_height_bounds_and_constructions_3 x).2 = 0) (hy : a * (matrix_step_filtration_foundations.def_height_bounds_and_constructions_3 y).1 + b * (matrix_step_filtration_foundations.def_height_bounds_and_constructions_3 y).2 = 0) : x = y := by
  induction x using OnePoint.rec with
  | infty =>
    induction y using OnePoint.rec with
    | infty => rfl
    | coe w =>
      exfalso
      simp [matrix_step_filtration_foundations.def_height_bounds_and_constructions_3] at hx hy
      rcases hab with h | h
      · exact h hx
      · exact h (by simpa [hx] using hy)
  | coe u =>
    induction y using OnePoint.rec with
    | infty =>
      exfalso
      simp [matrix_step_filtration_foundations.def_height_bounds_and_constructions_3] at hx hy
      rcases hab with h | h
      · exact h hy
      · exact h (by simpa [hy] using hx)
    | coe w =>
      simp [matrix_step_filtration_foundations.def_height_bounds_and_constructions_3] at hx hy
      have ha : a ≠ 0 := by
        rintro rfl
        rcases hab with h | h
        · exact h rfl
        · exact h (by simpa using hx)
      have hm : a * (u - w) = 0 := by linear_combination hx - hy
      have huw := (mul_eq_zero.1 hm).resolve_left ha
      rw [sub_eq_zero] at huw
      rw [huw]

theorem one_point_proportional_to_vector {s : OnePoint K} {q₁ q₂ : K} (hq : q₁ ≠ 0 ∨ q₂ ≠ 0)
    (h : (matrix_step_filtration_foundations.def_height_bounds_and_constructions_3 s).1 * q₂ = (matrix_step_filtration_foundations.def_height_bounds_and_constructions_3 s).2 * q₁) : ∃ c : K, c ≠ 0 ∧ matrix_step_filtration_foundations.def_height_bounds_and_constructions_3 s = c • (q₁, q₂) := by
  induction s using OnePoint.rec with
  | infty =>
    simp [matrix_step_filtration_foundations.def_height_bounds_and_constructions_3] at h
    have h1 : q₁ ≠ 0 := by
      rcases hq with hq | hq
      · exact hq
      · exact absurd h hq
    refine ⟨q₁⁻¹, inv_ne_zero h1, ?_⟩
    simp [matrix_step_filtration_foundations.def_height_bounds_and_constructions_3, h, h1]
  | coe u =>
    simp [matrix_step_filtration_foundations.def_height_bounds_and_constructions_3] at h
    have h2 : q₂ ≠ 0 := by
      intro h2
      rcases hq with hq | hq
      · exact hq (by rw [← h, h2, mul_zero])
      · exact hq h2
    refine ⟨q₂⁻¹, inv_ne_zero h2, ?_⟩
    simp only [matrix_step_filtration_foundations.def_height_bounds_and_constructions_3, OnePoint.elim_some, Prod.smul_mk, smul_eq_mul]
    ext
    · simp only
      rw [← h]
      field_simp
    · simp only
      field_simp

theorem distance_invariant_under_scaling [Infinite K] {M : finite_strict_complete_distance.{0} K} {k : ℕ} (D : matrix_step_filtration_foundations.matrix_step_function_data_structure M k) (q : K × K) {c : K} (hc : c ≠ 0) :
    D.mk_step_function_data.support_pair (c • q) = D.mk_step_function_data.support_pair q := by
  apply step_function_structure_entropy_decomposition_determinant.ext
  funext a
  simp only [matrix_step_filtration_foundations.step_function_structure_matrix_step_filtration_foundations.support_pair, step_function_props.step_eval_eq]
  exact matrix_step_filtration_foundations.integral_element_structure.smul_eq_filtration_winding_number_lattice _ q hc

theorem distance_eq_canonical_on_valid [Infinite K] {M : finite_strict_complete_distance.{0} K} {k : ℕ} (D : matrix_step_filtration_foundations.matrix_step_function_data_structure M k) {q : K × K} (hq : D.twisted_all_steps_in_complement q) :
    D.mk_step_function_data.support_pair q = D.support_pair q := by
  apply step_function_structure_entropy_decomposition_determinant.ext
  funext a
  simp only [matrix_step_filtration_foundations.step_function_structure_matrix_step_filtration_foundations.support_pair, step_function_props.step_eval_eq, D.step_map_divisor_eval hq]
  exact D.eq_map_step_submodule_rank_defects _ hq

end Line

theorem sieve_parameter_inequality {S δ r X Λ : ℝ} (hS : 100 ≤ S) (hδ : 1 / S ≤ δ) (hr0 : 0 ≤ r) (hr : r ≤ S)
    (hX : X ≤ 2 * S * (S + 6000 * S ^ 3)) (hΛ : S ^ 20 ≤ Λ) : 16 * r * X / δ ^ 2 / (1 * Λ) ≤ δ := by
  have hS0 : 0 < S := by linarith
  have h_delta_nonneg_3 : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have h_norm_nonzero : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  rw [one_mul, div_div, div_le_iff₀ (by positivity)]
  have h_iterate_bound_6 : (10 : ℝ) ^ 24 ≤ S ^ 12 := by
    calc (10 : ℝ) ^ 24 = 100 ^ 12 := by norm_num
      _ ≤ S ^ 12 := pow_le_pow_left₀ (by norm_num) hS 12
  have delta_cubed_bound : 1 ≤ S ^ 3 * δ ^ 3 := by
    have h1 : 1 ≤ S * δ := by rw [div_le_iff₀ hS0] at hδ; linarith
    calc (1 : ℝ) = 1 ^ 3 := by norm_num
      _ ≤ (S * δ) ^ 3 := pow_le_pow_left₀ (by norm_num) h1 3
      _ = S ^ 3 * δ ^ 3 := by ring
  have hrX : 16 * r * X ≤ 16 * S * (2 * S * (S + 6000 * S ^ 3)) := by
    rcases le_or_gt X 0 with h_log_height_nonneg_4 | h_log_height_nonneg_4
    · have : 16 * r * X ≤ 0 := by nlinarith
      have : 0 ≤ 16 * S * (2 * S * (S + 6000 * S ^ 3)) := by positivity
      linarith
    · have h1 : 16 * r * X ≤ 16 * S * X := by nlinarith
      have h2 : 16 * S * X ≤ 16 * S * (2 * S * (S + 6000 * S ^ 3)) := by nlinarith
      linarith
  have coefficients_realizable_as_mvpolynomials : 16 * S * (2 * S * (S + 6000 * S ^ 3)) ≤ S ^ 17 := by
    have hS2 : (1 : ℝ) ≤ S ^ 2 := by nlinarith
    have h5 : 16 * S * (2 * S * (S + 6000 * S ^ 3)) ≤ 192032 * S ^ 5 := by nlinarith [pow_pos hS0 3, pow_pos hS0 5]
    have reduction_coordinate_height_dichotomy : 192032 * S ^ 5 ≤ S ^ 12 * S ^ 5 := by nlinarith [pow_pos hS0 5]
    calc _ ≤ 192032 * S ^ 5 := h5
      _ ≤ S ^ 12 * S ^ 5 := reduction_coordinate_height_dichotomy
      _ = S ^ 17 := by ring
  have hfin : S ^ 17 ≤ δ * (δ ^ 2 * Λ) := by
    calc S ^ 17 = S ^ 20 / S ^ 3 := by rw [eq_div_iff (by positivity)]; ring
      _ ≤ Λ / S ^ 3 := by gcongr
      _ ≤ Λ * δ ^ 3 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      _ = δ * (δ ^ 2 * Λ) := by ring
  linarith

end additive_combinatorics_sieve
