module

public import Proofs.submodule_dimension_delta
public import Proofs.valued_lattice_distance
public import Proofs.affine_convexity_distance
public import Proofs.discrepancy_approximation
public import Proofs.valuation_distance_bounds
public import Proofs.step_filtration_foundations

@[expose] public section

noncomputable section

namespace spectral_character_approximation.arithmetic_geometry_heights

open entropy_decomposition_determinant entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3 entropy_decomposition_determinant.matrix_step_filtration_foundations Matrix Polynomial normed_smul_metric_space

variable {K : Type} [Field K] [Infinite K] {M : finite_strict_complete_distance.{0} K}

def shifted_step_sequence (c : step_function_structure_matrix_step_filtration_foundations M) (κ : ℝ) (pair_relation_def : ℕ) (θ : ℝ) : ℕ → integral_element_structure M :=
  fun i => c.step (κ * ((i : ℝ) - pair_relation_def - θ))

def cost_function_arithmetic_geometry_heights (c : step_function_structure_matrix_step_filtration_foundations M) (g : Matrix (Fin 2) (Fin 2) K) (κ : ℝ) (b : ℕ) (z a' : M.F) : ℝ :=
  dist z a' + √(norm_from_origin a' ^ 2 + c.cofinite_limit_distance c / κ ^ 2 - 2 * c.lipschitz_extension g a' / κ) + b

theorem shifted_step_cost_lower_bound (hM : M.top_val = 1) (c : step_function_structure_matrix_step_filtration_foundations M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    {κ : ℝ} (hκ : 0 < κ) {b pair_relation_def : ℕ} (hb : 1 ≤ b) (h_ceil_bound_13 : b ∣ 2 * pair_relation_def) {θ : ℝ} (hθ : 0 ≤ θ) (theta_shift_ne_zero : θ < b)
    (htop : ∀ x ≤ -κ * ((pair_relation_def : ℝ) - b), c.step x = integral_element_structure.const ⊤)
    (hbot : ∀ x > κ * ((pair_relation_def : ℝ) - b), c.step x = integral_element_structure.const ⊥) {z : M.F} (hz : is_step_function_matrix_step_filtration_foundations z pair_relation_def) (a' : M.F) :
    dimension_difference g pair_relation_def b (shifted_step_sequence c κ pair_relation_def θ) z ≤ cost_function_arithmetic_geometry_heights c g κ b z a' ∧
      norm_from_origin (z.translate_step pair_relation_def) ^ 2 - weighted_sum_of_multiples pair_relation_def b (shifted_step_sequence c κ pair_relation_def θ) ≤
        2 * (2 * pair_relation_def : ℕ) * cost_function_arithmetic_geometry_heights c g κ b z a' := by
  set D := cost_function_arithmetic_geometry_heights c g κ b z a' with hd_def
  set δ := dimension_difference g pair_relation_def b (shifted_step_sequence c κ pair_relation_def θ) z with hδ
  set N := weighted_sum_of_multiples pair_relation_def b (shifted_step_sequence c κ pair_relation_def θ) with hN
  set C_valuation_submodule_constructions_2 : ℝ := ((2 * pair_relation_def : ℕ) : ℝ) with h_size_bound_5
  obtain ⟨h_radius_3, epsilon_minus_one_mem, hD⟩ := distance_approximation_bounds.limit_is_lipschitz hM c hg hκ hb h_ceil_bound_13 hθ theta_shift_ne_zero htop hbot hz a'
  obtain ⟨h_eps_prop, hε2, h_log_le_transfer⟩ := distance_approximation_bounds.sqrt_sum_bound_by_sqrt_product hM c hg hκ hb h_ceil_bound_13 hθ theta_shift_ne_zero htop hbot
  have hD0 : 0 ≤ D := by
    rw [hd_def]; unfold cost_function_arithmetic_geometry_heights; positivity
  have h_bound_31 : ∀ q : ℕ, 1 ≤ q →
      dist (truncate_sequence_matrix_step_filtration_foundations (z.translate_step pair_relation_def) q) (distance_approximation_bounds.swap_sum_components c g hg hκ b pair_relation_def θ q) ≤ √(q : ℝ) * (D + h_radius_3 q) := by
    intro q hq
    have := hD q hq
    rw [hd_def]; unfold cost_function_arithmetic_geometry_heights
    exact this
  constructor
  ·
    have hlim : Filter.Tendsto (fun q : ℕ => D + h_radius_3 q + C_valuation_submodule_constructions_2 * δ / q) Filter.atTop (nhds (D + 0 + 0)) :=
      (tendsto_const_nhds.add epsilon_minus_one_mem).add (tendsto_const_div_atTop_nhds_zero_nat (C_valuation_submodule_constructions_2 * δ))
    rw [add_zero, add_zero] at hlim
    refine ge_of_tendsto hlim (Filter.eventually_atTop.2 ⟨2 * pair_relation_def + 1, fun q hq => ?_⟩)
    have integral_valued_implies_bounded_denominator : 1 ≤ q := by omega
    have hq' : (0 : ℝ) < q := by exact_mod_cast integral_valued_implies_bounded_denominator
    have hS : ((q : ℝ) - C_valuation_submodule_constructions_2) * δ ≤ √(q : ℝ) * dist (truncate_sequence_matrix_step_filtration_foundations (z.translate_step pair_relation_def) q) (distance_approximation_bounds.swap_sum_components c g hg hκ b pair_relation_def θ q) :=
      distance_approximation_bounds.main_lower_bound_dist hM c hg hκ hb h_ceil_bound_13 hθ theta_shift_ne_zero htop hbot hz (by omega)
    have hsq : √(q : ℝ) * √(q : ℝ) = q := Real.mul_self_sqrt hq'.le
    have h1 : ((q : ℝ) - C_valuation_submodule_constructions_2) * δ ≤ q * (D + h_radius_3 q) := by
      calc ((q : ℝ) - C_valuation_submodule_constructions_2) * δ ≤ √(q : ℝ) * (√(q : ℝ) * (D + h_radius_3 q)) :=
            hS.trans (mul_le_mul_of_nonneg_left (h_bound_31 q integral_valued_implies_bounded_denominator) (Real.sqrt_nonneg _))
        _ = q * (D + h_radius_3 q) := by rw [← mul_assoc, hsq]
    rw [show D + h_radius_3 q + C_valuation_submodule_constructions_2 * δ / q = ((D + h_radius_3 q) * q + C_valuation_submodule_constructions_2 * δ) / q by field_simp, le_div_iff₀ hq']
    nlinarith
  ·
    have quadratic_form_real_part_nonnegativity : 0 ≤ norm_from_origin (z.translate_step pair_relation_def) := dist_nonneg
    have hnR : norm_from_origin (z.translate_step pair_relation_def) ≤ C_valuation_submodule_constructions_2 := distance_approximation_bounds.valuation_bound_by_degree_distance_approximation_bounds hM hz
    have valuation_bound_submodule_2 : 0 ≤ N := distance_approximation_bounds.nonneg_distance_approximation_bounds _
    have hlim : Filter.Tendsto (fun q : ℕ => D + √N + (h_radius_3 q + h_eps_prop q)) Filter.atTop (nhds (D + √N + (0 + 0))) :=
      tendsto_const_nhds.add (epsilon_minus_one_mem.add hε2)
    rw [add_zero, add_zero] at hlim
    have hn : norm_from_origin (z.translate_step pair_relation_def) ≤ D + √N := by
      refine ge_of_tendsto hlim (Filter.eventually_atTop.2 ⟨1, fun q hq => ?_⟩)
      have hq' : (0 : ℝ) < √(q : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hq)
      have h_prod_in_o : dist (truncate_sequence_matrix_step_filtration_foundations (z.translate_step pair_relation_def) q) (truncate_sequence_matrix_step_filtration_foundations (0 : M.F) q) = √(q : ℝ) * norm_from_origin (z.translate_step pair_relation_def) :=
        step_distance_scaling _ _ q
      have distance_triangle_ineq := dist_triangle (truncate_sequence_matrix_step_filtration_foundations (z.translate_step pair_relation_def) q) (distance_approximation_bounds.swap_sum_components c g hg hκ b pair_relation_def θ q) (truncate_sequence_matrix_step_filtration_foundations (0 : M.F) q)
      have h2 : √(q : ℝ) * norm_from_origin (z.translate_step pair_relation_def) ≤ √(q : ℝ) * (D + √N + (h_radius_3 q + h_eps_prop q)) := by
        have := h_log_le_transfer q hq
        rw [← h_prod_in_o]
        calc _ ≤ _ := distance_triangle_ineq
          _ ≤ √(q : ℝ) * (D + h_radius_3 q) + √(q : ℝ) * (√N + h_eps_prop q) := add_le_add (h_bound_31 q hq) this
          _ = _ := by ring
      exact le_of_mul_le_mul_left h2 hq'
    have hsN : √N ^ 2 = N := Real.sq_sqrt valuation_bound_submodule_2
    have hs0 : 0 ≤ √N := Real.sqrt_nonneg N
    rcases le_or_gt (norm_from_origin (z.translate_step pair_relation_def)) (√N) with hle | hlt
    · have : norm_from_origin (z.translate_step pair_relation_def) ^ 2 ≤ N := by rw [← hsN]; exact pow_le_pow_left₀ quadratic_form_real_part_nonnegativity hle 2
      have : 0 ≤ 2 * C_valuation_submodule_constructions_2 * D := by positivity
      push_cast at this ⊢
      nlinarith
    · have hsum : norm_from_origin (z.translate_step pair_relation_def) + √N ≤ 2 * C_valuation_submodule_constructions_2 := by linarith
      have hdiff : norm_from_origin (z.translate_step pair_relation_def) - √N ≤ D := by linarith
      have hfac : norm_from_origin (z.translate_step pair_relation_def) ^ 2 - N = (norm_from_origin (z.translate_step pair_relation_def) - √N) * (norm_from_origin (z.translate_step pair_relation_def) + √N) := by
        linear_combination hsN
      have : (norm_from_origin (z.translate_step pair_relation_def) - √N) * (norm_from_origin (z.translate_step   pair_relation_def) + √N) ≤ D * (2 * C_valuation_submodule_constructions_2) :=
        mul_le_mul hdiff hsum (by linarith) hD0
      have hR : (2 : ℝ) * ((2 * pair_relation_def : ℕ) : ℝ) * D = D * (2 *        C_valuation_submodule_constructions_2) := by rw [h_size_bound_5]; ring
      rw [hR, hfac]
      exact this

end spectral_character_approximation.arithmetic_geometry_heights
