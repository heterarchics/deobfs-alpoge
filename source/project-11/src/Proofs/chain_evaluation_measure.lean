module

public import Proofs.martingale_approximation
public import Proofs.step_integral_homogeneity

@[expose] public section

open MeasureTheory Filter Topology Polynomial Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space valued_lattice
namespace matrix_step_filtration_foundations
variable {K : Type} [Field K] [Infinite K] {Λ : chain_threshold_structure K} {M : finite_strict_complete_distance.{0} K}

namespace evaluation_continuity_lipschitz

theorem local_degree_bot_eq_zero (s : OnePoint K) (z : M.F) : type_c.lipschitz_extension s z (⊥ : type_c Λ M) = 0 := by
  rw [← type_c.unit_submodule_map_bot, type_c.lipschitz_extension_on_trivial_submodule, step_function_structure_entropy_decomposition_determinant.step_fun_bot_equals_zero, inner_zero_right_normed_cone_structure_2]
theorem local_degree_top_eq_value (s : OnePoint K) (z : M.F) : type_c.lipschitz_extension s z (⊤ : type_c Λ M) = z.step_mean := by
  rw [← type_c.unit_submodule_map_top, type_c.lipschitz_extension_on_trivial_submodule, step_function_structure_entropy_decomposition_determinant.inner_top_eq]
theorem evaluation_meets_submodule (s : OnePoint K) (z : M.F) (x : type_c Λ M) : transcendental_extension_transcendental_valuation_approximation_2.lipschitz_extension s z (step_function_structure_entropy_decomposition_determinant.ite_one_zero x) = type_c.lipschitz_extension s z x :=
  step_function_structure_entropy_decomposition_determinant.integral_of_bottom_zero_eq_eval (local_degree_bot_eq_zero s z) x
theorem eval_smul_martingale_evaluation_projection_properties (s : OnePoint K) (z : M.F) (a : ℝ≥0) (ξ : transcendental_extension_transcendental_valuation_approximation_2 Λ M) : transcendental_extension_transcendental_valuation_approximation_2.lipschitz_extension s z (a • ξ) = a * transcendental_extension_transcendental_valuation_approximation_2.lipschitz_extension s z ξ :=
  step_function_structure_entropy_decomposition_determinant.homogeneous_orthogonal_pair_lattice_steps (local_degree_bot_eq_zero s z) a ξ

omit [Infinite K] in
def scale_chain_evaluation_continuity_lipschitz_2 (c : step_function_structure_matrix_step_filtration_foundations M) (a : ℝ) (ha : 0 < a) : step_function_structure_matrix_step_filtration_foundations M where
  step b := c.step (b / a)
  fin := c.fin.subset (range_subset_iff.2 fun _ => mem_range_self _)
  deg _ := c.deg _
  anti _ _ h := c.anti (div_le_div_of_nonneg_right h ha.le)
  left b := by
    obtain ⟨ε, hε, h⟩ := c.left (b / a)
    refine ⟨ε * a, mul_pos hε ha, fun t ht => h _ ⟨?_, div_le_div_of_nonneg_right ht.2 ha.le⟩⟩
    rw [lt_div_iff₀ ha, sub_mul, div_mul_cancel₀ _ ha.ne']
    exact ht.1
  low := c.low.elim fun b h => ⟨b * a, by rw [mul_div_cancel_right₀ _ ha.ne', h]⟩
  high := c.high.elim fun b h => ⟨b * a, by rw [mul_div_cancel_right₀ _ ha.ne', h]⟩

theorem scale_chain_measure_eq_smul (c : step_function_structure_matrix_step_filtration_foundations M) {a : ℝ≥0} (ha : 0 < a) (f : ℕ) :
    (scale_chain_evaluation_continuity_lipschitz_2 c a ha).martingale_from_chain Λ f = a • c.martingale_from_chain Λ f :=
  step_function_structure_entropy_decomposition_determinant.ext (funext fun b => (step_function_structure_entropy_decomposition_determinant.smul_step_eq_step_div ha.ne' (c.martingale_from_chain Λ f) b).symm)

omit [Infinite K] in
def step_function_chain (𝔟 : integral_element_structure M) (h : 𝔟.bdd_above_condition) : step_function_structure_matrix_step_filtration_foundations M where
  step a := if a ≤ 0 then integral_element_structure.const ⊤ else if a ≤ 1 then 𝔟 else integral_element_structure.const ⊥
  fin := (toFinite {integral_element_structure.const ⊤, 𝔟, integral_element_structure.const ⊥}).subset (range_subset_iff.2 fun a => by split_ifs <;> simp)
  deg a := by split_ifs; exacts [(integral_element_structure.const_bounded_density_zero _).1, h, (integral_element_structure.const_bounded_density_zero _).1]
  anti a b hab := by
    have top : ∀ 𝔠 : integral_element_structure M, 𝔠 ≤ integral_element_structure.const ⊤ := fun 𝔠 e => le_top.trans (integral_element_structure.const_top_eval e).ge
    have bot : ∀ 𝔠 : integral_element_structure M, integral_element_structure.const ⊥ ≤ 𝔠 := fun 𝔠 e => (integral_element_structure.const_bot_eval e).le.trans bot_le
    dsimp only
    split_ifs <;> first | exact top _ | exact bot _ | exact le_rfl | linarith
  left a := by
    rcases le_or_gt a 0 with h₀ | h₀
    · exact ⟨1, one_pos, fun t ht => by rw [ite_eq_left h₀, ite_eq_left (ht.2.trans h₀)]⟩
    rcases le_or_gt a 1 with h₁ | h₁
    · refine ⟨a, h₀, fun t ht => ?_⟩
      rw [ite_eq_right h₀.not_ge, ite_eq_left h₁, ite_eq_right (by linarith [ht.1]), ite_eq_left (ht.2.trans h₁)]
    · refine ⟨a - 1, sub_pos.2 h₁, fun t ht => ?_⟩
      rw [ite_eq_right h₀.not_ge, ite_eq_right h₁.not_ge, ite_eq_right (by linarith [ht.1]),
        ite_eq_right (by linarith [ht.1])]
  low := ⟨0, ite_eq_left le_rfl⟩
  high := ⟨2, by rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num)]⟩

theorem step_function_chain_measure_eq (𝔟 : integral_element_structure M) (h : 𝔟.bdd_above_condition) (f : ℕ) :
    (step_function_chain 𝔟 h).martingale_from_chain Λ f = step_function_structure_entropy_decomposition_determinant.ite_one_zero (type_c.gen Λ f 𝔟 h) := by
  refine transcendental_extension_transcendental_valuation_approximation_2.map_injective_martingale_evaluation_projection_properties _ _ fun s => step_function_structure_entropy_decomposition_determinant.ext (funext fun a => ?_)
  change integral_element_structure.support_pair (if a ≤ 0 then integral_element_structure.const ⊤ else if a ≤ 1 then 𝔟 else integral_element_structure.const ⊥) _ =
    ((step_function_structure_entropy_decomposition_determinant.ite_one_zero (type_c.gen Λ f 𝔟 h)).step a).1 s
  rw [step_function_structure_entropy_decomposition_determinant.indicator_step_eq_ite]
  split_ifs
  exacts [(integral_element_structure.const_eval_eq ..).trans (type_c.top_eval_is_top_complete_lattice_valuation_rank_2 s).symm, rfl, (integral_element_structure.const_eval_eq ..).trans (type_c.bot_eval_is_bot_v2 s).symm]

variable (c c' : step_function_structure_matrix_step_filtration_foundations M) (f : ℕ) (s : OnePoint K) (z z' : M.F)

omit [Infinite K] in
private theorem det_ne_zero_2 : (one_point_to_matrix_matrix_step_filtration_foundations s).det ≠ 0 := by rw [one_point_matrix_det_one_matrix_step_filtration_foundations_2]; exact one_ne_zero
omit [Infinite K] in
private theorem Q_pos : (0 : ℝ) < Λ.Q f := NNReal.coe_pos.2 (Λ.Q_pos f)

private theorem frame_evaluation_at_Z : c.lipschitz_extension (one_point_to_matrix_matrix_step_filtration_foundations (Λ.tensor_decomposition_full f s)) (Λ.Q f • z) = Λ.Q f * transcendental_extension_transcendental_valuation_approximation_2.lipschitz_extension s z (c.martingale_from_chain Λ f) := by
  rw [step_function_structure_matrix_step_filtration_foundations.evaluation_of_transformed_element_integral_step_evaluation_transform, mul_div_cancel₀ _ (Q_pos f).ne']

private theorem sqrt_norm_identity : √(c.cofinite_limit_distance c) = norm_from_origin (c.martingale_from_chain Λ f) := by
  rw [← step_function_structure_matrix_step_filtration_foundations.inner_product_of_transformed_elements (Λ := Λ) c c f, inner_self_eq_norm_sq_normed_cone_structure_2, Real.sqrt_sq (norm_nonneg_normed_cone_structure_2 _)]

private theorem distance_identity_evaluation_continuity_lipschitz : c.sqrt_combined_distance c' = dist (c.martingale_from_chain Λ f) (c'.martingale_from_chain Λ f) := by
  rw [step_function_structure_matrix_step_filtration_foundations.sqrt_combined_distance, ← step_function_structure_matrix_step_filtration_foundations.inner_product_of_transformed_elements (Λ := Λ) c c f, ← step_function_structure_matrix_step_filtration_foundations.inner_product_of_transformed_elements (Λ := Λ) c' c' f,
    ← step_function_structure_matrix_step_filtration_foundations.inner_product_of_transformed_elements (Λ := Λ) c c' f, inner_self_eq_norm_sq_normed_cone_structure_2, inner_self_eq_norm_sq_normed_cone_structure_2, ← dist_sq_formula_geodesic_square_embedding, Real.sqrt_sq dist_nonneg]

private theorem evaluation_one_point_matrix_compatibility : c.support_pair (matrix_to_pair (one_point_to_matrix_matrix_step_filtration_foundations (Λ.tensor_decomposition_full f s))) = (c.martingale_from_chain Λ f).support_pair s := by
  rw [step_function_structure_matrix_step_filtration_foundations.coercion_commutes_with_map]
  rcases one_point_matrix_entry_sign (Λ.tensor_decomposition_full f s) with e | e
  · rw [e]
  · refine step_function_structure_entropy_decomposition_determinant.ext (funext fun a => ?_)
    rw [e, ← neg_one_smul K]
    exact (c.step a).scalar_multiplication_commutes_with_evaluation _ (neg_ne_zero.2 one_ne_zero)

private theorem tendsto_cofinite_limit :
    Tendsto (fun v : OnePoint K => inner_product_form z (c.support_pair (embed_pair_at_index v))) cofinite (𝓝 (inner_product_form (transcendental_extension_transcendental_valuation_approximation_2.card_le_pow_self Λ z) (c.martingale_from_chain Λ f))) := by
  have := (transcendental_extension_transcendental_valuation_approximation_2.tendsto_map_cofinite (transcendental_extension_transcendental_valuation_approximation_2.card_le_pow_self Λ z) (c.martingale_from_chain Λ f)).comp
    (Function.LeftInverse.injective (Λ.down_up_id_one_point f)).tendsto_cofinite
  simpa only [Function.comp_def, transcendental_extension_transcendental_valuation_approximation_2.eval_of_lift, step_function_structure_matrix_step_filtration_foundations.coercion_commutes_with_map, Λ.down_up_id_one_point] using this

theorem sup_additivity_ineq : transcendental_extension_transcendental_valuation_approximation_2.lipschitz_extension s z (c.martingale_from_chain Λ f) + inner_product_form (transcendental_extension_transcendental_valuation_approximation_2.card_le_pow_self Λ z') (c.martingale_from_chain Λ f) ≤ transcendental_extension_transcendental_valuation_approximation_2.lipschitz_extension s (z ⊞₂ z') (c.martingale_from_chain Λ f) := by
  have := c.additive_inequality (det_ne_zero_2 (Λ.tensor_decomposition_full f s)) (Λ.Q f • z) (Λ.Q f • z') (tendsto_cofinite_limit (Λ := Λ) c f _)
  rw [← smul_sup_x, frame_evaluation_at_Z, frame_evaluation_at_Z, transcendental_extension_transcendental_valuation_approximation_2.lift_commutes_with_smul, bregman_smul_left, ← mul_add] at this
  exact le_of_mul_le_mul_left this (Q_pos f)

theorem bilinear_le_support : transcendental_extension_transcendental_valuation_approximation_2.lipschitz_extension s z (c.martingale_from_chain Λ f) ≤ inner_product_form z ((c.martingale_from_chain Λ f).support_pair s) := by
  have := c.evaluation_upper_bound_via_lattice_projection (det_ne_zero_2 (Λ.tensor_decomposition_full f s)) (Λ.Q f • z)
  rw [frame_evaluation_at_Z, evaluation_one_point_matrix_compatibility, bregman_smul_left] at this
  exact le_of_mul_le_mul_left this (Q_pos f)

theorem lipschitz_bilinear_diff : (transcendental_extension_transcendental_valuation_approximation_2.lipschitz_extension s z (c.martingale_from_chain Λ f) - transcendental_extension_transcendental_valuation_approximation_2.lipschitz_extension s z' (c.martingale_from_chain Λ f)) -
    (transcendental_extension_transcendental_valuation_approximation_2.lipschitz_extension s z (c'.martingale_from_chain Λ f) - transcendental_extension_transcendental_valuation_approximation_2.lipschitz_extension s z' (c'.martingale_from_chain Λ f)) ≤ dist z z' * dist (c.martingale_from_chain Λ f) (c'.martingale_from_chain Λ f) := by
  have := c.difference_of_lipschitz (det_ne_zero_2 (Λ.tensor_decomposition_full f s)) c' (Λ.Q f • z) (Λ.Q f • z')
  rw [frame_evaluation_at_Z, frame_evaluation_at_Z, frame_evaluation_at_Z, frame_evaluation_at_Z, normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure, distance_identity_evaluation_continuity_lipschitz (Λ := Λ) c c' f, ← mul_sub, ← mul_sub, ← mul_sub,
    mul_assoc] at this
  exact le_of_mul_le_mul_left this (Q_pos f)

theorem bilinear_lipschitz_norm : transcendental_extension_transcendental_valuation_approximation_2.lipschitz_extension s z (c.martingale_from_chain Λ f) - transcendental_extension_transcendental_valuation_approximation_2.lipschitz_extension s z' (c.martingale_from_chain Λ f) ≤ dist z z' * norm_from_origin (c.martingale_from_chain Λ f) := by
  have := c.difference_bound_sqrt (det_ne_zero_2 (Λ.tensor_decomposition_full f s)) (Λ.Q f • z) (Λ.Q f • z')
  rw [frame_evaluation_at_Z, frame_evaluation_at_Z, normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure, sqrt_norm_identity (Λ := Λ) c f, ← mul_sub, mul_assoc] at this
  exact le_of_mul_le_mul_left this (Q_pos f)

theorem lipschitz_bilinear : midpoint_convex_function fun z => transcendental_extension_transcendental_valuation_approximation_2.lipschitz_extension s z (c.martingale_from_chain Λ f) := fun z z' t ht => by
  have := c.is_matrix_step_filtration_foundations (det_ne_zero_2 (Λ.tensor_decomposition_full f s)) (Λ.Q f • z) (Λ.Q f • z') t ht
  rw [← normed_smul_metric_space.geodesic_smul_compat _ _ _ ht, frame_evaluation_at_Z, frame_evaluation_at_Z, frame_evaluation_at_Z, mul_left_comm, mul_left_comm t, ← mul_add] at this
  exact le_of_mul_le_mul_left this (Q_pos f)

theorem martingale_triangle_inequality_with_gaussian_weight : inner_product_form (c.martingale_from_chain Λ f) (c'.martingale_from_chain Λ f) - √(dist z z' ^ 2 + norm_from_origin (c.martingale_from_chain Λ f) ^ 2 -
    2 * (transcendental_extension_transcendental_valuation_approximation_2.lipschitz_extension s z' (c.martingale_from_chain Λ f) - transcendental_extension_transcendental_valuation_approximation_2.lipschitz_extension s z (c.martingale_from_chain Λ f))) * norm_from_origin (c'.martingale_from_chain Λ f) ≤
      transcendental_extension_transcendental_valuation_approximation_2.lipschitz_extension s z' (c'.martingale_from_chain Λ f) - transcendental_extension_transcendental_valuation_approximation_2.lipschitz_extension s z (c'.martingale_from_chain Λ f) := by
  have := (scale_chain_evaluation_continuity_lipschitz_2 c (Λ.Q f) (Λ.Q_pos f)).eval_monotonicity_ratio (det_ne_zero_2 (Λ.tensor_decomposition_full f s)) c' (Λ.Q f • z) (Λ.Q f • z')
  rw [frame_evaluation_at_Z, frame_evaluation_at_Z, frame_evaluation_at_Z, frame_evaluation_at_Z, sqrt_norm_identity (Λ := Λ) c' f, ← step_function_structure_matrix_step_filtration_foundations.inner_product_of_transformed_elements (Λ := Λ) _ _ f,
    ← step_function_structure_matrix_step_filtration_foundations.inner_product_of_transformed_elements (Λ := Λ) _ _ f, scale_chain_measure_eq_smul c (Λ.Q_pos f), eval_smul_martingale_evaluation_projection_properties, eval_smul_martingale_evaluation_projection_properties, inner_self_eq_norm_sq_normed_cone_structure_2, norm_smul_normed_cone_structure,
    bregman_smul_left, normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure] at this
  have root : ∀ d n u v : ℝ, √((Λ.Q f * d) ^ 2 + (Λ.Q f * n) ^ 2 - 2 * (Λ.Q f * (Λ.Q f * u) - Λ.Q f * (Λ.Q f * v))) =
      Λ.Q f * √(d ^ 2 + n ^ 2 - 2 * (u - v)) := fun d n u v => by
    rw [← Real.sqrt_sq (Q_pos (Λ := Λ) f).le, ← Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Q_pos f).le]
    congr 1
    ring
  rw [root, mul_assoc, ← mul_sub, ← mul_sub] at this
  exact le_of_mul_le_mul_left this (Q_pos f)

end evaluation_continuity_lipschitz
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
