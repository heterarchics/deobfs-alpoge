module

public import Proofs.bilinear_form_spectral_bound
public import Proofs.bilinear_form_lipschitz_bounds
public import Proofs.projection_orth_decomp

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace spectral_character_approximation

open additive_combinatorics_sieve additive_combinatorics_sieve.Field entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace b_lipschitz_subadditivity

variable {h : masking_structure L} {c : ext_group_action_structure h.toExt} {p : place_type_measure_minkowski_constructions L}

theorem b_lipschitz (S : dense_embedding_data h c p) (y y' : h.W.M.F) {n : S.X} (hn : S.lub_value n = 0) :
    |S.b y n - S.b y' n| ≤ dist y y' * dist n filtration_data_field_galois_approximation.o := by
  have top_val_eq : entropy_decomposition_determinant.top_val (h.W.M.Sub Unit) = 1 := by rw [finite_strict_complete_distance.val_eq_M_val]; exact h.W.mass
  have key := (S.pair_equiv_fin_mul.g_lipschitz_and_bilinear_bound y y').2.2.2.2 n filtration_data_field_galois_approximation.o hn S.pair_equiv_fin_mul.rank_zero_eq_zero
  rw [S.pair_equiv_fin_mul.b_at_origin_is_zero, S.pair_equiv_fin_mul.b_at_origin_is_zero, sub_zero, sub_zero] at key
  exact key.trans (mul_le_mul_of_nonneg_right (entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant.proj_dist_le_dist top_val_eq y y') dist_nonneg)

theorem b_invariant_under_torsion (S : dense_embedding_data h c p) (y : h.W.M.F) {n : S.X} (hn : S.lub_value n = 0) : S.b y.is_rat_of n = S.b y n := by
  have top_val_eq : entropy_decomposition_determinant.top_val (h.W.M.Sub Unit) = 1 := by rw [finite_strict_complete_distance.val_eq_M_val]; exact h.W.mass
  have key := (S.pair_equiv_fin_mul.g_lipschitz_and_bilinear_bound y.is_rat_of y).2.2.2.2 n filtration_data_field_galois_approximation.o hn S.pair_equiv_fin_mul.rank_zero_eq_zero
  rw [S.pair_equiv_fin_mul.b_at_origin_is_zero, S.pair_equiv_fin_mul.b_at_origin_is_zero, sub_zero, sub_zero, entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant.valuation_idempotent top_val_eq, dist_self, zero_mul] at key
  have := abs_nonpos_iff.mp key
  change S.pair_equiv_fin_mul.b y.is_rat_of n = S.pair_equiv_fin_mul.b y n
  linarith

theorem b_subadditivity_error (S : dense_embedding_data h c p) {yp yh y_coord fa p₁ : h.W.M.F} {n : S.X} (hn : S.lub_value n = 0) :
    S.b yh n + S.b fa n - S.b (yh ⊞₂ fa) n -
        (2 * dist yp yh + 2 * dist y_coord fa + dist p₁ (yp ⊞₂ y_coord)) * dist n filtration_data_field_galois_approximation.o ≤
      S.b yp n + S.b y_coord n - S.b p₁ n := by
  have e1 := b_lipschitz S yp yh hn
  have e2 := b_lipschitz S y_coord fa hn
  have eval_rename_sum_inr_eq_aeval_map := b_lipschitz S p₁ (yh ⊞₂ fa) hn
  have hd : dist p₁ (yh ⊞₂ fa) ≤ dist p₁ (yp ⊞₂ y_coord) + (dist yp yh + dist y_coord fa) := by
    have := dist_triangle p₁ (yp ⊞₂ y_coord) (yh ⊞₂ fa)
    have := op_lipschitz yp y_coord yh fa
    linarith
  have quadratic_form_real_part_nonnegativity : 0 ≤ dist n filtration_data_field_galois_approximation.o := dist_nonneg
  have hm := mul_le_mul_of_nonneg_right hd quadratic_form_real_part_nonnegativity
  rw [abs_le] at e1 e2 eval_rename_sum_inr_eq_aeval_map
  nlinarith [e1.1, e1.2, e2.1, e2.2, eval_rename_sum_inr_eq_aeval_map.1, eval_rename_sum_inr_eq_aeval_map.2, hm]

theorem b_scaled_subadditivity (S : dense_embedding_data h c p) {yp yh y_coord fa F p₁ p₂ y₂ : h.W.M.F} (t ρ : ℝ≥0) (hρ : 0 < ρ)
    (h2 : yh.step_mean = 0) (h4 : fa.step_mean = 0) (hF : F.step_mean = 0) (reduction_coordinate_height_dichotomy : p₂.step_mean = 0) :
    S.b yh (S.base_point (t • F)) + S.b fa (S.base_point (t • F)) -
        t * (inner_product_form (yh ⊞₂ fa) F + norm_from_origin (yh ⊞₂ fa) ^ 2 / (2 * ρ)) -
        (2 * dist yp yh + 2 * dist y_coord fa + dist p₁ (yp ⊞₂ y_coord) + dist p₂ (p₁ ⊞₂ y₂) + 2 * dist y₂ (ρ • F)) *
          (t * norm_from_origin F) ≤
      S.b yp (S.base_point (t • F)) + S.b y_coord (S.base_point (t • F)) - (S.b p₂ (S.base_point (t • F)) - S.b y₂ (S.base_point (t • F))) := by
  have top_val_eq : entropy_decomposition_determinant.top_val (h.W.M.Sub Unit) = 1 := by rw [finite_strict_complete_distance.val_eq_M_val]; exact h.W.mass
  have hz : (yh ⊞₂ fa).step_mean = 0 := by rw [entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, h2, h4, add_zero]
  have hn : S.lub_value (S.base_point (t • F)) = 0 := (S.pair_equiv_fin_mul.g_lipschitz_and_bilinear_bound (t • F) (t • F)).2.1
  have htF : (t • F).step_mean = 0 := by rw [entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, hF, mul_zero]
  have h_rho_map : (ρ • F).step_mean = 0 := by rw [entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, hF, mul_zero]
  have hdn : dist (S.base_point (t • F)) filtration_data_field_galois_approximation.o = t * norm_from_origin F := by
    have h0 := S.pair_equiv_fin_mul.dist_projection_to_origin_eq_norm (t • F)
    rw [additive_combinatorics_sieve.zero_component_implies_identity_additive_combinatorics_sieve htF, norm_smul_nnreal] at h0
    exact h0
  have e1 : |S.b yp (S.base_point (t • F)) - S.b yh (S.base_point (t • F))| ≤ dist yp yh * (t * norm_from_origin F) := by
    rw [← hdn]; exact b_lipschitz S yp yh hn
  have e2 : |S.b y_coord (S.base_point (t • F)) - S.b fa (S.base_point (t • F))| ≤ dist y_coord fa * (t * norm_from_origin F) := by
    rw [← hdn]; exact b_lipschitz S y_coord fa hn
  have zeta_norm_bounds := dense_embedding_data.bilinear_form_difference_bound_spectral_character_approximation S t ρ hρ hF hz reduction_coordinate_height_dichotomy (entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant.step_function_component_is_zero top_val_eq y₂)
  rw [b_invariant_under_torsion S y₂ hn] at zeta_norm_bounds
  have hy₂ : dist y₂.is_rat_of (ρ • F) ≤ dist y₂ (ρ • F) := by
    have := entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant.proj_dist_le_dist top_val_eq y₂ (ρ • F)
    rwa [additive_combinatorics_sieve.zero_component_implies_identity_additive_combinatorics_sieve h_rho_map] at this
  have hd : dist p₂ ((yh ⊞₂ fa) ⊞₂ ρ • F) ≤
      dist p₂ (p₁ ⊞₂ y₂) + (dist p₁ (yp ⊞₂ y_coord) + (dist yp yh + dist y_coord fa) + dist y₂ (ρ • F)) := by
    have := dist_triangle p₂ (p₁ ⊞₂ y₂) ((yh ⊞₂ fa) ⊞₂ ρ • F)
    have := op_lipschitz p₁ y₂ (yh ⊞₂ fa) (ρ • F)
    have := dist_triangle p₁ (yp ⊞₂ y_coord) (yh ⊞₂ fa)
    have := op_lipschitz yp y_coord yh fa
    linarith
  have quadratic_form_real_part_nonnegativity : 0 ≤ (t : ℝ) * norm_from_origin F := mul_nonneg t.2 (norm_nonneg_normed_cone_structure_3 _)
  have hm := mul_le_mul_of_nonneg_left hd quadratic_form_real_part_nonnegativity
  have exponential_inverse_for_level_two := mul_le_mul_of_nonneg_left hy₂ quadratic_form_real_part_nonnegativity
  rw [abs_le] at e1 e2
  nlinarith [e1.1, e1.2, e2.1, e2.2, zeta_norm_bounds, hm, exponential_inverse_for_level_two]

end b_lipschitz_subadditivity

end spectral_character_approximation
