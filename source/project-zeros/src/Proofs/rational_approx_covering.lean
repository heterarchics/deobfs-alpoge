module
public import Proofs.field_element_sum
public import Proofs.covering_contraction
public import Proofs.projection_contraction_props
public import Proofs.reduction_map_monotonicity
public import Proofs.kernel_equivariance_local
public import Proofs.convex_sum_pairing_bounds
import Proofs.ball_truncation_lattice
import Proofs.sup_convolution_approximation

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.normed_smul_metric_space additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : main_construction_data_additive_combinatorics_sieve L)

theorem main_construction_data_additive_combinatorics_sieve.approximation_sequence.smul {x : w.W.M.F} {R B e : ℝ} (h : w.approximation_sequence x R B e) (c : ℝ≥0) :
    w.approximation_sequence (c • x) (c * R) (c * B) (c * e) := by
  obtain ⟨y, hy, hd⟩ := h
  refine ⟨c • y, hy.smul c, ?_⟩
  rw [normed_smul_metric_space.dist_smul_nnreal]
  exact mul_le_mul_of_nonneg_left hd c.coe_nonneg

theorem main_construction_data_additive_combinatorics_sieve.approximation_sequence.g {x : w.W.M.F} {R B e : ℝ} (h : w.approximation_sequence x R B e) (g : equiv_relabeling_as_monodromy_matrix) : w.approximation_sequence (g • x) R B e := by
  obtain ⟨y, hy, hd⟩ := h
  exact ⟨g • y, main_construction_data_additive_combinatorics_sieve.IsRat.g w hy g, by rw [_root_.dist_smul]; exact hd⟩

theorem bound_from_dim {x : path_x pair_index_type_entropy_decomposition_determinant} (hx : x.is_admissible_path_admissible_path_inner_product) {N e : ℝ} (hN : 1 ≤ N) (he : 0 < e) (he1 : e ≤ 1)
    (hn : norm_from_origin (w.W.F x) ≤ N) : w.approximation_sequence (w.W.F x) (10 * N ^ 2 / e) (w.supported_by_K_only * (N + 1)) e := by
  set z := w.W.F x
  have norm_nonneg_z : z.step_mean = 0 := (w.W.F_d_vanishes hx).1
  have hm : top_val (w.W.M.Sub Unit) = 1 := by rw [finite_strict_complete_distance.val_eq_M_val]; exact w.W.mass
  have supported_by_k_3 : 0 ≤ w.supported_by_K_only := le_trans (by positivity) (main_construction_data_additive_combinatorics_sieve.card_D_le_bound w)
  have hδ : (0 : ℝ) < e / 4 := by positivity
  have valuation_bound_submodule_2 : 0 < N := by linarith
  have h_poly_coeff_nonneg : (0 : ℝ) ≤ 7 * N ^ 2 / e := by positivity
  set a : ℝ≥0 := ⟨7 * N ^ 2 / e, h_poly_coeff_nonneg⟩
  have h_ceil_bound_11 : (a : ℝ) = 7 * N ^ 2 / e := rfl
  have ha0 : (0 : ℝ≥0) < a := by
    rw [← NNReal.coe_pos, h_ceil_bound_11]; positivity
  set u := (z.quantize_step (e / 4) 0 hδ).is_rat_trunc a
  obtain ⟨hfin, hD⟩ := w.entropy_admissible.scaled_cycle x (e / 4) 0 hδ a hx
  have h1 : dist u (z.is_rat_trunc a) ≤ e / 4 := by
    have hl := (step_function_structure_entropy_decomposition_determinant.clamp_operator_lipschitz a).dist_le_mul (z.quantize_step (e / 4) 0 hδ) z
    have hr := step_function_structure_entropy_decomposition_determinant.approx_point_within_delta hδ (θ := 0) z
    rw [hm, Real.sqrt_one, mul_one] at hr
    simp only [NNReal.coe_one, one_mul] at hl
    calc dist u (z.is_rat_trunc a) ≤ dist (z.quantize_step (e / 4) 0 hδ) z := hl
      _ = dist z (z.quantize_step (e / 4) 0 hδ) := dist_comm _ _
      _ ≤ e / 4 := hr
  have h2 : dist z (z.is_rat_trunc a) ≤ 4 * e / 7 := by
    have hc := (W_F_satisfies (W := w.W) hx).trunc_dist_sq_bound hn ha0 (k := 2) (by norm_num)
    have boolean_component_weight : (a : ℝ) ^ 2 * (2 * (2 : ℕ) * N ^ 2 / (a : ℝ) ^ 2) ^ 2 = (4 * e / 7) ^ 2 := by
      rw [h_ceil_bound_11]; field_simp; ring
    rw [boolean_component_weight] at hc
    nlinarith [dist_nonneg (x := z) (y := z.is_rat_trunc a)]
  have hdu : dist u z ≤ e / 4 + 4 * e / 7 := by
    calc dist u z ≤ dist u (z.is_rat_trunc a) + dist (z.is_rat_trunc a) z := dist_triangle _ _ _
      _ ≤ e / 4 + 4 * e / 7 := by rw [dist_comm (z.is_rat_trunc a) z]; linarith
  obtain ⟨hc1, norm_inv_two_complex_le_one⟩ := proj_dist_le_dist hm u norm_nonneg_z
  have h_ratio_bound_6 : e ≤ 3 * N ^ 2 / e := by
    rw [le_div_iff₀ he]; nlinarith
  refine ⟨u.is_rat_of, (Ext.IsRat.is_rat_of hfin (trunc_satisfies_truncation_predicate a _)).mono ?_ ?_, ?_⟩
  · rw [h_ceil_bound_11]
    have : |u.step_mean| ≤ e := by linarith
    have eval_sum_result : 7 * N ^ 2 / e + 3 * N ^ 2 / e = 10 * N ^ 2 / e := by ring
    linarith
  · have : norm_from_origin z + e / 4 ≤ N + 1 := by linarith
    exact le_trans hD (mul_le_mul_of_nonneg_left this supported_by_k_3)
  · linarith

theorem local_field_predicate_bound {Γ : Type} {Z : product_finite_type → Γ} (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z) {N e : ℝ} (hN : 1 ≤ N) (he : 0 < e) (he1 : e ≤ 1)
    (hH : H Z ≤ N ^ 2) : w.approximation_sequence (kernel_quotient_path_construction w.W Z) (10 * N ^ 2 / e) (w.supported_by_K_only * (N + 1)) e := by
  have hn : norm_from_origin (kernel_quotient_path_construction w.W Z) ≤ N := by
    have h2 := norm_sq_W_eq_H (W := w.W) one_point_weighted_sum_probabilistic_independence_bounds
    have h0 := norm_nonneg_normed_cone_structure_3 (kernel_quotient_path_construction w.W Z)
    nlinarith
  exact bound_from_dim w (kernel_quotient_valid one_point_weighted_sum_probabilistic_independence_bounds) hN he he1 hn

theorem bracket_predicate_bound (B : partition_block) {N e : ℝ} (hN : 1 ≤ N) (he : 0 < e) (he1 : e ≤ 1)
    (hn : norm_from_origin (B.tag_negate w.W) ≤ N) :
    w.approximation_sequence (B.tag_negate w.W) (10 * N ^ 2 / e) (w.supported_by_K_only * (N + 1)) e := by
  have hneg : B.tag_negate w.W = B.g • w.W.F (path_x.transcendence_degree ⊤ B.I) := rfl
  have hg : norm_from_origin (B.g • w.W.F (path_x.transcendence_degree ⊤ B.I)) = norm_from_origin (w.W.F (path_x.transcendence_degree ⊤ B.I)) := by
    have h := _root_.dist_smul B.g (w.W.F (path_x.transcendence_degree ⊤ B.I)) (0 : w.W.M.F)
    rw [smul_zero_eq_zero_indexed_family_kernel_3] at h
    exact h
  have hn' : norm_from_origin (w.W.F (path_x.transcendence_degree ⊤ B.I)) ≤ N := by rw [← hg, ← hneg]; exact hn
  rw [hneg]
  exact main_construction_data_additive_combinatorics_sieve.approximation_sequence.g w (bound_from_dim w (top_level_finset_satisfies_property B.I) hN he he1 hn') B.g

theorem weighted_sum_commutes_with_rescaling (p : place_type_measure_minkowski_constructions L) {ι : Type} [Fintype ι] {Γ : ι → Type} {Z : ∀ j, product_finite_type → Γ j} (one_point_weighted_sum_probabilistic_independence_bounds : mutually_independent Z)
    (hL : ∀ j, Loc (Z j)) (t : ι → ℝ≥0) : w.field_map p (matrix_patch w.W Z t) = matrix_patch (w.A.res p.1.P) Z t := by
  classical
  set W := w.W
  set ζ := matrix_patch W Z t
  set μ := matrix_patch (w.A.res p.1.P) Z t
  have hKL : ∃ α : L, α ≠ 0 ∧ α ≠ 1 := ⟨2, two_ne_zero, by norm_num⟩
  have hKP : ∃ α : algebraic_closure_zmod p.1.P, α ≠ 0 ∧ α ≠ 1 := by
    obtain ⟨α, hα⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset (algebraic_closure_zmod p.1.P))
    exact ⟨α, fun h => hα (by simp [h]), fun h => hα (by simp [h])⟩
  have h_kernel_bound_2 : ∀ j, w.field_map p (kernel_quotient_path_construction W (Z j)) = kernel_quotient_path_construction (w.A.res p.1.P) (Z j) := fun j =>
    masking_structure.res_map_compatibility w.tomasking_structure p _ (kernel_quotient_valid (hL j))
  have hnr : ∀ y : W.M.F, norm_from_origin (w.field_map p y) = norm_from_origin y := fun y => (masking_structure.restriction_preserves_invariants w.tomasking_structure p y).2
  have hζ : norm_from_origin ζ ^ 2 = ∑ j, (t j : ℝ) * t j * H (Z j) := by
    rw [← norm_sq_eq_sq_norm]; exact pairing_of_weighted_sums_formula W hKL one_point_weighted_sum_probabilistic_independence_bounds hL t t
  have hμ : norm_from_origin μ ^ 2 = ∑ j, (t j : ℝ) * t j * H (Z j) := by
    rw [← norm_sq_eq_sq_norm]; exact pairing_of_weighted_sums_formula (w.A.res p.1.P) hKP one_point_weighted_sum_probabilistic_independence_bounds hL t t
  have hj : ∀ j, inner_product_form ζ (kernel_quotient_path_construction W (Z j)) = t j * H (Z j) := by
    intro j
    have h := pairing_of_weighted_sums_formula W hKL one_point_weighted_sum_probabilistic_independence_bounds hL t (Pi.single j 1)
    rw [weighted_sum_single_index, one_smul] at h
    rw [h, Finset.sum_eq_single j]
    · simp
    · intro i _ hi; simp [hi]
    · simp
  have hip : ∑ j, (t j : ℝ) * t j * H (Z j) ≤ inner_product_form (w.field_map p ζ) μ := by
    calc ∑ j, (t j : ℝ) * t j * H (Z j) = ∑ j, (t j : ℝ) * inner_product_form ζ (kernel_quotient_path_construction W (Z j)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hj]; ring
      _ ≤ ∑ j, (t j : ℝ) * inner_product_form (w.field_map p ζ) (w.field_map p (kernel_quotient_path_construction W (Z j))) :=
          Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (reduction_data_field_valuation_galois.integral_monotone_in_distance (w.res p) _ _) (t j).coe_nonneg
      _ = ∑ j, inner_product_form (w.field_map p ζ) (t j • kernel_quotient_path_construction (w.A.res p.1.P) (Z j)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [h_kernel_bound_2 j, inner_smul_right_normed_cone_structure]
      _ ≤ inner_product_form (w.field_map p ζ) μ := pairing_finset_sum _ _ _
  have hd : dist (w.field_map p ζ) μ ^ 2 ≤ 0 := by
    rw [normed_smul_metric_space.dist_sq_expansion_normed_cone_structure, hnr, hζ, hμ]; linarith
  exact dist_le_zero.1 (by nlinarith [dist_nonneg (x := w.field_map p ζ) (y := μ)])

end additive_combinatorics_sieve.Field.field_galois_approximation
