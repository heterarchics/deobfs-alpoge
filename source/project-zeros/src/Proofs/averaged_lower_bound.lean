module
public import Proofs.approximation_data_reindex

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.cone_evaluation_bounds.binomial_matrix_interpolation_properties
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations spectral_character_approximation.cone_evaluation_bounds

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} {r n : ℕ}
variable (S : zeta_measure_structure D) {Z : product_finite_type → Fin (r + 1) → ZMod (p ^ n)} {σ : mono_data r}

theorem averaged_lower_bound_with_shift (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) (hσ : all_satisfy_predicate n σ) {J' : Type} {indexed_scalar_family : J' → mono_data r} {δ' : ℝ}
    (c : approximation_data_structure_cone_evaluation_bounds_3_2 S n σ Z indexed_scalar_family δ') {t : ℝ≥0} (ring_int_embedding : J') (hj0 : indexed_scalar_family ring_int_embedding = t • σ) (sigma_tendsto_2 : all_satisfy_predicate n (t • σ))
    (h_support_cond : ∀ (i : Fin r) (l : ℕ), ∀ μ ∈ open_interval_one_to_p p, (∃ i' l', σ i' l' μ ≠ 0) →
      (t • σ) i.castSucc l μ ≤ (t • σ) i.succ l μ + μ.toNNReal)
    {g : ℝ} (pow_g_plus_one_pos : 0 < g) (log_bound_32 : (t : ℝ) = g⁻¹) {A : ℝ} (h_poly_coeff_nonneg : 0 ≤ A)
    (hnA : ∀ v : option_int_type, norm_from_origin (cone_family_by_option_int S n σ Z v) = A) (delta_nonneg : 0 < δ') (h_delta_le_half : δ' ≤ 1) {δ : ℝ} (hδ : 0 < δ)
    (delta_bound : δ' * (2 * g / p + 2 * g + 2 * A + 1) ≤ δ ^ 2) (u : W.M.F) :
    (p : ℝ)⁻¹ * ∑ v ∈ Finset.range p, inner_product_form u (cone_with_integer_shift S n σ Z v) -
        norm_from_origin u * (√(2 * g * weighted_cone_sum_cone_evaluation_bounds_3 p n σ / p) + δ) ≤ inner_product_form (martingale_type_via_monotone_linear_growth.c_of_sub_eval _ u) c.η := by
  classical
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hp0 : (0 : ℝ) < p := by linarith
  set η := c.η with hη
  set valuation_bound_submodule : Finset (OnePoint (ZMod p)) :=
    Finset.univ.map ⟨((↑) : ZMod p → OnePoint (ZMod p)), OnePoint.coe_injective⟩ with valuation_bound_submodule_2
  set z0 : OnePoint (ZMod p) → W.M.F :=
    fun w => OnePoint.elim w 0 (fun x => t • cone_family_by_option_int S n σ Z (some (x.val : ℤ))) with norm_nonneg_z
  have hinj : Function.Injective (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) := (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p).injective
  set N' : Finset (OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) := valuation_bound_submodule.map (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) with hN'
  set z' : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) → W.M.F := fun w => z0 (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) w) with hz'
  have h_summable_norm : ∀ F : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) → ℝ,
      ∑ w ∈ N', F w = ∑ x : ZMod p, F (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p (x : OnePoint (ZMod p))) := fun F => by
    simp only [hN', valuation_bound_submodule_2, Finset.sum_map, Function.Embedding.coeFn_mk]
  have h_z'_eval : ∀ x : ZMod p, z' (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p (x : OnePoint (ZMod p))) =
      t • cone_family_by_option_int S n σ Z (some (x.val : ℤ)) := fun x => by
    simp only [hz']
    rw [Function.leftInverse_invFun hinj]
    rfl
  have aeval_gen_zero : ∀ x : ZMod p, option_int_type.mk_word p (some (x.val : ℤ)) = (x : OnePoint (ZMod p)) := fun x => by
    simp only [option_int_type.mk_word, Int.cast_natCast, ZMod.natCast_zmod_val]
  have gram_det_result : cone_pairing_sum p n (t • σ) σ = t * A ^ 2 := by
    rw [← cross_eval_same_residue S sigma_tendsto_2 hσ one_point_weighted_sum_probabilistic_independence_bounds (some 0), linear_in_first_arg S hσ t one_point_weighted_sum_probabilistic_independence_bounds, inner_smul_left_nnreal, norm_sq_eq_sq_norm, hnA]
  have extended_node_to_base : ∀ x : ZMod p, (t : ℝ) * A ^ 2 - δ' ≤
      martingale_type_via_monotone_linear_growth.lipschitz_extension (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p (x : OnePoint (ZMod p))) (t • cone_family_by_option_int S n σ Z (some (x.val : ℤ))) η := by
    intro x
    have h1 := c.con ring_int_embedding (by rw [hj0]; exact h_support_cond) (some (x.val : ℤ))
      (fun h => absurd h (Option.some_ne_none _))
    rw [hj0, aeval_gen_zero, linear_in_first_arg S hσ t one_point_weighted_sum_probabilistic_independence_bounds, gram_det_result] at h1
    exact h1
  have algebraic_input : (p : ℝ) * ((t : ℝ) * A ^ 2 - δ') - η.sup_value ≤ martingale_type_via_monotone_linear_growth.divisibility_relation N' z' η := by
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (ZMod p))) fun x _ => extended_node_to_base x
    simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at hsum
    have hD : martingale_type_via_monotone_linear_growth.divisibility_relation N' z' η = ∑ x : ZMod p, martingale_type_via_monotone_linear_growth.lipschitz_extension (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p (x : OnePoint (ZMod p)))
        (t • cone_family_by_option_int S n σ Z (some (x.val : ℤ))) η - η.sup_value := by
      simp only [martingale_type_via_monotone_linear_growth.divisibility_relation]
      rw [h_summable_norm (fun w => martingale_type_via_monotone_linear_growth.lipschitz_extension w (z' w) η)]
      simp only [h_z'_eval]
    rw [hD]
    linarith
  set a : ℝ≥0 := (p : ℝ≥0) * t with ha
  have h_ceil_bound_11 : (a : ℝ) = p * g⁻¹ := by rw [ha, NNReal.coe_mul, NNReal.coe_natCast, log_bound_32]
  have ha0 : (0 : ℝ) < a := by rw [h_ceil_bound_11]; exact mul_pos hp0 (inv_pos.2 pow_g_plus_one_pos)
  have h_sum_le_tower : (a : ℝ) * g = p := by rw [h_ceil_bound_11]; field_simp
  set h := complex_place_gaussian_factor p N' z' with hh
  have matrix_step_filtration_foundations := limit_satisfies_property p N' z'
  have h_lipschitz_bound_3 : ∀ (w : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) (off_diagonal_block : W.M.F), martingale_type_via_monotone_linear_growth.lipschitz_extension w off_diagonal_block h ≤ norm_from_origin off_diagonal_block * norm_from_origin h := fun w off_diagonal_block => by
    have h1 := martingale_type_via_monotone_linear_growth.sup_norm_upper_bound (ξ := h) (s := w) (z := off_diagonal_block)
    have h2 := le_abs_self (inner_product_form off_diagonal_block (h.support_pair w))
    have h3 := inner_le_norm_mul_norm_normed_cone_structure_3 off_diagonal_block (h.support_pair w)
    rw [martingale_type_via_monotone_linear_growth.evaluation_preserves_invariant_martingale_evaluation_projection_properties_3] at h3
    linarith
  have aux_result : norm_from_origin h ≤ a * A := by
    have hD : martingale_type_via_monotone_linear_growth.divisibility_relation N' z' h ≤ (a : ℝ) * A * norm_from_origin h := by
      simp only [martingale_type_via_monotone_linear_growth.divisibility_relation]
      rw [h_summable_norm (fun w => martingale_type_via_monotone_linear_growth.lipschitz_extension w (z' w) h)]
      have main_theorem_assembly_3 : 0 ≤ h.sup_value := ENNReal.toReal_nonneg
      have hs : ∑ x : ZMod p, martingale_type_via_monotone_linear_growth.lipschitz_extension (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p (x : OnePoint (ZMod p)))
          (z' (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p (x : OnePoint (ZMod p)))) h ≤ ∑ _x : ZMod p, (t : ℝ) * A * norm_from_origin h :=
        Finset.sum_le_sum fun x _ => by
          rw [h_z'_eval]
          have := h_lipschitz_bound_3 (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p (x : OnePoint (ZMod p))) (t • cone_family_by_option_int S n σ Z (some (x.val : ℤ)))
          rwa [norm_smul_nnreal, hnA] at this
      simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at hs
      have h_idempotent_9 : (a : ℝ) = p * t := by rw [ha, NNReal.coe_mul, NNReal.coe_natCast]
      rw [h_idempotent_9]
      linarith
    rw [matrix_step_filtration_foundations.eq] at hD
    have hx := norm_nonneg_normed_cone_structure_3 h
    have hk : 0 ≤ (a : ℝ) * A := mul_nonneg ha0.le h_poly_coeff_nonneg
    by_contra hc
    rw [not_le] at hc
    have hpos : 0 < norm_from_origin h := lt_of_le_of_lt hk hc
    have hlt := mul_lt_mul_of_pos_left hc hpos
    rw [_root_.sq] at hD
    linarith
  have n_mul_bound : norm_from_origin η ≤ A + δ' := by
    have h1 := c.h_support_dist (some 0)
    set q := onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p (option_int_type.mk_word p (some 0))
    have h2 := dist_triangle (η.support_pair q) (cone_family_by_option_int S n σ Z (some 0)) 0
    have e1 : norm_from_origin (η.support_pair q) = dist (η.support_pair q) 0 := rfl
    have e2 : norm_from_origin (cone_family_by_option_int S n σ Z (some 0)) = dist (cone_family_by_option_int S n σ Z (some 0)) 0 := rfl
    rw [← martingale_type_via_monotone_linear_growth.evaluation_preserves_invariant_martingale_evaluation_projection_properties_3 (ξ := η) (s := q)]
    linarith [hnA (some 0)]
  have second_component_3 := matrix_step_filtration_foundations.energy_minimizer_inequality (c.property_2.smul a)
  rw [martingale_type_via_monotone_linear_growth.energy_smul, norm_smul_nnreal] at second_component_3
  have modular_difference_expression_derivative : dist h (a • η) ^ 2 ≤
      2 * a * η.sup_value + 2 * a * p * δ' + (a : ℝ) ^ 2 * (2 * A * δ' + δ' ^ 2) := by
    have e1 : ((a : ℝ) * norm_from_origin η) ^ 2 ≤ ((a : ℝ) * (A + δ')) ^ 2 := by
      have := mul_le_mul_of_nonneg_left n_mul_bound ha0.le
      exact pow_le_pow_left₀ (mul_nonneg ha0.le (norm_nonneg_normed_cone_structure_3 _)) this 2
    have e2 : norm_from_origin h ^ 2 ≤ ((a : ℝ) * A) ^ 2 := pow_le_pow_left₀ (norm_nonneg_normed_cone_structure_3 _) aux_result 2
    have eval_rename_sum_inr_eq_aeval_map := mul_le_mul_of_nonneg_left algebraic_input ha0.le
    have bounded_rational_projection_from_linear_map : (a : ℝ) * ((p : ℝ) * ((t : ℝ) * A ^ 2)) = (a : ℝ) ^ 2 * A ^ 2 := by
      have h_idempotent_9 : (a : ℝ) = p * t := by rw [ha, NNReal.coe_mul, NNReal.coe_natCast]
      rw [h_idempotent_9]; ring
    rw [dist_comm]
    linarith
  have hip : (t : ℝ) * ∑ x : ZMod p, inner_product_form (cone_family_by_option_int S n σ Z (some (x.val : ℤ))) u ≤ inner_product_form (martingale_type_via_monotone_linear_growth.c_of_sub_eval _ u) h := by
    have hfc : (martingale_type_via_monotone_linear_growth.c_of_sub_eval (chain_threshold_structure.up_one_order_equiv (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) u).martingale_integrable := by
      simp [martingale_type_via_monotone_linear_growth.martingale_integrable, martingale_type_via_monotone_linear_growth.principal_norm_zero]
    have h1 := matrix_step_filtration_foundations.le (martingale_type_via_monotone_linear_growth.c_of_sub_eval _ u) hfc
    rw [martingale_type_via_monotone_linear_growth.energy_of_embedded, h_summable_norm (fun w => inner_product_form (z' w) u)] at h1
    simp only [h_z'_eval, inner_smul_left_nnreal] at h1
    rw [Finset.mul_sum]
    exact h1
  have hcst : norm_from_origin (martingale_type_via_monotone_linear_growth.c_of_sub_eval (chain_threshold_structure.up_one_order_equiv (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) u) = norm_from_origin u := by
    rw [← martingale_type_via_monotone_linear_growth.evaluation_preserves_invariant_martingale_evaluation_projection_properties_3 (ξ := martingale_type_via_monotone_linear_growth.c_of_sub_eval (chain_threshold_structure.up_one_order_equiv (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) u) (s := OnePoint.infty), martingale_type_via_monotone_linear_growth.principal_projection_identity]
  have hlip := cross_inner_product_approx (martingale_type_via_monotone_linear_growth.c_of_sub_eval (chain_threshold_structure.up_one_order_equiv (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) u) h (a • η)
  rw [hcst, inner_smul_right_normed_cone_structure] at hlip
  have h_abs_le_lower_2 := (abs_le.1 hlip).2
  set X : ℝ := 2 * g * weighted_cone_sum_cone_evaluation_bounds_3 p n σ / p with hX
  have omega1_relation : 0 ≤ √X + δ := add_nonneg (Real.sqrt_nonneg _) hδ.le
  have block_action_eq : X + δ ^ 2 ≤ (√X + δ) ^ 2 := by
    rcases le_or_gt 0 X with h_log_height_nonneg_4 | h_log_height_nonneg_4
    · have e1 := Real.sq_sqrt h_log_height_nonneg_4
      have e2 := mul_nonneg (Real.sqrt_nonneg X) hδ.le
      linarith
    · rw [Real.sqrt_eq_zero'.2 h_log_height_nonneg_4.le]
      linarith
  have coeff_abs_le_x : (a : ℝ) ^ 2 * X = 2 * a * weighted_cone_sum_cone_evaluation_bounds_3 p n σ := by
    have e : (a : ℝ) ^ 2 * X = 2 * a * weighted_cone_sum_cone_evaluation_bounds_3 p n σ * ((a * g) / p) := by rw [hX]; ring
    rw [e, h_sum_le_tower, div_self hp0.ne', mul_one]
  have a_eta_eq : 2 * a * δ' + 2 * a * p * δ' + (a : ℝ) ^ 2 * (2 * A * δ' + δ' ^ 2) ≤ (a : ℝ) ^ 2 * δ ^ 2 := by
    have f1 := mul_le_mul_of_nonneg_left delta_bound (sq_nonneg (a : ℝ))
    have f2 : (a : ℝ) ^ 2 * (δ' * (2 * g / p + 2 * g + 2 * A + 1)) =
        2 * a * δ' * ((a * g) / p) + 2 * δ' * ((a : ℝ) * (a * g)) + (a : ℝ) ^ 2 * (2 * A * δ' + δ') := by ring
    rw [f2, h_sum_le_tower, div_self hp0.ne'] at f1
    have swap_first_second_components : δ' ^ 2 ≤ δ' := by rw [_root_.sq]; exact mul_le_of_le_one_right delta_nonneg.le h_delta_le_half
    have pair_four_eq_and := mul_le_mul_of_nonneg_left swap_first_second_components (sq_nonneg (a : ℝ))
    linarith
  have const_in_ideal : dist h (a • η) ≤ a * (√X + δ) := by
    have main_theorem_assembly_3 := c.error_bound_ratio
    have bounded_height_and_index_main_implication : 2 * (a : ℝ) * η.sup_value ≤ 2 * a * (weighted_cone_sum_cone_evaluation_bounds_3 p n σ + δ') := by
      have := mul_le_mul_of_nonneg_left main_theorem_assembly_3 ha0.le
      linarith
    have nonzero_weight_existence_main_implication_chains_2 : (a : ℝ) ^ 2 * (X + δ ^ 2) ≤ (a : ℝ) ^ 2 * (√X + δ) ^ 2 :=
      mul_le_mul_of_nonneg_left block_action_eq (sq_nonneg _)
    have hQ : dist h (a • η) ^ 2 ≤ ((a : ℝ) * (√X + δ)) ^ 2 := by linarith
    have hk : 0 ≤ (a : ℝ) * (√X + δ) := mul_nonneg ha0.le omega1_relation
    by_contra hc
    rw [not_le] at hc
    have hlt := mul_self_lt_mul_self hk hc
    rw [_root_.sq, _root_.sq] at hQ
    linarith
  have h_sum_rewrite : ∑ v ∈ Finset.range p, inner_product_form u (cone_with_integer_shift S n σ Z v) =
      ∑ x : ZMod p, inner_product_form (cone_family_by_option_int S n σ Z (some (x.val : ℤ))) u := by
    symm
    refine Finset.sum_nbij' (fun x => x.val) (fun v => (v : ZMod p)) ?_ ?_ ?_ ?_ ?_
    · intro x _; exact Finset.mem_range.2 (ZMod.val_lt x)
    · intro v _; exact Finset.mem_univ _
    · intro x _; exact ZMod.natCast_zmod_val x
    · intro v boolean_component_weight; exact ZMod.val_cast_of_lt (Finset.mem_range.1 boolean_component_weight)
    · intro x _; rw [inner_symm_normed_cone_structure]; rfl
  rw [h_sum_rewrite]
  have key : (a : ℝ) * ((p : ℝ)⁻¹ * ∑ x : ZMod p, inner_product_form (cone_family_by_option_int S n σ Z (some (x.val : ℤ))) u -
      norm_from_origin u * (√X + δ)) ≤ a * inner_product_form (martingale_type_via_monotone_linear_growth.c_of_sub_eval _ u) η := by
    have hap : (a : ℝ) * (p : ℝ)⁻¹ = t := by rw [h_ceil_bound_11, log_bound_32]; field_simp
    have norm_sq_eq_3 := norm_nonneg_normed_cone_structure_3 u
    have hm := mul_le_mul_of_nonneg_left const_in_ideal norm_sq_eq_3
    rw [mul_sub, ← mul_assoc, hap]
    linarith
  exact le_of_mul_le_mul_left key ha0

end spectral_character_approximation.cone_evaluation_bounds.binomial_matrix_interpolation_properties
