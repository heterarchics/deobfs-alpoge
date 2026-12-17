module
public import Proofs.lattice_projection_contraction
public import Proofs.lattice_step_integrals

@[expose] public section

open MeasureTheory Filter Topology Polynomial Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space valued_lattice
namespace matrix_step_filtration_foundations
variable {K : Type} [Field K] [Infinite K] {Λ : chain_threshold_structure K} {M : finite_strict_complete_distance.{0} K}

namespace evaluation_continuity_lipschitz

theorem local_degree_bot_eq_zero (s : OnePoint K) (z : M.F) : transfer_structure_embedding_tower_proportionality.derivation_image s z (⊥ : transfer_structure_embedding_tower_proportionality Λ M) = 0 := by
  rw [← transfer_structure_embedding_tower_proportionality.map_sub_bot_eq_bot, transfer_structure_embedding_tower_proportionality.eval_eq_integral_on_sub, step_function_structure_entropy_decomposition_determinant.step_bot_eq_zero, zero_cone_shift_subtraction_properties]
theorem local_degree_top_eq_value (s : OnePoint K) (z : M.F) : transfer_structure_embedding_tower_proportionality.derivation_image s z (⊤ : transfer_structure_embedding_tower_proportionality Λ M) = z.step_mean := by
  rw [← transfer_structure_embedding_tower_proportionality.map_sub_top_eq_top, transfer_structure_embedding_tower_proportionality.eval_eq_integral_on_sub, step_function_structure_entropy_decomposition_determinant.step_top_eq_const_one, step_function_structure_entropy_decomposition_determinant.pairing_const_left, one_mul]
theorem eval_one_point_sub_mul_eq_val_inf (s : OnePoint K) (z : M.F) (x : transfer_structure_embedding_tower_proportionality Λ M) : martingale_type_via_monotone_linear_growth.derivation_image s z (step_function_structure_entropy_decomposition_determinant.lift_equiv x) = transfer_structure_embedding_tower_proportionality.derivation_image s z x :=
  step_function_structure_entropy_decomposition_determinant.step_integral_eq_f (local_degree_bot_eq_zero s z) x
theorem eval_smul_martingale_evaluation_projection_properties (s : OnePoint K) (z : M.F) (a : ℝ≥0) (ξ : martingale_type_via_monotone_linear_growth Λ M) :
    martingale_type_via_monotone_linear_growth.derivation_image s z (a • ξ) = a * martingale_type_via_monotone_linear_growth.derivation_image s z ξ :=
  step_function_structure_entropy_decomposition_determinant.homogeneity_orthogonal_pair_lattice_steps (local_degree_bot_eq_zero s z) a ξ

omit [Infinite K] in
def scale_chain_evaluation_continuity_lipschitz_3 (c : step_function_structure_matrix_step_filtration_foundations M) (a : ℝ) (ha : 0 < a) : step_function_structure_matrix_step_filtration_foundations M where
  step b := c.step (b / a)
  fin := c.fin.subset (range_subset_iff.2 fun b => ⟨b / a, rfl⟩)
  deg _ := c.deg _
  anti _ _ h := c.anti ((div_le_div_iff_of_pos_right ha).2 h)
  left b := by
    obtain ⟨ε, hε, h⟩ := c.left (b / a)
    refine ⟨ε * a, mul_pos hε ha, fun t ht => h _ ⟨?_, (div_le_div_iff_of_pos_right ha).2 ht.2⟩⟩
    rw [show b / a - ε = (b - ε * a) / a by field_simp]
    exact (div_lt_div_iff_of_pos_right ha).2 ht.1
  low := by
    obtain ⟨b, hb⟩ := c.low
    exact ⟨b * a, by rw [mul_div_cancel_right₀ _ ha.ne', hb]⟩
  high := by
    obtain ⟨b, hb⟩ := c.high
    exact ⟨b * a, by rw [mul_div_cancel_right₀ _ ha.ne', hb]⟩

theorem scale_chain_evaluation (c : step_function_structure_matrix_step_filtration_foundations M) {a : ℝ≥0} (ha : 0 < a) (f : ℕ) :
    (scale_chain_evaluation_continuity_lipschitz_3 c a ha).martingale_from_chain Λ f = a • c.martingale_from_chain Λ f :=
  step_function_structure_entropy_decomposition_determinant.ext (funext fun b => by
    simp only [step_function_structure_matrix_step_filtration_foundations.martingale_from_chain, step_function_props.step_eval_eq, step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply ha.ne']
    rfl)

omit [Infinite K] in
def step_function_from_basis (𝔟 : integral_element_structure M) (h : 𝔟.bdd_above_condition) : step_function_structure_matrix_step_filtration_foundations M where
  step a := if a ≤ 0 then integral_element_structure.const ⊤ else if a ≤ 1 then 𝔟 else integral_element_structure.const ⊥
  fin := (toFinite ({integral_element_structure.const (⊤ : M.Sub Unit), 𝔟, integral_element_structure.const ⊥} : Set (integral_element_structure M))).subset
    (range_subset_iff.2 fun a => by split_ifs <;> simp)
  deg a := by
    split_ifs
    exacts [(integral_element_structure.const_satisfies_with_zero_limit _).1, h, (integral_element_structure.const_satisfies_with_zero_limit _).1]
  anti a b hab := by
    have top : ∀ 𝔠 : integral_element_structure M, 𝔠 ≤ integral_element_structure.const (⊤ : M.Sub Unit) := fun 𝔠 => integral_element_structure.le_iff_forall_b_le.2 fun e => by
      rw [integral_element_structure.const_top_eval]
      exact le_top
    have bot : ∀ 𝔠 : integral_element_structure M, integral_element_structure.const (⊥ : M.Sub Unit) ≤ 𝔠 := fun 𝔠 => integral_element_structure.le_iff_forall_b_le.2 fun e => by
      rw [integral_element_structure.const_bot_eval_is_bot]
      exact bot_le
    beta_reduce
    split_ifs <;> first | exact le_rfl | exact top _ | exact bot _ | (exfalso; linarith)
  left a := by
    refine ⟨if a ≤ 0 then 1 else if a ≤ 1 then a else a - 1, by split_ifs <;> linarith,
      fun t ht => ?_⟩
    obtain ⟨h₁, h₂⟩ := ht
    split_ifs at h₁ ⊢ <;> first | rfl | (exfalso; linarith)
  low := ⟨0, ite_eq_left le_rfl⟩
  high := ⟨2, by rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num)]⟩

omit [Infinite K] in
private theorem gen_well_defined {f : ℕ} {𝔟 approx_extension : integral_element_structure M} (e : 𝔟 = approx_extension) (h : 𝔟.bdd_above_condition) (h' : approx_extension.bdd_above_condition) :
    transfer_structure_embedding_tower_proportionality.gen Λ f 𝔟 h = transfer_structure_embedding_tower_proportionality.gen Λ f approx_extension h' := by subst e; rfl

theorem step_chain_eval_equals_gen (𝔟 : integral_element_structure M) (h : 𝔟.bdd_above_condition) (f : ℕ) :
    (step_function_from_basis 𝔟 h).martingale_from_chain Λ f = step_function_structure_entropy_decomposition_determinant.lift_equiv (transfer_structure_embedding_tower_proportionality.gen Λ f 𝔟 h) := by
  have ring_hom_agreement_on_vanishing_elements : ∀ (S : M.Sub Unit) (hS : (integral_element_structure.const S).bdd_above_condition),
      transfer_structure_embedding_tower_proportionality.gen Λ f (integral_element_structure.const S) hS = transfer_structure_embedding_tower_proportionality.ring_hom_agreement_on_vanishing_elements Λ S :=
    fun S _ => transfer_structure_embedding_tower_proportionality.ext fun _ => integral_element_structure.const_eq_set S _
  refine step_function_structure_entropy_decomposition_determinant.ext (funext fun a => ?_)
  simp only [step_function_structure_matrix_step_filtration_foundations.martingale_from_chain, step_function_props.step_eval_eq, step_function_structure_entropy_decomposition_determinant.indicator_step_value]
  split_ifs with h₀ h₁
  · rw [← transfer_structure_embedding_tower_proportionality.map_sub_top_eq_top, ← ring_hom_agreement_on_vanishing_elements _ (integral_element_structure.const_satisfies_with_zero_limit _).1]
    exact gen_well_defined (ite_eq_left h₀) _ _
  · exact gen_well_defined ((ite_eq_right h₀).trans (ite_eq_left h₁)) _ _
  · rw [← transfer_structure_embedding_tower_proportionality.map_sub_bot_eq_bot, ← ring_hom_agreement_on_vanishing_elements _ (integral_element_structure.const_satisfies_with_zero_limit _).1]
    exact gen_well_defined ((ite_eq_right h₀).trans (ite_eq_right h₁)) _ _

variable (c c' : step_function_structure_matrix_step_filtration_foundations M) (f : ℕ) (s : OnePoint K) (z z' : M.F)

omit [Infinite K] in
private theorem det_nonzero_one_point (t : OnePoint K) : (one_point_matrix_matrix_step_filtration_foundations t).det ≠ 0 := by
  rw [one_point_matrix_det_one_matrix_step_filtration_foundations_3]
  exact one_ne_zero

omit [Infinite K] in
private theorem Q_f_positive : (0 : ℝ) < Λ.Q f := NNReal.coe_pos.2 (Λ.q_positive f)

private theorem frame_value_subtraction (c : step_function_structure_matrix_step_filtration_foundations M) (f : ℕ) (s : OnePoint K) (z : M.F) :
    c.derivation_image (one_point_matrix_matrix_step_filtration_foundations (Λ.factorization_exponent_stability_result f s)) (Λ.Q f • z) = Λ.Q f * martingale_type_via_monotone_linear_growth.derivation_image s z (c.martingale_from_chain Λ f) := by
  rw [step_function_structure_matrix_step_filtration_foundations.one_point_map_eval_eq_scaled_div, mul_div_cancel₀ _ (Q_f_positive f).ne']

private theorem sqrt_norm_equals_weight (c : step_function_structure_matrix_step_filtration_foundations M) (f : ℕ) : √(c.cofinite_limit_distance c) = p_adic_norm_formula (c.martingale_from_chain Λ f) := by
  rw [← step_function_structure_matrix_step_filtration_foundations.lattice_point_pairing_formula c c f, normed_smul_metric_space.norm_sq_eq_sq_norm, Real.sqrt_sq (norm_nonneg_normed_cone_structure_3 _)]

private theorem pairing_equals_distance : c.sqrt_combined_distance c' = dist (c.martingale_from_chain Λ f) (c'.martingale_from_chain Λ f) := by
  rw [step_function_structure_matrix_step_filtration_foundations.sqrt_combined_distance, ← step_function_structure_matrix_step_filtration_foundations.lattice_point_pairing_formula (Λ := Λ) c c f, ← step_function_structure_matrix_step_filtration_foundations.lattice_point_pairing_formula (Λ := Λ) c' c' f,
    ← step_function_structure_matrix_step_filtration_foundations.lattice_point_pairing_formula (Λ := Λ) c c' f, normed_smul_metric_space.norm_sq_eq_sq_norm, normed_smul_metric_space.norm_sq_eq_sq_norm, ← normed_smul_metric_space.dist_sq_expansion_normed_cone_structure,
    Real.sqrt_sq dist_nonneg]

private theorem composition_eq : c.box_sum_over_finite_set (matrix_to_pair (one_point_matrix_matrix_step_filtration_foundations (Λ.factorization_exponent_stability_result f s))) = (c.martingale_from_chain Λ f).box_sum_over_finite_set s := by
  rw [step_function_structure_matrix_step_filtration_foundations.lattice_point_projection_formula]
  rcases one_point_matrix_first_row_is_plus_minus_vector (Λ.factorization_exponent_stability_result f s) with e | e
  · rw [e]
  · rw [e]
    refine step_function_structure_entropy_decomposition_determinant.ext (funext fun a => ?_)
    simp only [step_function_structure_matrix_step_filtration_foundations.box_sum_over_finite_set, step_function_props.step_eval_eq]
    rw [← neg_one_smul K (scaled_y0 _)]
    exact (c.step a).smul_eq_filtration_winding_number_lattice _ (neg_ne_zero.2 one_ne_zero)

private theorem tendsto_one_point_cofinite :
    Tendsto (fun v : OnePoint K => fin_sum_inclusion z (c.box_sum_over_finite_set (scaled_y0 v))) cofinite
      (𝓝 (fin_sum_inclusion (martingale_type_via_monotone_linear_growth.ring_hom_agreement_on_vanishing_elements Λ z) (c.martingale_from_chain Λ f))) := by
  have lim : Tendsto (fun v => fin_sum_inclusion z (c.box_sum_over_finite_set (scaled_y0 (Λ.factorization_exponent_stability_result f v)))) cofinite
      (𝓝 (fin_sum_inclusion (martingale_type_via_monotone_linear_growth.ring_hom_agreement_on_vanishing_elements Λ z) (c.martingale_from_chain Λ f))) :=
    (martingale_type_via_monotone_linear_growth.projection_tendsto (martingale_type_via_monotone_linear_growth.ring_hom_agreement_on_vanishing_elements Λ z) (c.martingale_from_chain Λ f)).congr fun v => by
      rw [martingale_type_via_monotone_linear_growth.principal_projection_identity, step_function_structure_matrix_step_filtration_foundations.lattice_point_projection_formula]
  have ne : (cofinite : Filter (OnePoint K)).NeBot :=
    @cofinite_neBot _ (Infinite.of_injective ((↑) : K → OnePoint K) OnePoint.coe_injective)
  have inj : Function.Injective (Λ.factorization_exponent_stability_result f) :=
    Function.LeftInverse.injective (g := Λ.up f) (Λ.up_then_down_is_id f)
  obtain ⟨r, hr⟩ := c.tendsto_composed_map_exists_limit z
  rwa [tendsto_nhds_unique' ne (hr.comp inj.tendsto_cofinite) lim] at hr

theorem subadditivity_of_evaluation :
    martingale_type_via_monotone_linear_growth.derivation_image s z (c.martingale_from_chain Λ f) + fin_sum_inclusion (martingale_type_via_monotone_linear_growth.ring_hom_agreement_on_vanishing_elements Λ z') (c.martingale_from_chain Λ f) ≤
      martingale_type_via_monotone_linear_growth.derivation_image s (z ⊞₂ z') (c.martingale_from_chain Λ f) := by
  have hr : Tendsto (fun v => fin_sum_inclusion (Λ.Q f • z') (c.box_sum_over_finite_set (scaled_y0 v))) cofinite
      (𝓝 (Λ.Q f * fin_sum_inclusion (martingale_type_via_monotone_linear_growth.ring_hom_agreement_on_vanishing_elements Λ z') (c.martingale_from_chain Λ f))) := by
    simpa only [normed_smul_metric_space.inner_smul_left_nnreal] using (tendsto_one_point_cofinite c f z').const_mul (Λ.Q f : ℝ)
  have h := step_function_structure_matrix_step_filtration_foundations.height_subadditivity_limit (det_nonzero_one_point (Λ.factorization_exponent_stability_result f s)) c (Λ.Q f • z) (Λ.Q f • z') hr
  rw [← normed_smul_metric_space.box_equivariant, frame_value_subtraction, frame_value_subtraction, ← mul_add] at h
  exact le_of_mul_le_mul_left h (Q_f_positive f)

theorem evaluation_upper_bound_evaluation_continuity_lipschitz_3 : martingale_type_via_monotone_linear_growth.derivation_image s z (c.martingale_from_chain Λ f) ≤ fin_sum_inclusion z ((c.martingale_from_chain Λ f).box_sum_over_finite_set s) := by
  have h := step_function_structure_matrix_step_filtration_foundations.sup_norm_upper_bound (det_nonzero_one_point (Λ.factorization_exponent_stability_result f s)) c (Λ.Q f • z)
  rw [frame_value_subtraction, composition_eq, normed_smul_metric_space.inner_smul_left_nnreal] at h
  exact le_of_mul_le_mul_left h (Q_f_positive f)

theorem evaluation_difference_lipschitz : (martingale_type_via_monotone_linear_growth.derivation_image s z (c.martingale_from_chain Λ f) - martingale_type_via_monotone_linear_growth.derivation_image s z' (c.martingale_from_chain Λ f)) -
    (martingale_type_via_monotone_linear_growth.derivation_image s z (c'.martingale_from_chain Λ f) - martingale_type_via_monotone_linear_growth.derivation_image s z' (c'.martingale_from_chain Λ f)) ≤
      dist z z' * dist (c.martingale_from_chain Λ f) (c'.martingale_from_chain Λ f) := by
  have h := step_function_structure_matrix_step_filtration_foundations.sup_norm_lipschitz_pair (det_nonzero_one_point (Λ.factorization_exponent_stability_result f s)) c c' (Λ.Q f • z) (Λ.Q f • z')
  rw [frame_value_subtraction, frame_value_subtraction, frame_value_subtraction, frame_value_subtraction, normed_smul_metric_space.dist_smul_nnreal, pairing_equals_distance] at h
  exact le_of_mul_le_mul_left (by linear_combination h) (Q_f_positive f)

theorem evaluation_difference_bound_evaluation_continuity_lipschitz :
    martingale_type_via_monotone_linear_growth.derivation_image s z (c.martingale_from_chain Λ f) - martingale_type_via_monotone_linear_growth.derivation_image s z' (c.martingale_from_chain Λ f) ≤ dist z z' * p_adic_norm_formula (c.martingale_from_chain Λ f) := by
  have h := step_function_structure_matrix_step_filtration_foundations.sup_norm_lipschitz_z (det_nonzero_one_point (Λ.factorization_exponent_stability_result f s)) c (Λ.Q f • z) (Λ.Q f • z')
  rw [frame_value_subtraction, frame_value_subtraction, normed_smul_metric_space.dist_smul_nnreal, sqrt_norm_equals_weight] at h
  exact le_of_mul_le_mul_left (by linear_combination h) (Q_f_positive f)

theorem evaluation_is_bounded : midpoint_convex_function fun z => martingale_type_via_monotone_linear_growth.derivation_image s z (c.martingale_from_chain Λ f) := by
  intro x y t ht
  beta_reduce
  have h := step_function_structure_matrix_step_filtration_foundations.sup_norm_continuous (det_nonzero_one_point (Λ.factorization_exponent_stability_result f s)) c (Λ.Q f • x) (Λ.Q f • y) t ht
  rw [← normed_smul_metric_space.geodesic_smul_comm _ _ _ ht, frame_value_subtraction, frame_value_subtraction, frame_value_subtraction] at h
  exact le_of_mul_le_mul_left (by linear_combination h) (Q_f_positive f)

theorem evaluation_difference_lower_bound : fin_sum_inclusion (c.martingale_from_chain Λ f) (c'.martingale_from_chain Λ f) - √(dist z z' ^ 2 + p_adic_norm_formula (c.martingale_from_chain Λ f) ^ 2 -
    2 * (martingale_type_via_monotone_linear_growth.derivation_image s z' (c.martingale_from_chain Λ f) - martingale_type_via_monotone_linear_growth.derivation_image s z (c.martingale_from_chain Λ f))) * p_adic_norm_formula (c'.martingale_from_chain Λ f) ≤
      martingale_type_via_monotone_linear_growth.derivation_image s z' (c'.martingale_from_chain Λ f) - martingale_type_via_monotone_linear_growth.derivation_image s z (c'.martingale_from_chain Λ f) := by
  have hQ := Q_f_positive (Λ := Λ) f
  have h := step_function_structure_matrix_step_filtration_foundations.reverse_lipschitz_bound (det_nonzero_one_point (Λ.factorization_exponent_stability_result f s)) (scale_chain_evaluation_continuity_lipschitz_3 c _ hQ) c' (Λ.Q f • z) (Λ.Q f • z')
  rw [← step_function_structure_matrix_step_filtration_foundations.lattice_point_pairing_formula (Λ := Λ) _ _ f, ← step_function_structure_matrix_step_filtration_foundations.lattice_point_pairing_formula (Λ := Λ) _ _ f,
    frame_value_subtraction, frame_value_subtraction, frame_value_subtraction, frame_value_subtraction, scale_chain_evaluation c (Λ.q_positive f), normed_smul_metric_space.inner_smul_left_nnreal,
    normed_smul_metric_space.norm_sq_eq_sq_norm, normed_smul_metric_space.norm_smul_nnreal, normed_smul_metric_space.dist_smul_nnreal, eval_smul_martingale_evaluation_projection_properties, eval_smul_martingale_evaluation_projection_properties, sqrt_norm_equals_weight c' f,
    show ∀ q d n a b : ℝ, (q * d) ^ 2 + (q * n) ^ 2 - 2 * (q * (q * a) - q * (q * b)) =
      q ^ 2 * (d ^ 2 + n ^ 2 - 2 * (a - b)) from fun _ _ _ _ _ => by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hQ.le] at h
  exact le_of_mul_le_mul_left (by linear_combination h) hQ

end evaluation_continuity_lipschitz
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
