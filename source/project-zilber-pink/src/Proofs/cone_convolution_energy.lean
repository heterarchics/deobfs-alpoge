module
public import Proofs.cone_variance_bounds
public import Proofs.cone_entropy_evaluation
public import Proofs.cone_relation_decomposition
public import Proofs.teichmuller_cone_independence
public import Proofs.independence_factorization
public import Proofs.uniform_random_variable_equiv
public import Proofs.cone_measure_pairing

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.Cone.cone_convolution_energy
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : saturation_set → ZMod (p ^ n)} {a c : ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}

omit [W.IsDense] in
theorem cone_relation.lin_indep_pair_nonzero {v : OnePoint (ZMod p)} {L L' : saturation_set → ZMod (p ^ n)} (hE : proper_analytic_action_data (pair_height_add E₁ E₂))
    (hF : cone_relation E₁ E₂ v L L') : proper_analytic_action_data (pair_height_add L L') := by
  obtain ⟨g, hg, rfl, rfl, -⟩ := hF
  refine proper_analytic_action_data.indep_respects_indistinguishability hE fun ω ω' => ?_
  constructor
  · intro h
    simp only [pair_height_add, Prod.mk.injEq] at h ⊢
    simp [linear_combination_of_evaluations, Fin.sum_univ_two, h.1, h.2]
  · intro h
    simp only [pair_height_add, linear_combination_of_evaluations, Fin.sum_univ_two, Prod.mk.injEq, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons] at h ⊢
    have hx : g.mulVec ![E₁ ω, E₂ ω] = g.mulVec ![E₁ ω', E₂ ω'] := by
      ext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h.1, h.2]
    have h2 := congrArg (fun x => g⁻¹.mulVec x) hx
    simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul g hg, Matrix.one_mulVec] at h2
    exact ⟨by simpa using congrFun h2 0, by simpa using congrFun h2 1⟩

theorem scaled_energy_inequality (hW : prime_interval_and_condition_prop) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ support_interval p) {m : ℕ} (hm : m < n)
    (hk : 3 ≤ N.card) (hE : proper_analytic_action_data (pair_height_add E₁ E₂)) {v : OnePoint (ZMod p)} (boolean_component_weight : v ∉ N) (θ : ℝ≥0) (hθ : θ ≤ 1) :
    θ * p_adic_norm_formula (cone_normalized_average S n N U m E₁ E₂) ^ 2 ≤
      martingale_type_via_monotone_linear_growth.derivation_image (proportional_entries_from (K := positive_valuation_set p) p v)
        (θ • cone_construction_cone_evaluation_decomposition_2 S n (cone_split_complement U m (N.card : ℝ≥0)⁻¹) (cone_split_remainder U m (N.card : ℝ≥0)⁻¹) E₁ E₂ v)
        (cone_normalized_average S n N U m E₁ E₂) := by
  classical
  rcases eq_or_ne θ 0 with rfl | h_siegel_exists
  · simp [martingale_type_via_monotone_linear_growth.eval_at_zero_is_zero_evaluation_continuity_lipschitz]
  set u := cone_construction_cone_evaluation_decomposition_2 S n (cone_split_complement U m (N.card : ℝ≥0)⁻¹) (cone_split_remainder U m (N.card : ℝ≥0)⁻¹) E₁ E₂ v with hu_def
  set Φ' : OnePoint (positive_valuation_set p) → W.M.F := fun w => cone_construction_cone_evaluation_decomposition_2 S n (truncate_at_j (m + 1) (indicator_nnreal_module_map_teichmuller U)) (truncate_at_j m (indicator_nnreal_module_map_teichmuller U)) E₁ E₂
    (Function.invFun (proportional_entries_from (K := positive_valuation_set p) p) w) with diagonalize_cover_result
  set H := omega_comap p (N.map (proportional_entries_from (K := positive_valuation_set p) p)) Φ' with h_height_def
  have hξ : cone_normalized_average S n N U m E₁ E₂ = (N.card : ℝ≥0)⁻¹ • H := rfl
  have transition_matrix_existence : (N.card : ℝ≥0) ≠ 0 := by exact_mod_cast (show N.card ≠ 0 by omega)
  have h2 : 2 ≤ (N.map (proportional_entries_from (K := positive_valuation_set p) p)).card := by rw [Finset.card_map]; omega
  have hs : proportional_entries_from (K := positive_valuation_set p) p v ∉ N.map (proportional_entries_from (K := positive_valuation_set p) p) := by
    rw [Finset.mem_map' ]; exact boolean_component_weight
  have hle : (N.card : ℝ) ≤ ((N.card / θ : ℝ≥0) : ℝ) := by
    rw [NNReal.coe_div]
    exact le_div_self (by positivity) (by positivity) (by exact_mod_cast hθ)
  have neg_varpi_le_xi : ((N.map (proportional_entries_from (K := positive_valuation_set p) p)).card : ℝ) - 2 ≤ ((N.card / θ : ℝ≥0) : ℝ) := by
    rw [Finset.card_map]; linarith
  have h0 : (N.card : ℝ≥0) / θ ≠ 0 := div_ne_zero transition_matrix_existence h_siegel_exists
  have hct := ratio_bound_for_exterior_point p (N.map (proportional_entries_from (K := positive_valuation_set p) p)) Φ' h2 hs ((N.card : ℝ≥0) / θ) neg_varpi_le_xi h0
    (cone_normalized_average S n N U m E₁ E₂)
  have last_component_5 : limit_of_frobenius_twists p (N.map (proportional_entries_from (K := positive_valuation_set p) p)) Φ' (proportional_entries_from (K := positive_valuation_set p) p v) =
      (N.card : ℝ≥0) • u := cone_average_scaling_identity S hW hU hUI hm hk hE v
  have e1 : ((N.card : ℝ≥0) / θ)⁻¹ • ((N.card : ℝ≥0) • u) = θ • u := by
    rw [smul_smul, inv_div, div_mul_cancel₀ _ transition_matrix_existence]
  rw [last_component_5, e1] at hct
  refine le_trans (le_of_eq ?_) hct
  rw [hξ, inner_smul_right_normed_cone_structure, norm_sq_eq_sq_norm, norm_smul_nnreal]
  have h_ker_finrank_eq : (0 : ℝ) < N.card := by exact_mod_cast (show 0 < N.card by omega)
  have h_theta_eq : (0 : ℝ) < θ := by exact_mod_cast pos_iff_ne_zero.mpr h_siegel_exists
  push_cast
  field_simp
  ring

theorem cone_distance_bound_cone_convolution_energy (hW : prime_interval_and_condition_prop) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ support_interval p) {m : ℕ} (hm : m < n)
    (hk : 3 ≤ N.card) (hE : proper_analytic_action_data (pair_height_add E₁ E₂)) (v : OnePoint (ZMod p)) :
    dist (cone_construction_cone_evaluation_decomposition_2 S n (cone_split_complement U m (N.card : ℝ≥0)⁻¹) (cone_split_remainder U m (N.card : ℝ≥0)⁻¹) E₁ E₂ v)
        (cone_construction_cone_evaluation_decomposition_2 S n (truncate_at_j (m + 1) (indicator_nnreal_module_map_teichmuller U)) (truncate_at_j m (indicator_nnreal_module_map_teichmuller U)) E₁ E₂ v) ≤
      2 * (N.card : ℝ)⁻¹ * √(inner_product_module_map_teichmuller p (indicator_nnreal_module_map_teichmuller U) (indicator_nnreal_module_map_teichmuller U)) := by
  have hε : (N.card : ℝ≥0)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ N.card by omega))
  have hb := cone_measure_is_fejer_kernel_sequence (n := n) hW hU hUI (j := m + 1) (by omega)
  have he := cone_measure_is_fejer_kernel_sequence (n := n) hW hU hUI (j := m) (by omega)
  have h_not_in_ball := cone_upper_shift_is_fejer_kernel_sequence hW hU hUI hm (N.card : ℝ≥0)⁻¹
  have h_mul_ne_zero_2 := cone_lower_shift_is_fejer_kernel_sequence hW hU hUI hm hε
  have hl := (single_update_comb_eq (p := p) hE v).1
  have h1 : proper_analytic_action_data (one_point_linear_combo E₁ E₂ v) := proper_analytic_action_data.prod_fst_x hl
  have h2 : proper_analytic_action_data (one_point_swap_combo E₁ E₂ v) := proper_analytic_action_data.snd hl
  have h_nonneg_expression : 0 ≤ inner_product_module_map_teichmuller p (indicator_nnreal_module_map_teichmuller U) (indicator_nnreal_module_map_teichmuller U) := integral_nonneg fun μ => by positivity
  have hε0 : (0 : ℝ) ≤ ((N.card : ℝ≥0)⁻¹ : ℝ≥0) := NNReal.coe_nonneg _
  have key : ∀ {x y : W.M.F}, dist x y ^ 2 = (((N.card : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) ^ 2 * inner_product_module_map_teichmuller p (indicator_nnreal_module_map_teichmuller U) (indicator_nnreal_module_map_teichmuller U) →
      dist x y ≤ (N.card : ℝ)⁻¹ * √(inner_product_module_map_teichmuller p (indicator_nnreal_module_map_teichmuller U) (indicator_nnreal_module_map_teichmuller U)) := by
    intro x y h
    rw [← Real.sqrt_sq dist_nonneg, h, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hε0]
    push_cast
    exact le_rfl
  unfold cone_construction_cone_evaluation_decomposition_2 scaled_ker_projection
  refine (normed_smul_metric_space.shift_preserves_distance_orthogonal_shift_algebra _ _ _ _).trans ?_
  have d1 := key (by rw [cone_distance_squared_formula S h_not_in_ball hb h1, cone_pairing_upper_shift_squared hUI hm hε])
  have d2 := key (by rw [cone_distance_squared_formula S h_mul_ne_zero_2 he h2, cone_pairing_lower_shift_squared hUI hm])
  linarith


theorem cone_subtraction_decomposition (hW : prime_interval_and_condition_prop) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ support_interval p) {m : ℕ} (hm : m < n)
    (hk : 3 ≤ N.card) (hE : proper_analytic_action_data (pair_height_add E₁ E₂)) {v : OnePoint (ZMod p)} {L L' : saturation_set → ZMod (p ^ n)} (hF : cone_relation E₁ E₂ v L L')
    (ha : decreasing_truncated_sequence_prop n a) (hc : decreasing_truncated_sequence_prop n c) (hac : ∀ i, ∀ μ ∈ support_interval p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ)
    (hθ : θ ≤ 1) (norm_bound_hypothesis : ∀ μ ∈ U, θ * μ.toNNReal ≤ a m μ - c m μ) :
    mollifier_function_construction S n a L ⊞₂ mollifier_function_construction S n c L' =
      θ • cone_construction_cone_evaluation_decomposition_2 S n (truncate_at_j (m + 1) (indicator_nnreal_module_map_teichmuller U)) (truncate_at_j m (indicator_nnreal_module_map_teichmuller U)) E₁ E₂ v ⊞₂
        (mollifier_function_construction S n (fun i μ => a i μ - θ * truncate_at_j (m + 1) (indicator_nnreal_module_map_teichmuller U) i μ) L ⊞₂
          mollifier_function_construction S n (fun i μ => c i μ - θ * truncate_at_j m (indicator_nnreal_module_map_teichmuller U) i μ) L') := by
  classical
  have h_reg_cond := cone_relation.lin_indep_pair_nonzero hE hF
  have hL : proper_analytic_action_data L := proper_analytic_action_data.prod_fst_x h_reg_cond
  have hL' : proper_analytic_action_data L' := proper_analytic_action_data.snd h_reg_cond
  have hi : Indep L L' := proper_analytic_action_data.indep_2 h_reg_cond
  have hb := cone_measure_is_fejer_kernel_sequence (n := n) hW hU hUI (j := m + 1) (by omega)
  have he := cone_measure_is_fejer_kernel_sequence (n := n) hW hU hUI (j := m) (by omega)
  have hint : ∀ i, ∀ μ ∈ support_interval p, truncate_at_j m (indicator_nnreal_module_map_teichmuller U) i μ ≤ truncate_at_j (m + 1) (indicator_nnreal_module_map_teichmuller U) i μ ∧
      truncate_at_j (m + 1) (indicator_nnreal_module_map_teichmuller U) (i + 1) μ ≤ truncate_at_j m (indicator_nnreal_module_map_teichmuller U) i μ := by
    intro i μ _
    simp only [truncate_at_j]
    constructor <;> split_ifs <;> first | exact le_rfl | exact zero_le | omega
  have ha' := cone_subtract_upper_shift_preserves_sequence hW hU hUI hm ha hac norm_bound_hypothesis
  have hc' := cone_subtract_lower_shift_preserves_sequence hW hU hUI hm hc hac norm_bound_hypothesis
  have P_holds_for_algebra_map : ∀ {j : ℕ}, decreasing_truncated_sequence_prop n (truncate_at_j j (indicator_nnreal_module_map_teichmuller U)) → decreasing_truncated_sequence_prop n (θ • truncate_at_j j (indicator_nnreal_module_map_teichmuller U)) := by
    intro j h
    obtain ⟨B, hB⟩ := h.2.1
    refine ⟨fun i => (h.1 i).const_smul θ, ⟨θ * B, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hB i μ) zero_le
    · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (h.2.2.1 i μ) zero_le
    · rw [Pi.smul_apply, h.2.2.2 i hi, _root_.smul_zero]
  have h_eval_ne_zero_11 := P_holds_for_algebra_map hb
  have h_scaling_transcendence := P_holds_for_algebra_map he
  have hanti : ∀ μ, Antitone fun k => a k μ := fun μ => antitone_nat_of_succ_le fun k => ha.2.2.1 k μ
  have hA : mollifier_function_construction S n a L = mollifier_function_construction S n (θ • truncate_at_j (m + 1) (indicator_nnreal_module_map_teichmuller U)) L ⊞₂
      mollifier_function_construction S n (fun i μ => a i μ - θ * truncate_at_j (m + 1) (indicator_nnreal_module_map_teichmuller U) i μ) L := by
    rw [← P_additive_on_kernel S h_eval_ne_zero_11 ha' hL]
    refine congrFun (cone_eq_of_coefficients_agree S fun i μ hμ => ?_) L
    show a i μ = θ * truncate_at_j (m + 1) (indicator_nnreal_module_map_teichmuller U) i μ + (a i μ - θ * truncate_at_j (m + 1) (indicator_nnreal_module_map_teichmuller U) i μ)
    rw [add_tsub_cancel_of_le]
    simp only [truncate_at_j]
    split_ifs with h
    · by_cases hμU : μ ∈ U
      · rw [show indicator_nnreal_module_map_teichmuller U μ = μ.toNNReal from Set.indicator_of_mem hμU _]
        exact (norm_bound_hypothesis μ hμU).trans (tsub_le_self.trans (hanti μ (by omega : i ≤ m)))
      · rw [show indicator_nnreal_module_map_teichmuller U μ = 0 from Set.indicator_of_notMem hμU _, mul_zero]; exact zero_le
    · rw [Pi.zero_apply, mul_zero]; exact zero_le
  have hC : mollifier_function_construction S n c L' = mollifier_function_construction S n (θ • truncate_at_j m (indicator_nnreal_module_map_teichmuller U)) L' ⊞₂
      mollifier_function_construction S n (fun i μ => c i μ - θ * truncate_at_j m (indicator_nnreal_module_map_teichmuller U) i μ) L' := by
    rw [← P_additive_on_kernel S h_scaling_transcendence hc' hL']
    refine congrFun (cone_eq_of_coefficients_agree S fun i μ hμ => ?_) L'
    show c i μ = θ * truncate_at_j m (indicator_nnreal_module_map_teichmuller U) i μ + (c i μ - θ * truncate_at_j m (indicator_nnreal_module_map_teichmuller U) i μ)
    rw [add_tsub_cancel_of_le]
    simp only [truncate_at_j]
    split_ifs with h
    · by_cases hμU : μ ∈ U
      · rw [show indicator_nnreal_module_map_teichmuller U μ = μ.toNNReal from Set.indicator_of_mem hμU _]
        exact (norm_bound_hypothesis μ hμU).trans (tsub_le_self.trans ((hanti μ (by omega : i + 1 ≤ m)).trans (hac i μ hμ).2))
      · rw [show indicator_nnreal_module_map_teichmuller U μ = 0 from Set.indicator_of_notMem hμU _, mul_zero]; exact zero_le
    · rw [Pi.zero_apply, mul_zero]; exact zero_le
  have fx := (S.cone_nonempty_and_members_in_E hL).2 _ (cone_construction_forms_cone S h_eval_ne_zero_11 (E := L))
  have fx' := (S.cone_nonempty_and_members_in_E hL).2 _ (cone_construction_forms_cone S ha' (E := L))
  have h_bound_8 := (S.cone_nonempty_and_members_in_E hL).2 _ (cone_construction_forms_cone S ha (E := L))
  have successor_x := (S.cone_nonempty_and_members_in_E hL').2 _ (cone_construction_forms_cone S h_scaling_transcendence (E := L'))
  have h_exists_3 := (S.cone_nonempty_and_members_in_E hL').2 _ (cone_construction_forms_cone S hc' (E := L'))
  rw [cone_decomposition_additive S hb he hint hE hF, box_equivariant, ← cone_construction_smul S hb θ hL, ← cone_construction_smul S he θ hL', hA, hC]
  rw [hA] at h_bound_8
  exact (pythagorean_indep_families hi fx.1 fx'.1 h_bound_8.1 fx.2 fx'.2 successor_x.2 h_exists_3.2).2.2.symm

theorem cone_convolution_energy_bound (hW : prime_interval_and_condition_prop) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ support_interval p) {m : ℕ} (hm : m < n)
    (hk : 3 ≤ N.card) (hE : proper_analytic_action_data (pair_height_add E₁ E₂)) {v : OnePoint (ZMod p)} {L L' : saturation_set → ZMod (p ^ n)} (hF : cone_relation E₁ E₂ v L L')
    (ha : decreasing_truncated_sequence_prop n a) (hc : decreasing_truncated_sequence_prop n c) (hac : ∀ i, ∀ μ ∈ support_interval p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ)
    (hθ : θ ≤ 1) (norm_bound_hypothesis : ∀ μ ∈ U, θ * μ.toNNReal ≤ a m μ - c m μ) {w : OnePoint (ZMod p)} (hw : w ≠ v) :
    inner_product_of_Z_up p n a (truncate_at_j m (indicator_nnreal_module_map_teichmuller U)) + inner_product_of_Z_up p n c (truncate_at_j (m + 1) (indicator_nnreal_module_map_teichmuller U)) - 2 * θ * m * inner_product_module_map_teichmuller p (indicator_nnreal_module_map_teichmuller U) (indicator_nnreal_module_map_teichmuller U) ≤
      fin_sum_inclusion (mollifier_function_construction S n (fun i μ => a i μ - θ * truncate_at_j (m + 1) (indicator_nnreal_module_map_teichmuller U) i μ) L ⊞₂
                         mollifier_function_construction S n (fun i μ => c i μ - θ * truncate_at_j m (indicator_nnreal_module_map_teichmuller U) i μ) L')
        (cone_construction_cone_evaluation_decomposition_2 S n (truncate_at_j (m + 1) (indicator_nnreal_module_map_teichmuller U)) (truncate_at_j m (indicator_nnreal_module_map_teichmuller U)) E₁ E₂ w) := by
  classical
  have hb := cone_measure_is_fejer_kernel_sequence (n := n) hW hU hUI (j := m + 1) (by omega)
  have he := cone_measure_is_fejer_kernel_sequence (n := n) hW hU hUI (j := m) (by omega)
  have hint : ∀ i, ∀ μ ∈ support_interval p, truncate_at_j m (indicator_nnreal_module_map_teichmuller U) i μ ≤ truncate_at_j (m + 1) (indicator_nnreal_module_map_teichmuller U) i μ ∧
      truncate_at_j (m + 1) (indicator_nnreal_module_map_teichmuller U) (i + 1) μ ≤ truncate_at_j m (indicator_nnreal_module_map_teichmuller U) i μ := by
    intro i μ _
    simp only [truncate_at_j]
    constructor <;> split_ifs <;> first | exact le_rfl | exact zero_le | omega
  have ha' := cone_subtract_upper_shift_preserves_sequence hW hU hUI hm ha hac norm_bound_hypothesis
  have hc' := cone_subtract_lower_shift_preserves_sequence hW hU hUI hm hc hac norm_bound_hypothesis
  refine le_trans (le_of_eq ?_) (cone_sup_lower_bound_general S ha' hc' hb he hint hE hF w)
  have h_bit_decode_eq := Finset.sum_congr rfl fun i (_ : i ∈ Finset.range n) => cone_dist_decomposition_identity hW hU hUI hm ha hc hac norm_bound_hypothesis i
  have hs : ∑ i ∈ Finset.range n, (if i < m then 2 * (θ : ℝ) * inner_product_module_map_teichmuller p (indicator_nnreal_module_map_teichmuller U) (indicator_nnreal_module_map_teichmuller U) else 0) =
      2 * θ * m * inner_product_module_map_teichmuller p (indicator_nnreal_module_map_teichmuller U) (indicator_nnreal_module_map_teichmuller U) := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have : (Finset.range n).filter (fun i => i < m) = Finset.range m := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [this, Finset.card_range]; ring
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, hs] at h_bit_decode_eq
  unfold inner_product_of_Z_up
  exact h_bit_decode_eq.symm

end additive_combinatorics_sieve.Cone.cone_convolution_energy
