module
public import Proofs.cone_cotype_properties
public import Proofs.cone_truncation_composition

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.Cone
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : saturation_set → ZMod (p ^ n)} {m : ℕ}

theorem cone_of_scaled_measurable_function {j : ℕ} (hj : j ≤ n) {γ : ℝ → ℝ≥0} (hγ : Measurable γ) {B : ℝ≥0}
    (hB : ∀ μ, γ μ ≤ B) : decreasing_truncated_sequence_prop n (truncate_at_j j γ) := by
  refine ⟨fun i => ?_, ⟨B, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · unfold truncate_at_j; split_ifs
    · exact hγ
    · exact measurable_const
  · unfold truncate_at_j; split_ifs
    · exact hB μ
    · exact zero_le
  · unfold truncate_at_j; split_ifs with h1 h2 h2
    · exact le_rfl
    · omega
    · exact zero_le
    · exact le_rfl
  · unfold truncate_at_j; funext μ; simp [show ¬ i < j by omega]

theorem cone_closed_under_scalar_mult {a : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) (t : ℝ≥0) : decreasing_truncated_sequence_prop n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun i => (hm i).const_smul t, ⟨t * B, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hB i μ) zero_le
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hd i μ) zero_le
  · rw [Pi.smul_apply, hz i hi, _root_.smul_zero]

theorem sum_at_level_m_plus_1 {η l : ℝ} (h : probabilistic_independence_bounds.valid_params_probabilistic_independence_bounds p η l) (h_ball_bound_2 : holds_for_small_eta η l ⊆ support_interval p) (L : iterative_sequence_structure D η l)
    (hm : m < n) {w : saturation_set → ZMod (p ^ n)} (hw : proper_analytic_action_data w) :
    mollifier_function_construction S n (truncate_at_j (m + 1) ((lo η l).toNNReal • interval_indicator_probabilistic_independence_bounds_3 η l)) w =
      (lo η l).toNNReal • L.G (m + 1) (truncated_composition_in_kernel p (m + 1) ∘ w) := by
  obtain ⟨hmeas, homogeneous_poly_eval_bound_galois_valuation_analytic_structure, h_homogeneous_in_set⟩ := cone_measure_properties h_ball_bound_2
  rw [cone_measurable_function_identity S hmeas ⟨_, homogeneous_poly_eval_bound_galois_valuation_analytic_structure⟩ hm hw, restriction_of_vanishing_function h_homogeneous_in_set, S.g_homogeneous_in_gamma (property_of_transformed_function h_ball_bound_2) _ hm hw]
  congr 1
  show S.Z (interval_indicator_probabilistic_independence_bounds_3 η l) (m + 1) (truncated_composition_in_kernel p (m + 1) ∘ w) = _
  rw [S.link η l h h_ball_bound_2 L (m + 1) _ (lift_reduction_interpolation.zmod_reduction_preserves_property hm hw)]

theorem sum_at_level_m {η l : ℝ} (h : probabilistic_independence_bounds.valid_params_probabilistic_independence_bounds p η l) (h_ball_bound_2 : holds_for_small_eta η l ⊆ support_interval p) (L : iterative_sequence_structure D η l)
    (hm : m < n) {w : saturation_set → ZMod (p ^ n)} (hw : proper_analytic_action_data w) :
    mollifier_function_construction S n (truncate_at_j m ((lo η l).toNNReal • interval_indicator_probabilistic_independence_bounds_3 η l)) w =
      (lo η l).toNNReal • (L.G m).up (m + 1) (truncated_composition_in_kernel p (m + 1) ∘ w) := by
  obtain ⟨hmeas, homogeneous_poly_eval_bound_galois_valuation_analytic_structure, h_homogeneous_in_set⟩ := cone_measure_properties h_ball_bound_2
  rw [cone_measurable_function_identity S hmeas ⟨_, homogeneous_poly_eval_bound_galois_valuation_analytic_structure⟩ hm.le hw, restriction_of_vanishing_function h_homogeneous_in_set, S.g_homogeneous_in_gamma (property_of_transformed_function h_ball_bound_2) _ hm.le hw]
  congr 1
  show S.Z (interval_indicator_probabilistic_independence_bounds_3 η l) m (truncated_composition_in_kernel p m ∘ w) = L.G m (truncated_composition_in_kernel p m ∘ (truncated_composition_in_kernel p (m + 1) ∘ w))
  rw [S.link η l h h_ball_bound_2 L m _ (lift_reduction_interpolation.zmod_reduction_preserves_property hm.le hw)]
  congr 1
  funext ω
  exact (reduction_transitive_probabilistic_independence_bounds (Nat.le_succ m) hm _).symm

theorem sum_of_two_levels {η l : ℝ} (h : probabilistic_independence_bounds.valid_params_probabilistic_independence_bounds p η l) (h_ball_bound_2 : holds_for_small_eta η l ⊆ support_interval p) (L : iterative_sequence_structure D η l)
    (hm : m < n) {w : saturation_set → ZMod (p ^ n)} (hw : proper_analytic_action_data w) (ε ε' : ℝ≥0) :
    mollifier_function_construction S n (ε • truncate_at_j m ((lo η l).toNNReal • interval_indicator_probabilistic_independence_bounds_3 η l) + ε' • truncate_at_j (m + 1) ((lo η l).toNNReal • interval_indicator_probabilistic_independence_bounds_3 η l)) w =
      (lo η l).toNNReal • (ε • (L.G m).up (m + 1) (truncated_composition_in_kernel p (m + 1) ∘ w) ⊞₂ ε' • L.G (m + 1) (truncated_composition_in_kernel p (m + 1) ∘ w)) := by
  obtain ⟨hmeas, homogeneous_poly_eval_bound_galois_valuation_analytic_structure, -⟩ := cone_measure_properties h_ball_bound_2
  have hb := cone_of_scaled_measurable_function (n := n) hm.le hmeas homogeneous_poly_eval_bound_galois_valuation_analytic_structure
  have hb' := cone_of_scaled_measurable_function (n := n) (j := m + 1) hm hmeas homogeneous_poly_eval_bound_galois_valuation_analytic_structure
  rw [P_additive_on_kernel S (cone_closed_under_scalar_mult hb ε) (cone_closed_under_scalar_mult hb' ε') hw, cone_construction_smul S hb ε hw, cone_construction_smul S hb' ε' hw,
    sum_at_level_m S h h_ball_bound_2 L hm hw, sum_at_level_m_plus_1 S h h_ball_bound_2 L hm hw, box_equivariant, smul_smul, smul_smul,
    smul_smul, smul_smul, mul_comm ε, mul_comm ε']

theorem dist_bound_for_sum_approximation {η l : ℝ} (h : probabilistic_independence_bounds.valid_params_probabilistic_independence_bounds p η l) (h_ball_bound_2 : holds_for_small_eta η l ⊆ support_interval p) (hm : m < n) (hk : 3 ≤ N.card)
    (hE : proper_analytic_action_data (pair_height_add E₁ E₂)) (s : OnePoint (ZMod p)) :
    dist (fibonacci_map_zmod_p p N (cone_step_function S n m ((lo η l).toNNReal • interval_indicator_probabilistic_independence_bounds_3 η l) E₁ E₂) s)
        ((N.card : ℝ≥0) • cone_convex_combination S n m (N.card : ℝ≥0)⁻¹ ((lo η l).toNNReal • interval_indicator_probabilistic_independence_bounds_3 η l) E₁ E₂ s) ≤
      lo η l * (η * √(2 * log_ratio_expr η)) := by
  obtain ⟨L⟩ := nonempty_lift_structure (D := D) h
  obtain ⟨O, complexification_tensor_lift_2, -, -⟩ := L.step m
  have h_k_exists_3 : proper_analytic_action_data (pair_height_add (truncated_composition_in_kernel p (m + 1) ∘ E₁) (truncated_composition_in_kernel p (m + 1) ∘ E₂)) := lift_reduction_interpolation.zmod_reduction_pair_property hm hm hE
  have hlo : 0 < lo η l := by
    unfold lo
    have := h.height_one_inv_le_two; have := h.eta_lt_quarter
    nlinarith
  have exp_nilpotent_intertiner : 2 * Real.exp (log_ratio_expr η) ≤ (N.card : ℝ) * ((1 : ℝ≥0) : ℝ) := by
    have h0 := h.eta_pos
    have h4 := h.eta_lt_quarter
    have hpos : 0 < (1 + η / 2) / (1 - η / 4) := div_pos (by linarith) (by linarith)
    have hle : (1 + η / 2) / (1 - η / 4) ≤ 3 / 2 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    have hk' : (3 : ℝ) ≤ N.card := by exact_mod_cast hk
    unfold log_ratio_expr
    rw [Real.exp_log hpos, NNReal.coe_one, mul_one]
    linarith
  have key := valuation_lift_structure.Lift.lift_exponential_bound_spectral_lift_constructions h (L.good m) h_k_exists_3 N complexification_tensor_lift_2 (α := 1) le_rfl exp_nilpotent_intertiner s
  have divisibility : dist (((N.card : ℝ≥0) * (lo η l).toNNReal)⁻¹ • fibonacci_map_zmod_p p N (fun v => (lo η l).toNNReal •
        scaled_ker_projection (fun E => (1 - 1 : ℝ≥0) • (L.G m).up (m + 1) E ⊞₂ (1 : ℝ≥0) • L.G (m + 1) E) ((L.G m).up (m + 1))
          (truncated_composition_in_kernel p (m + 1) ∘ E₁) (truncated_composition_in_kernel p (m + 1) ∘ E₂) v) s)
        (scaled_ker_projection (fun E => (1 - (1 - (N.card : ℝ≥0)⁻¹)) • (L.G m).up (m + 1) E ⊞₂ (1 - (N.card : ℝ≥0)⁻¹) • L.G (m + 1) E)
          (fun E => (1 - (N.card : ℝ≥0)⁻¹) • (L.G m).up (m + 1) E ⊞₂ (N.card : ℝ≥0)⁻¹ • L.G (m + 1) E)
          (truncated_composition_in_kernel p (m + 1) ∘ E₁) (truncated_composition_in_kernel p (m + 1) ∘ E₂) s) ≤ η * √(2 * log_ratio_expr η) / N.card := key.2.2
  have wronskian_valuation_bounds : (fun E => (1 - 1 : ℝ≥0) • (L.G m).up (m + 1) E ⊞₂ (1 : ℝ≥0) • L.G (m + 1) E) = L.G (m + 1) := by
    funext E
    simp [normed_smul_metric_space.zero_smul']
  rw [wronskian_valuation_bounds] at divisibility
  have epsilon_minus_one_mem : (N.card : ℝ≥0)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ N.card))
  rw [tsub_tsub_cancel_of_le epsilon_minus_one_mem] at divisibility
  have almost_every : cone_step_function S n m ((lo η l).toNNReal • interval_indicator_probabilistic_independence_bounds_3 η l) E₁ E₂ = fun v => (lo η l).toNNReal •
      scaled_ker_projection (L.G (m + 1)) ((L.G m).up (m + 1)) (truncated_composition_in_kernel p (m + 1) ∘ E₁) (truncated_composition_in_kernel p (m + 1) ∘ E₂) v := by
    funext v
    exact cone_step_function_decomposition S h h_ball_bound_2 L hm hE v
  have hU := (single_update_comb_eq (p := p) hE s).1
  have h_t_zero_beyond_m : cone_convex_combination S n m (N.card : ℝ≥0)⁻¹ ((lo η l).toNNReal • interval_indicator_probabilistic_independence_bounds_3 η l) E₁ E₂ s =
      (lo η l).toNNReal • scaled_ker_projection (fun E => (N.card : ℝ≥0)⁻¹ • (L.G m).up (m + 1) E ⊞₂ (1 - (N.card : ℝ≥0)⁻¹) • L.G (m + 1) E)
          (fun E => (1 - (N.card : ℝ≥0)⁻¹) • (L.G m).up (m + 1) E ⊞₂ (N.card : ℝ≥0)⁻¹ • L.G (m + 1) E)
          (truncated_composition_in_kernel p (m + 1) ∘ E₁) (truncated_composition_in_kernel p (m + 1) ∘ E₂) s := by
    unfold cone_convex_combination cone_construction_cone_evaluation_decomposition_2 scaled_ker_projection
    rw [sum_of_two_levels S h h_ball_bound_2 L hm (proper_analytic_action_data.prod_fst_x hU), sum_of_two_levels S h h_ball_bound_2 L hm (proper_analytic_action_data.snd hU), ← box_equivariant,
      cone_truncation_composition hm, cone_truncation_composition_alt]
  rw [almost_every, h_t_zero_beyond_m, smul_smul]
  set X := fibonacci_map_zmod_p p N (fun v => (lo η l).toNNReal •
    scaled_ker_projection (L.G (m + 1)) ((L.G m).up (m + 1)) (truncated_composition_in_kernel p (m + 1) ∘ E₁) (truncated_composition_in_kernel p (m + 1) ∘ E₂) v) s
  set c : ℝ≥0 := (N.card : ℝ≥0) * (lo η l).toNNReal with hc
  have hcpos : 0 < c := mul_pos (by exact_mod_cast (by omega : 0 < N.card)) (Real.toNNReal_pos.mpr hlo)
  have hX : X = c • (c⁻¹ • X) := by rw [smul_smul, mul_inv_cancel₀ hcpos.ne', one_smul]
  rw [hX, normed_smul_metric_space.dist_smul_eq_mul_dist_v2]
  have h_basis_ext : (c : ℝ) = N.card * lo η l := by
    rw [hc, NNReal.coe_mul, Real.coe_toNNReal _ hlo.le, NNReal.coe_natCast]
  have h_k_pos : (0 : ℝ) < N.card := by exact_mod_cast (by omega : 0 < N.card)
  calc (c : ℝ) * dist (c⁻¹ • X) _ ≤ c * (η * √(2 * log_ratio_expr η) / N.card) :=
        mul_le_mul_of_nonneg_left divisibility c.coe_nonneg
    _ = lo η l * (η * √(2 * log_ratio_expr η)) := by
        rw [h_basis_ext, div_eq_mul_inv]
        have hinv : (N.card : ℝ) * (N.card : ℝ)⁻¹ = 1 := mul_inv_cancel₀ h_k_pos.ne'
        linear_combination (lo η l * (η * √(2 * log_ratio_expr η))) * hinv

end additive_combinatorics_sieve.Cone
