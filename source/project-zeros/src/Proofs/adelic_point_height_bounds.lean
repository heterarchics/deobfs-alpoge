module

public import Proofs.lattice_filtration_expansion

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.lattice_element_bounds_and_evaluations
open normed_smul_metric_space Finset

theorem lebesgue_dominated_integral_bound {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume a b) {g : ℝ → ℝ≥0∞} (hg : ∫⁻ t, g t ≠ ∞)
    (h : ∀ t, ENNReal.ofReal (f t) ≤ g t) : ∫ t in a..b, f t ≤ (∫⁻ t, g t).toReal := by
  rw [intervalIntegral.integral_of_le hab, integral_eq_lintegral_pos_part_sub_lintegral_neg_part
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 hf)]
  refine (sub_le_self _ ENNReal.toReal_nonneg).trans (ENNReal.toReal_mono hg ?_)
  exact (lintegral_mono fun t => h t).trans (setLIntegral_le_lintegral _ _)

variable {K : Type} [Field K] [Infinite K] {M : finite_strict_complete_distance.{0} K} {hM : M.top_val = 1} (L : term_znkbkc M hM)

theorem eval_preserves_first_component (s : K) (ξ : step_function_structure_entropy_decomposition_determinant L.S) : (L.eval_at_point_integrated_degree_energy s ξ).step_mean = ξ.step_mean := step_function_structure_entropy_decomposition_determinant.map_preserves_mean _ _ _ ξ

theorem iterate_shift_by_k {k : ℕ} {c : Fin k → K} (hc : Function.Injective c) (U : Fin k → M.Sub Unit) :
    ∃ H : step_function_structure_entropy_decomposition_determinant L.S, (∀ s, L.eval_at_point_integrated_degree_energy s H = (canonical_cone_element hM hc U).support_pair (s, 1)) ∧
      L.integrated_degree H ≤ ENNReal.ofReal (canonical_cone_element hM hc U).sup_value ∧
      ∀ (ξ : step_function_structure_entropy_decomposition_determinant L.S) (R : ℝ), 0 ≤ R → step_function_threshold_probabilistic_independence_bounds ξ R → L.integrated_degree ξ ≠ ∞ →
        ∑ v, inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule (U v)) (L.eval_at_point_integrated_degree_energy (c v) ξ) - (L.integrated_degree ξ).toReal ≤ inner_product_form ξ H := by
  obtain ⟨H, homogeneous_form_eval_diophantine_approximation_main_2, main_theorem_assembly_3, hip⟩ := L.hn (build_frame_data_probabilistic_independence_bounds_3 c hc U)
  have ev : ∀ s, L.eval_at_point_integrated_degree_energy s H = (canonical_cone_element hM hc U).support_pair (s, 1) := fun s => step_function_structure_entropy_decomposition_determinant.ext (funext (homogeneous_form_eval_diophantine_approximation_main_2 s))
  refine ⟨H, ev, main_theorem_assembly_3, fun ξ R hR hξ fin => ?_⟩
  have bundle : ∀ v, inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule (U v)) (L.eval_at_point_integrated_degree_energy (c v) ξ) = -R * val (U v) +
      ∫ a in -R..R, inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule ((L.eval_at_point_integrated_degree_energy (c v) ξ).step a)) (step_function_structure_entropy_decomposition_determinant.of_submodule (U v)) := fun v => by
    have hr := (L.shift_preserves_boundedness_integrated_degree_energy (c v)).2 hξ
    rw [inner_symm_normed_cone_structure, step_function_structure_entropy_decomposition_determinant.step_integral_formula_orthogonal_pair_lattice_steps_2 hR hr.1 hr.2, step_function_structure_entropy_decomposition_determinant.step_mean_eq_val]
  have i₁ : ∀ v, IntervalIntegrable (fun a => inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule ((L.eval_at_point_integrated_degree_energy (c v) ξ).step a)) (step_function_structure_entropy_decomposition_determinant.of_submodule (U v)))
      volume (-R) R := fun v => step_function_structure_entropy_decomposition_determinant.interval_integrable_step_composition_orthogonal_pair_lattice_steps_3 _ _ _ _
  have i₂ : IntervalIntegrable (fun a => ∑ v, inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule ((L.eval_at_point_integrated_degree_energy (c v) ξ).step a)) (step_function_structure_entropy_decomposition_determinant.of_submodule (U v)))
      volume (-R) R := (IntervalIntegrable.sum univ fun v _ => i₁ v).congr fun a _ => by simp
  have i₃ := step_function_structure_entropy_decomposition_determinant.interval_integrable_step_composition_orthogonal_pair_lattice_steps_3 ξ H (-R) R
  have key := lebesgue_dominated_integral_bound (by linarith : -R ≤ R) (g := fun a => L.dg (ξ.step a))
    (f := fun a => ∑ v, inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule ((L.eval_at_point_integrated_degree_energy (c v) ξ).step a)) (step_function_structure_entropy_decomposition_determinant.of_submodule (U v)) -
      inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule (ξ.step a)) H) (i₂.sub i₃) fin fun a => by
    by_cases hx : L.dg (ξ.step a) = ∞
    · simp [hx]
    refine ENNReal.ofReal_le_of_le_toReal ?_
    have := hip U c (fun _ => rfl) (fun _ => rfl) (ξ.step a) hx
    simp only [step_function_structure_entropy_decomposition_determinant.pairing_of_L_eq_inf_val, inf_comm] at this ⊢
    exact sub_le_comm.1 this
  rw [intervalIntegral.integral_sub i₂ i₃,
    intervalIntegral.integral_finsetSum fun v _ => i₁ v] at key
  change _ ≤ (L.integrated_degree ξ).toReal at key
  rw [step_function_structure_entropy_decomposition_determinant.step_integral_formula_orthogonal_pair_lattice_steps_2 hR hξ.1 hξ.2, ← eval_preserves_first_component L 0, ev, construction_value_is_sum]
  simp only [bundle, sum_add_distrib, ← mul_sum]
  exact sub_le_iff_le_add'.2 (by linarith [key])

variable {L} {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → K} {ϑ : ℝ≥0} {r : ℕ} {π : ℝ}
  {z : ι → M.F} {ξ : step_function_structure_entropy_decomposition_determinant L.S}

def auxiliary_error_expression (L : term_znkbkc M hM) (ν : ι → K) (ϑ : ℝ≥0) (r : ℕ) (z : ι → M.F) (ξ : step_function_structure_entropy_decomposition_determinant L.S)
    (σ : Fin (2 * r) → ι) : ℝ :=
  -(r * ϑ) * ξ.step_mean + ϑ * (∑ v, inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule (approximation_step_frobenius_approximation_convergence ϑ r z σ v)) (L.eval_at_point_integrated_degree_energy (ν (σ v)) ξ) - (L.integrated_degree ξ).toReal)

theorem expectation_equals_error_term (h_threshold_pos : 0 < ϑ) (hz : ∀ i, step_function_periodic_bounded (z i) ϑ (r * ϑ)) (ξ : step_function_structure_entropy_decomposition_determinant L.S) :
    (𝔼 σ : Fin (2 * r) → ι, auxiliary_error_expression L ν ϑ r z ξ σ) = L.linear_energy_functional ν ϑ z ξ := by
  have eta_decay_rate : ∀ i, inner_product_form (z i) (L.eval_at_point_integrated_degree_energy (ν i) ξ) = -(r * ϑ) * ξ.step_mean +
      ϑ * ∑ v, inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule (step_submodule_probabilistic_independence_bounds_3 ϑ r (z i) v)) (L.eval_at_point_integrated_degree_energy (ν i) ξ) := fun i => by
    rw [step_function_identity_lattice_element_bounds_and_evaluations h_threshold_pos (hz i), eval_preserves_first_component]; rfl
  have node : ∀ v : Fin (2 * r), (𝔼 σ : Fin (2 * r) → ι, inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule (approximation_step_frobenius_approximation_convergence ϑ r z σ v))
      (L.eval_at_point_integrated_degree_energy (ν (σ v)) ξ)) = 𝔼 i, inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule (step_submodule_probabilistic_independence_bounds_3 ϑ r (z i) v)) (L.eval_at_point_integrated_degree_energy (ν i) ξ) :=
    fun v => expectation_of_random_index (fun i => inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule (step_submodule_probabilistic_independence_bounds_3 ϑ r (z i) v)) (L.eval_at_point_integrated_degree_energy (ν i) ξ)) v
  simp only [auxiliary_error_expression, term_znkbkc.linear_energy_functional, eta_decay_rate, mul_sub, expect_add_distrib, expect_sub_distrib,
    ← mul_expect, Fintype.expect_const, expect_sum_comm, node]
  ring

omit [Fintype ι] [Nonempty ι] in
theorem auxiliary_expression_upper_bound_lattice_element_bounds_and_evaluations_3 (hξ : step_function_threshold_probabilistic_independence_bounds ξ (r * ϑ)) (σ : Fin (2 * r) → ι) :
    auxiliary_error_expression L ν ϑ r z ξ σ ≤ 3 * (r * ϑ) ^ 2 := by
  have hm : top_val (M.Sub Unit) = 1 := hM
  have hn : norm_from_origin ξ ≤ r * ϑ := bound_implies_norm_leq L.top_val_eq_one (by positivity) hξ
  have h₁ := (abs_le.1 ((absolute_value_leq_norm L.top_val_eq_one ξ).trans hn)).1
  have h₂ : ∑ v, inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule (approximation_step_frobenius_approximation_convergence ϑ r z σ v)) (L.eval_at_point_integrated_degree_energy (ν (σ v)) ξ) ≤ 2 * r * (r * ϑ) := by
    refine (Finset.sum_le_sum fun v _ => (le_abs_self _).trans ((evaluation_bounded_by_norm hm _ _).trans
      ((L.shift_preserves_some_invariant _ ξ).le.trans hn))).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  have h₃ := mul_le_mul_of_nonneg_left (by linarith [(L.integrated_degree ξ).toReal_nonneg] :
    _ - (L.integrated_degree ξ).toReal ≤ 2 * r * (r * ϑ)) ϑ.coe_nonneg
  have h₄ := mul_le_mul_of_nonneg_left h₁ (by positivity : (0 : ℝ) ≤ r * ϑ)
  have h₅ : -(r * ϑ) * ξ.step_mean ≤ ((r : ℝ) * ϑ) ^ 2 := by nlinarith [h₄]
  have h₆ : (ϑ : ℝ) * (2 * r * (r * ϑ)) = 2 * ((r : ℝ) * ϑ) ^ 2 := by ring
  rw [auxiliary_error_expression]
  linarith

theorem height_propagation_under_approximation (h_threshold_pos : 0 < ϑ) (hν : ultraproduct_transfer_framework ν π) (hπ : 2 * r * π ≤ 1)
    (hz : ∀ i, step_function_threshold_probabilistic_independence_bounds (z i) (r * ϑ)) (hξ : L.quadratic_energy_minimizer ν ϑ z ξ) : step_function_threshold_probabilistic_independence_bounds ξ (r * ϑ) := by
  have h_eval_split_def : (0 : ℝ) < ϑ := h_threshold_pos
  obtain ⟨ζ, hζ, hr⟩ := L.chain_has_minimum hν h_eval_split_def (by positivity)
    (by nlinarith [mul_le_mul_of_nonneg_left hπ h_eval_split_def.le]) z hz
  have := hξ.minimizer_stability hζ
  simp only [dist_self, expect_const_zero] at this
  rwa [dist_le_zero.1 this]

theorem exists_close_adelic_point (hξ : L.quadratic_energy_minimizer ν ϑ z ξ) (range : step_function_threshold_probabilistic_independence_bounds ξ (r * ϑ)) {σ : Fin (2 * r) → ι}
    (h : Function.Injective (ν ∘ σ)) : ∃ Ξ : step_function_structure_entropy_decomposition_determinant L.S, (∀ s, L.eval_at_point_integrated_degree_energy s Ξ = scaled_frame_vector_probabilistic_independence_bounds_3 hM ν ϑ r z σ s) ∧
      dist Ξ ξ ^ 2 ≤ defect_at_b hM ν ϑ r z σ + norm_from_origin ξ ^ 2 - auxiliary_error_expression L ν ϑ r z ξ σ := by
  obtain ⟨H, homogeneous_form_eval_diophantine_approximation_main_2, main_theorem_assembly_3, hip⟩ := iterate_shift_by_k L h (approximation_step_frobenius_approximation_convergence ϑ r z σ)
  have ev : ∀ s, L.eval_at_point_integrated_degree_energy s ((ϑ • H).translate_step (-(r * ϑ))) = scaled_frame_vector_probabilistic_independence_bounds_3 hM ν ϑ r z σ s := fun s => by
    rw [term_znkbkc.shift_smul_compat, term_znkbkc.shift_nsmul_compat, homogeneous_form_eval_diophantine_approximation_main_2, injective_formula_lattice_element_bounds_and_evaluations_2 hM h]
  refine ⟨_, ev, ?_⟩
  have hH : L.integrated_degree H ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top main_theorem_assembly_3
  have A := hξ.minimizer_energy_bound (ζ := (ϑ • H).translate_step (-(r * ϑ))) (by
    rw [term_znkbkc.norm_smul_invariance, term_znkbkc.norm_nsmul_homogeneity]; exact ENNReal.mul_ne_top ENNReal.coe_ne_top hH)
  have lift := mul_le_mul_of_nonneg_left (hip ξ _ (by positivity) range hξ.1) ϑ.coe_nonneg
  have deg := mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal (chain_element_nonneg _) main_theorem_assembly_3)
    (sq_nonneg (ϑ : ℝ))
  simp only [term_znkbkc.linear_energy_functional, ev, term_znkbkc.norm_smul_invariance, term_znkbkc.norm_nsmul_homogeneity, ENNReal.toReal_mul,
    ENNReal.coe_toReal, step_function_structure_entropy_decomposition_determinant.mean_shift_linearity, inner_smul_left_nnreal] at A
  rw [dist_sq_expansion_normed_cone_structure, step_function_structure_entropy_decomposition_determinant.mean_shift_linearity, inner_smul_left_nnreal, ← L.shift_preserves_some_invariant 0, ev, defect_at_b, auxiliary_error_expression,
    injective_formula_lattice_element_bounds_and_evaluations_3 hM h, inner_symm_normed_cone_structure H]
  rw [inner_symm_normed_cone_structure H] at A
  simp only [Function.comp] at lift
  nlinarith

theorem expected_error_bound_lattice_element_bounds_and_evaluations_3 (h_threshold_pos : 0 < ϑ) (hν : ultraproduct_transfer_framework ν π) (hπ : 2 * r * π ≤ 1)
    (hz : ∀ i, step_function_periodic_bounded (z i) ϑ (r * ϑ)) (hξ : L.quadratic_energy_minimizer ν ϑ z ξ) :
    ∃ err : (Fin (2 * r) → ι) → ℝ, (∀ σ, 0 ≤ err σ) ∧
      (𝔼 σ, err σ) ≤ 4 * r * ϑ ^ 2 + 14 * r ^ 4 * π * ϑ ^ 2 ∧
      ∀ σ, Function.Injective (ν ∘ σ) → ∀ s,
        dist (scaled_frame_vector_probabilistic_independence_bounds_3 hM ν ϑ r z σ s) (L.eval_at_point_integrated_degree_energy s ξ) ^ 2 ≤ err σ := by
  have range := height_propagation_under_approximation h_threshold_pos hν hπ (fun i => (hz i).2) hξ
  refine ⟨fun σ => defect_at_b hM ν ϑ r z σ + norm_from_origin ξ ^ 2 - auxiliary_error_expression L ν ϑ r z ξ σ + 3 * (r * ϑ) ^ 2 * option_condition ν σ,
    fun σ => ?_, ?_, fun σ h s => ?_⟩
  · by_cases h : Function.Injective (ν ∘ σ)
    · obtain ⟨Ξ, -, hd⟩ := exists_close_adelic_point hξ range h
      simp only [option_condition, h, ite_true, mul_zero, add_zero]
      exact (sq_nonneg _).trans hd
    · simp only [option_condition, h, ite_false, mul_one, non_injective_energy_vanishes hM h]
      nlinarith [auxiliary_expression_upper_bound_lattice_element_bounds_and_evaluations_3 (ν := ν) (z := z) range σ, sq_nonneg (norm_from_origin ξ)]
  · have e := mul_le_mul_of_nonneg_left (expected_indicator_bound (r := r) hν)
      (by positivity : (0 : ℝ) ≤ 3 * (r * ϑ) ^ 2)
    simp only [expect_add_distrib, expect_sub_distrib, ← mul_expect, Fintype.expect_const,
      expectation_equals_error_term h_threshold_pos hz, hξ.minimizer_energy_equals_norm_sq]
    nlinarith [expected_energy_upper_bound_lattice_element_bounds_and_evaluations hM h_threshold_pos hν hz]
  · obtain ⟨Ξ, homogeneous_form_eval_diophantine_approximation_main_2, hd⟩ := exists_close_adelic_point hξ range h
    rw [← homogeneous_form_eval_diophantine_approximation_main_2 s]
    refine (pow_le_pow_left₀ dist_nonneg (L.shift_is_nonexpansive_integrated_degree_energy_3 s Ξ ξ) 2).trans (hd.trans_eq ?_)
    simp [option_condition, h]

end entropy_decomposition_determinant.probabilistic_independence_bounds.lattice_element_bounds_and_evaluations
