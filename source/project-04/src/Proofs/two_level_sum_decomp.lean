import Proofs.lattice_approximation_construction_2
import Proofs.lift_measure_construction
import Proofs.convolution_shift_compat
import Proofs.zmod_gauss_sum_reduction

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.lattice_approximation_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.weighted_triple_approximation entropy_decomposition_determinant.probabilistic_independence_bounds.approximation_data_height_comparison_framework entropy_decomposition_determinant.probabilistic_independence_bounds.lift_reduction_interpolation normed_smul_metric_space

theorem two_level_sum_decomposition_distance_main : two_level_sum_decomposition_and_distance := by
  intro p _ _ W _ n j k l η Δ D L c E₁ E₂ Z y x h hj hk hc hE hi hy hx s
  obtain ⟨O, hG', -⟩ := L.step j
  have hG := L.good j
  have hj' : j + 1 ≤ n := hj
  have h_up_eq : ((L.G j).up (j + 1)).up n = (L.G j).up n := up_transitivity j.le_succ hj' _
  have shift : convolution_shift_compatibility_convolution_shift_and_tower_norm_bounds (reduction_structure_residue_map_module_structure.mul (epsilon_bound_lo η l) ((L.G (j + 1)).up n)) (reduction_structure_residue_map_module_structure.mul (epsilon_bound_lo η l) ((L.G j).up n)) := by
    refine convolution_shift_compatibility_convolution_shift_and_tower_norm_bounds.smul (fun L₁ L₂ hL => ?_) _
    rw [← h_up_eq]
    exact up_preserves_additive_shift_identity hj' (fun _ _ hL' => by simpa only [one_smul] using hG'.shift h hG le_rfl hL') hL
  have label : ∀ t : ℤ, approximation_step_frobenius_approximation_convergence (reduction_structure_residue_map_module_structure.mul (epsilon_bound_lo η l) ((L.G (j + 1)).up n)) (reduction_structure_residue_map_module_structure.mul (epsilon_bound_lo η l) ((L.G j).up n)) E₁ E₂
      (pair_index_to_nat p t) = x t := fun t => (shift.eval_add_shift_formula hE t).trans (hx t).symm
  have tag_of : approximation_step_frobenius_approximation_convergence (reduction_structure_residue_map_module_structure.mul (epsilon_bound_lo η l) ((L.G (j + 1)).up n)) (reduction_structure_residue_map_module_structure.mul (epsilon_bound_lo η l) ((L.G j).up n)) E₁ E₂ =
      approximation_step_frobenius_approximation_convergence (reduction_structure_residue_map_module_structure.mul (epsilon_bound_lo η l) (L.G (j + 1))) (reduction_structure_residue_map_module_structure.mul (epsilon_bound_lo η l) ((L.G j).up (j + 1)))
        (valuation_reduced_set p (j + 1) ∘ E₁) (valuation_reduced_set p (j + 1) ∘ E₂) := by
    rw [← up_commutes_with_lift_interpolation_and_zmod_reduction_2 hj', ← h_up_eq]
  have u := pairwise_exponential_sum_preserved_under_reduction hj' hj' hE
  have low : measurable_wrt (shifted_pair (valuation_reduced_set p (j + 1) ∘ E₁) (valuation_reduced_set p (j + 1) ∘ E₂)) (shifted_pair E₁ E₂) := fun _ _ e =>
    congrArg (fun a : ZMod (p ^ n) × ZMod (p ^ n) => (valuation_reduced_set p (j + 1) a.1, valuation_reduced_set p (j + 1) a.2)) e
  have ext := (pair_index_injective hc).extend_apply y fun _ => 0
  have hq := hG'.smul h hG (epsilon_bound_lo η l)
  rw [mul_one] at hq
  refine ⟨?_, ?_⟩
  · rw [sum_eval_eq_integral_eval (w := fun v => _ ⊞₂ _) fun v => congrArg₂ (· ⊞₂ ·) (label (c v)) (ext v),
      sum_eval_eq_integral_eval fun v => label (c v), sum_eval_eq_integral_eval ext, tag_of]
    refine hq.lift_additivity_over_finset h hG u _ (hi.mono low fun _ _ e => e) _ (fun v fatou_component => ?_) _
    obtain ⟨i, rfl⟩ : ∃ i, pair_index_to_nat p (c i) = v := by simpa [sl3_generators] using fatou_component
    exact (ext i).symm ▸ hy i
  · have hk' : 2 * Real.exp (eval_option_pl_u η) ≤ ((sl3_generators p c).card : ℝ) * ((1 : ℝ≥0) : ℝ) := by
      have e := h.le_eta.2.2
      have bounded_rational_projection_with_lifting_main_implication_chains := h.eta_lt_quarter
      have unit_shift_lemma : (3 : ℝ) ≤ k := by exact_mod_cast hk
      rw [three_point_set_card hc, NNReal.coe_one, mul_one]
      linarith
    have matrix_patch := (hG'.lift_unit_scale_construction h hG u (sl3_generators p c) le_rfl hk' (pair_index_to_nat p s)).2.1
    have T_r_determine_point : (fun v => (lo η l).toNNReal • approximation_step_frobenius_approximation_convergence (fun E => (1 - 1 : ℝ≥0) • (L.G j).up (j + 1) E ⊞₂
        (1 : ℝ≥0) • L.G (j + 1) E) ((L.G j).up (j + 1)) (valuation_reduced_set p (j + 1) ∘ E₁) (valuation_reduced_set p (j + 1) ∘ E₂) v) =
        approximation_step_frobenius_approximation_convergence (reduction_structure_residue_map_module_structure.mul (epsilon_bound_lo η l) (L.G (j + 1))) (reduction_structure_residue_map_module_structure.mul (epsilon_bound_lo η l) ((L.G j).up (j + 1)))
          (valuation_reduced_set p (j + 1) ∘ E₁) (valuation_reduced_set p (j + 1) ∘ E₂) := funext fun v => by
      simp only [approximation_step_frobenius_approximation_convergence, tsub_self, normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_2, midpoint_zero_left, one_smul, smul_sup_x, epsilon_bound_lo]
    rw [sum_eval_eq_integral_eval fun v => label (c v), ← label s, tag_of, ← T_r_determine_point]
    rw [three_point_set_card hc] at matrix_patch
    exact matrix_patch

end bounded_height_framework.E.lattice_approximation_construction
