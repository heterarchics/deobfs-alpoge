import Proofs.lattice_approximation_construction_2
import Proofs.lift_decomposition
import Proofs.convolution_shift_compat
import Proofs.zmod_reduction_lift

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.lattice_approximation_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.weighted_triple_approximation entropy_decomposition_determinant.probabilistic_independence_bounds.canonical_submodule_pair entropy_decomposition_determinant.probabilistic_independence_bounds.lift_reduction_interpolation normed_smul_metric_space

theorem two_level_sum_decomposition_distance_main : two_level_sum_decomposition_and_distance := by
  intro p _ _ W _ n j k l η Δ D L c E₁ E₂ Z y x h hj hk hc hE hi hy hx s
  obtain ⟨O, hG', -⟩ := L.step j
  have hG := L.good j
  have hj' : j + 1 ≤ n := hj
  have h_up_eq : ((L.G j).up (j + 1)).up n = (L.G j).up n := up_lift_composition_lemma j.le_succ hj' _
  have shift : convolution_shift_compatibility_convolution_shift_and_tower_norm_bounds (divisibility_structure.mul (epsilon_bound_lo η l) ((L.G (j + 1)).up n)) (divisibility_structure.mul (epsilon_bound_lo η l) ((L.G j).up n)) := by
    refine convolution_shift_compatibility_convolution_shift_and_tower_norm_bounds.smul (fun L₁ L₂ hL => ?_) _
    rw [← h_up_eq]
    exact up_preserves_additive_shift_invariance hj' (fun _ _ hL' => by simpa only [one_smul] using hG'.shift h hG le_rfl hL') hL
  have label : ∀ t : ℤ, scaled_ker_projection (divisibility_structure.mul (epsilon_bound_lo η l) ((L.G (j + 1)).up n)) (divisibility_structure.mul (epsilon_bound_lo η l) ((L.G j).up n)) E₁ E₂
      (negated_fin_embedding p t) = x t := fun t => (shift.filtration_step_shift_convolution_identity hE t).trans (hx t).symm
  have tag_of : scaled_ker_projection (divisibility_structure.mul (epsilon_bound_lo η l) ((L.G (j + 1)).up n)) (divisibility_structure.mul (epsilon_bound_lo η l) ((L.G j).up n)) E₁ E₂ =
      scaled_ker_projection (divisibility_structure.mul (epsilon_bound_lo η l) (L.G (j + 1))) (divisibility_structure.mul (epsilon_bound_lo η l) ((L.G j).up (j + 1)))
        (truncated_composition_in_kernel p (j + 1) ∘ E₁) (truncated_composition_in_kernel p (j + 1) ∘ E₂) := by
    rw [← up_commutes_with_pairing_lift_interpolation_and_zmod_reduction hj', ← h_up_eq]
  have u := zmod_reduction_pair_property hj' hj' hE
  have low : measurable_wrt (pair_height_add (truncated_composition_in_kernel p (j + 1) ∘ E₁) (truncated_composition_in_kernel p (j + 1) ∘ E₂)) (pair_height_add E₁ E₂) := fun _ _ e =>
    congrArg (fun a : ZMod (p ^ n) × ZMod (p ^ n) => (truncated_composition_in_kernel p (j + 1) a.1, truncated_composition_in_kernel p (j + 1) a.2)) e
  have ext := (onepoint_image_injective hc).extend_apply y fun _ => 0
  have hq := hG'.smul h hG (epsilon_bound_lo η l)
  rw [mul_one] at hq
  refine ⟨?_, ?_⟩
  · rw [one_point_weighted_sum_evaluation_identity (w := fun v => _ ⊞₂ _) fun v => congrArg₂ (· ⊞₂ ·) (label (c v)) (ext v),
      one_point_weighted_sum_evaluation_identity fun v => label (c v), one_point_weighted_sum_evaluation_identity ext, tag_of]
    refine hq.lift_independent_sum_split h hG u _ (hi.mono low fun _ _ e => e) _ (fun v boolean_component_weight => ?_) _
    obtain ⟨i, rfl⟩ : ∃ i, negated_fin_embedding p (c i) = v := by simpa [onepoint_image_finset_probabilistic_independence_bounds] using boolean_component_weight
    exact (ext i).symm ▸ hy i
  · have hk' : 2 * Real.exp (log_ratio_expr η) ≤ ((onepoint_image_finset_probabilistic_independence_bounds p c).card : ℝ) * ((1 : ℝ≥0) : ℝ) := by
      have e := h.le_good_regime_parameter_bounds.2.2
      have eventually_property_c_at_top := h.eta_lt_quarter
      have unit_shift_lemma : (3 : ℝ) ≤ k := by exact_mod_cast hk
      rw [onepoint_image_card_eq_k hc, NNReal.coe_one, mul_one]
      linarith
    have convex_combination_probabilistic_independence_bounds_3 := (hG'.lift_exponential_bound_spectral_lift_constructions h hG u (onepoint_image_finset_probabilistic_independence_bounds p c) le_rfl hk' (negated_fin_embedding p s)).2.1
    have joint_condition_transfer : (fun v => (lo η l).toNNReal • scaled_ker_projection (fun E => (1 - 1 : ℝ≥0) • (L.G j).up (j + 1) E ⊞₂
        (1 : ℝ≥0) • L.G (j + 1) E) ((L.G j).up (j + 1)) (truncated_composition_in_kernel p (j + 1) ∘ E₁) (truncated_composition_in_kernel p (j + 1) ∘ E₂) v) =
        scaled_ker_projection (divisibility_structure.mul (epsilon_bound_lo η l) (L.G (j + 1))) (divisibility_structure.mul (epsilon_bound_lo η l) ((L.G j).up (j + 1)))
          (truncated_composition_in_kernel p (j + 1) ∘ E₁) (truncated_composition_in_kernel p (j + 1) ∘ E₂) := funext fun v => by
      simp only [scaled_ker_projection, tsub_self, normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3, midpoint_zero_left, one_smul, box_equivariant, epsilon_bound_lo]
    rw [one_point_weighted_sum_evaluation_identity fun v => label (c v), ← label s, tag_of, ← joint_condition_transfer]
    rw [onepoint_image_card_eq_k hc] at convex_combination_probabilistic_independence_bounds_3
    exact convex_combination_probabilistic_independence_bounds_3

end bounded_height_framework.E.lattice_approximation_construction
