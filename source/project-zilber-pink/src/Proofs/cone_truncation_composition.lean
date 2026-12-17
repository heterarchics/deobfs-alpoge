module
public import Proofs.spectrum_truncation_bounds
public import Proofs.lift_decomposition_bounds
public import Proofs.lift_extension_structure_2
public import Proofs.zmod_gauss_sum_reduction
public import Proofs.teichmuller_measure_bounds

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.Cone
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations

variable {p : ℕ} [Fact p.Prime]

theorem cone_truncation_composition {n j : ℕ} (hj : j ≤ n) (E₁ E₂ : saturation_set → ZMod (p ^ n)) (v : OnePoint (ZMod p)) :
    truncated_composition_in_kernel p j ∘ one_point_linear_combo E₁ E₂ v = one_point_linear_combo (truncated_composition_in_kernel p j ∘ E₁) (truncated_composition_in_kernel p j ∘ E₂) v := by
  induction v using OnePoint.rec with
  | infty => rfl
  | coe s =>
    funext ω
    simp only [Function.comp, one_point_linear_combo]
    rw [reduction_additive hj, residue_map_multiplicative_valuation_subring_residue_4 hj]
    congr 2
    unfold truncated_composition_in_kernel
    rw [ZMod.val_natCast, ZMod.natCast_eq_natCast_iff', Nat.mod_mod_of_dvd _ (pow_dvd_pow p hj)]

theorem cone_truncation_composition_alt {n j : ℕ} (E₁ E₂ : saturation_set → ZMod (p ^ n)) (v : OnePoint (ZMod p)) :
    truncated_composition_in_kernel p j ∘ one_point_swap_combo E₁ E₂ v = one_point_swap_combo (p := p) (truncated_composition_in_kernel p j ∘ E₁) (truncated_composition_in_kernel p j ∘ E₂) v := by
  induction v using OnePoint.rec with
  | infty => rfl
  | coe s => rfl

theorem cone_measure_properties {η l : ℝ} (h_ball_bound_2 : holds_for_small_eta η l ⊆ support_interval p) :
    Measurable ((lo η l).toNNReal • interval_indicator_probabilistic_independence_bounds_3 η l) ∧ (∀ μ, ((lo η l).toNNReal • interval_indicator_probabilistic_independence_bounds_3 η l) μ ≤ (lo η l).toNNReal) ∧
      ∀ μ ∉ support_interval p, ((lo η l).toNNReal • interval_indicator_probabilistic_independence_bounds_3 η l) μ = 0 := by
  refine ⟨(measurable_const.indicator measurableSet_Ioo).const_smul _, fun μ => ?_, fun μ hμ => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, interval_indicator_probabilistic_independence_bounds_3]
    by_cases h : μ ∈ holds_for_small_eta η l
    · simp [Set.indicator_of_mem h]
    · simp [Set.indicator_of_notMem h]
  · have : μ ∉ holds_for_small_eta η l := fun h => hμ (h_ball_bound_2 h)
    simp [interval_indicator_probabilistic_independence_bounds_3, Set.indicator_of_notMem this]

variable {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {n : ℕ} {N : Finset (OnePoint (ZMod p))}
  {E₁ E₂ : saturation_set → ZMod (p ^ n)}

theorem cone_step_function_decomposition {η l : ℝ} (h : probabilistic_independence_bounds.valid_params_probabilistic_independence_bounds p η l) (h_ball_bound_2 : holds_for_small_eta η l ⊆ support_interval p) (L : iterative_sequence_structure D η l) {m : ℕ}
    (hm : m < n) (hE : proper_analytic_action_data (pair_height_add E₁ E₂)) (v : OnePoint (ZMod p)) :
    cone_construction_cone_evaluation_decomposition_2 S n (truncate_at_j (m + 1) ((lo η l).toNNReal • interval_indicator_probabilistic_independence_bounds_3 η l)) (truncate_at_j m ((lo η l).toNNReal • interval_indicator_probabilistic_independence_bounds_3 η l)) E₁ E₂ v =
      (lo η l).toNNReal • scaled_ker_projection (L.G (m + 1)) ((L.G m).up (m + 1)) (truncated_composition_in_kernel p (m + 1) ∘ E₁) (truncated_composition_in_kernel p (m + 1) ∘ E₂) v := by
  obtain ⟨hmeas, homogeneous_poly_eval_bound_galois_valuation_analytic_structure, h_homogeneous_in_set⟩ := cone_measure_properties h_ball_bound_2
  have hU := (single_update_comb_eq (p := p) hE v).1
  have h1 : proper_analytic_action_data (one_point_linear_combo E₁ E₂ v) := proper_analytic_action_data.prod_fst_x hU
  have h2 : proper_analytic_action_data (one_point_swap_combo E₁ E₂ v) := proper_analytic_action_data.snd hU
  unfold cone_construction_cone_evaluation_decomposition_2 scaled_ker_projection
  rw [cone_measurable_function_identity S hmeas ⟨_, homogeneous_poly_eval_bound_galois_valuation_analytic_structure⟩ hm h1, cone_measurable_function_identity S hmeas ⟨_, homogeneous_poly_eval_bound_galois_valuation_analytic_structure⟩ hm.le h2, restriction_of_vanishing_function h_homogeneous_in_set,
    S.g_homogeneous_in_gamma (property_of_transformed_function h_ball_bound_2) _ hm h1, S.g_homogeneous_in_gamma (property_of_transformed_function h_ball_bound_2) _ hm.le h2, box_equivariant]
  congr 2
  · show S.Z (interval_indicator_probabilistic_independence_bounds_3 η l) (m + 1) (truncated_composition_in_kernel p (m + 1) ∘ one_point_linear_combo E₁ E₂ v) = _
    rw [cone_truncation_composition hm, S.link η l h h_ball_bound_2 L (m + 1) _ (by rw [← cone_truncation_composition hm]; exact lift_reduction_interpolation.zmod_reduction_preserves_property hm h1)]
  · show S.Z (interval_indicator_probabilistic_independence_bounds_3 η l) m (truncated_composition_in_kernel p m ∘ one_point_swap_combo E₁ E₂ v) = L.G m (truncated_composition_in_kernel p m ∘ one_point_swap_combo (truncated_composition_in_kernel p (m + 1) ∘ E₁) (truncated_composition_in_kernel p (m + 1) ∘ E₂) v)
    rw [S.link η l h h_ball_bound_2 L m _ (lift_reduction_interpolation.zmod_reduction_preserves_property hm.le h2)]
    congr 1
    induction v using OnePoint.rec with
    | infty => funext ω; exact (reduction_transitive_probabilistic_independence_bounds (Nat.le_succ m) hm _).symm
    | coe s => funext ω; exact (reduction_transitive_probabilistic_independence_bounds (Nat.le_succ m) hm _).symm

end additive_combinatorics_sieve.Cone
