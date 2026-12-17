module

public import Proofs.probabilistic_independence_bounds
import Proofs.zmod_nontrivial_element
import Proofs.tower_norm_interpolation

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space

private def sub_fin_succ {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W}
    {n : ℕ} {η l : ℝ} (T : algebraic_cocycle_data D n η l) (h : valid_params_probabilistic_independence_bounds p η l) : flat_sequence W n l η where
  G := T.G
  q := T.q
  f := T.f
  G_at_zero_vanishes E _ := T.G_at_zero_vanishes E
  G_satisfies_property := T.G_satisfies_property
  h_le_refl j hj := T.G_monotone_in_A j j le_rfl hj
  g_negation_symmetry j hj E hE := by rw [← T.g_invariant_under_unit_scaling j hj (-1) E hE]; simp
  cocycle_well_defined j hj E E' _ _ := T.cocycle_well_defined j hj E E'
  G_monotone_in_A := T.g_bounded_by_scaled_W
  norm_moment_bound j hj E hE := ⟨(T.inner_product_top_with_g_formula j hj E hE).2, canonical_submodule_pair.tower_element_norm_property T (le_trans (by norm_num) h.prime_bound_3) hj hE⟩
  interpolation_properties j hj α hα := funext (canonical_submodule_pair.distance_scaling_convolution_shift_and_tower_norm_bounds (T.G j) (T.G (j + 1)) hα.1) ▸
    (T.interpolation_properties j hj _ (Real.toNNReal_le_one.2 hα.2)).1
  tower_eval_le_scaled j hj α hα := funext (canonical_submodule_pair.distance_scaling_convolution_shift_and_tower_norm_bounds (T.G j) (T.G (j + 1)) hα.1) ▸
    (T.interpolation_properties j hj _ (Real.toNNReal_le_one.2 hα.2)).2.1
  interpolation_bound_convolution_shift_and_tower_norm_bounds _ hj _ hα _ hE := canonical_submodule_pair.interpolation_bound_convolution_shift_and_tower_norm_bounds T hj h hα hE
  h_eqv_measurable := T.h_eqv_measurable
  Q_leq_hom_subgroup := T.Q_leq_hom_subgroup
  cocycle_norm_bound := T.cocycle_norm_bound
  transform_G_has_property := T.transform_G_has_property
  f_eval_valuation_le_one := T.gauss_sum_le_W_bound
  norm_sq_eq_log_p := T.norm_sq_eq_log_p
  moment_bound j hj E₁ E₂ hE := (T.lift_pair_integrality j hj 1 le_rfl E₁ E₂ hE).2.2.2
  p_div_congruence j hj _ _ _ _ hE hs := canonical_submodule_pair.convolution_shift_compatibility_convolution_shift_and_tower_norm_bounds.convolution_shift_compat_mod_p_congruence (T.cocycle_action j hj) hE hs
  prime_ge7_tower_bound _ hj _ hr _ _ hE := canonical_submodule_pair.prime_ge7_tower_bound T hj hE h.prime_bound_3 hr
  h_nonpositive_field j hj ρ hρ E hE := (T.scaled_lift_distance_bound j hj ρ hρ).imp (·.valid_implies_well_formed E hE) (· E hE)
  prob_indep_bound_4 j hj ϱ h_kernel_cond E E' hE := by
    have hl : height_inv_real_le_two E E' p = fun ω => E ω + p * E' ω := by ext; simp [height_inv_real_le_two]
    exact hl ▸ T.cocycle_shift_bound j hj _ ϱ (Real.toNNReal_le_iff_le_coe.2 h_kernel_cond) E E' hE
  exponential_bound_lemma_convolution_shift_and_tower_norm_bounds _ hj _ _ s _ _ _ hk hc hα hα₁ hE := canonical_submodule_pair.exponential_bound_lemma_convolution_shift_and_tower_norm_bounds T hj hE hk hc h hα hα₁ s
  scaled_tower_distance_bound _ hj _ _ s _ _ hk hc hE := canonical_submodule_pair.scaled_tower_distance_bound T hj hE hk hc s

end entropy_decomposition_determinant.probabilistic_independence_bounds
