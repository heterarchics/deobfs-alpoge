module
public import Proofs.submodule_covering_construction
public import Proofs.monotone_frobenius_valuation

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.integral_scaling_and_lax_approximation
open normed_smul_metric_space matrix_step_filtration_foundations
variable {K : Type} [Field K] [Infinite K] {M : finite_strict_complete_distance.{0} K}
variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable (N : Finset (OnePoint K)) (z : OnePoint K → filtration_structure_filtration_weight_decomposition M) (s : OnePoint K)

omit [Infinite K] in
private theorem step_monotone_smul {M' : finite_strict_complete_distance.{0} K} (π : sub_module_morphism_matrix_step_filtration_foundations M M') {x : M.F} {y : M'.F}
    (h : ∀ a, π.app Unit (x.step a) ≤ y.step a) (t : ℝ≥0) (a : ℝ) :
    π.app Unit ((t • x).step a) ≤ (t • y).step a := by
  rw [step_function_structure_entropy_decomposition_determinant.smul_eq_smul_def, step_function_structure_entropy_decomposition_determinant.smul_eq_smul_def, step_function_structure_entropy_decomposition_determinant.scale_step_eq_div, step_function_structure_entropy_decomposition_determinant.scale_step_eq_div]
  split_ifs <;> simp [step_function_structure_entropy_decomposition_determinant.const_step_eq_ite, h]
  split_ifs <;> simp [π.hom_map_bot_hom_submodule_lattice_action_3]

omit [Infinite K] in
theorem step_monotone_iterate {M' : finite_strict_complete_distance.{0} K} (π : sub_module_morphism_matrix_step_filtration_foundations M M') {x : M.F} {y : M'.F}
    (h : ∀ a, π.app Unit (x.step a) ≤ y.step a) (R : ℕ) (a : ℝ) :
    π.app Unit ((trunc_id_of_bounded R x).step a) ≤ (trunc_id_of_bounded R y).step a := by
  simp only [trunc_id_of_bounded, step_function_structure_entropy_decomposition_determinant.ceil_shift_step_eq, step_function_structure_entropy_decomposition_determinant.restrict_step_eq_ite]
  split_ifs <;> simp [h, π.hom_map_bot_hom_submodule_lattice_action_3]

theorem step_monotone_recursive_construction {M' : finite_strict_complete_distance.{0} K} (π : sub_module_morphism_matrix_step_filtration_foundations M M') (Λ : chain_threshold_structure K) (z' : OnePoint K → filtration_structure_filtration_weight_decomposition M')
    (hz : ∀ v ∈ N, ∀ a, π.app Unit ((z v).step a) ≤ (z' v).step a) (f : ℕ) (a : ℝ) :
    π.app Unit ((frobenius_twist_evaluation Λ N z s f).step a) ≤ (frobenius_twist_evaluation Λ N z' s f).step a := by
  refine step_monotone_smul π (fun b => π.module_map_preserves_step_bound _ _ rfl (fun v c => ?_) (one_point_coord_nonzero _) b) _ a
  classical
  obtain ⟨w, hw, hwv⟩ := Finset.mem_image.1 ((N.image (Λ.factorization_exponent_stability_result f)).equivFin.symm v).2
  refine step_monotone_iterate π (step_monotone_smul π (hz _ ?_) _) _ c
  rwa [← hwv, chain_threshold_structure.up_then_down_is_id]

theorem lax {M' : finite_strict_complete_distance.{0} K} (π : sub_module_morphism_matrix_step_filtration_foundations M M') (z' : OnePoint K → filtration_structure_filtration_weight_decomposition M')
    (hz : ∀ v ∈ N, ∀ a, π.app Unit ((z v).step a) ≤ (z' v).step a) (a : ℝ) :
    π.app Unit ((limit_of_frobenius_twists p N z s).step a) ≤ (limit_of_frobenius_twists p N z' s).step a :=
  step_function_structure_entropy_decomposition_determinant.step_bound_preserved_under_limits (π.app Unit).monotone (fun _ _ h => π.minimizer_stability h) (zeta_converges_to_limit p N z s)
    (zeta_converges_to_limit p N z' s) (fun f b => step_monotone_recursive_construction N z s π _ z' hz f b) a

theorem lax_energy_bound (V : filtration_structure_filtration_weight_decomposition M) : ∑ v ∈ N, fin_sum_inclusion V (z v) ≤ fin_sum_inclusion V (limit_of_frobenius_twists p N z s) := by
  have h := sum_seminorm_le_seminorm_sum p N z s V
  rwa [hermitian_trace_form_symmetric (limit_of_frobenius_twists p N z s), Finset.sum_congr rfl fun v _ => hermitian_trace_form_symmetric (z v) V] at h

theorem lax_compatibility (A : lattice_relation_data M) (hA : fin_sum_inclusion (step_function_structure_entropy_decomposition_determinant.lift_equiv A) (limit_of_frobenius_twists p N z s) ≤ ∑ v ∈ N, fin_sum_inclusion (step_function_structure_entropy_decomposition_determinant.lift_equiv A) (z v)) :
    limit_of_frobenius_twists p N (fun v => step_projection A ⊥ bot_le (z v)) s = step_projection A ⊥ bot_le (limit_of_frobenius_twists p N z s) := by
  refine step_function_structure_entropy_decomposition_determinant.antisymmetry_with (fun a => ?_)
    (by simpa only [sum_component, quotient_norm_decomposition_matrix_step_filtration_foundations, step_function_structure_entropy_decomposition_determinant.step_bot_eq_zero, zero_cone_shift_subtraction_properties, sub_zero] using hA)
  obtain ⟨π, hπ⟩ := bottom_quotient_nat_trans_exists A
  have e : ∀ T, lift_zmod_equidistribution_approximation A ⊥ bot_le Unit (π.app Unit T) = T := fun T => by
    obtain ⟨S, rfl⟩ := reindex_surjective_matrix_step_filtration_foundations A ⊥ bot_le Unit T; rw [hπ Unit, pi_unit_id, meet_with_A_idempotent]
  rw [step_commutes_with_step, ← e ((limit_of_frobenius_twists p N _ s).step a)]
  exact (lift_zmod_equidistribution_approximation A ⊥ bot_le Unit).monotone
    (lax p N _ s π z (fun v _ b => by rw [step_commutes_with_step, hπ Unit]; exact inf_le_left) a)

theorem lax_monotone_transfer {M' : finite_strict_complete_distance.{0} K} {J : Type} (A : J → lattice_relation_data M) (ρ : ∀ j, sub_module_morphism_matrix_step_filtration_foundations (e_is_idempotent (A j) ⊥ bot_le) M')
    (to_onnf_abbrev : lattice_relation_data M → lattice_relation_data M') (hgr : ∀ S H, to_onnf_abbrev S ≤ H ↔ ∀ j, (ρ j).app Unit (lift_zmod_equidistribution_approximation (A j) ⊥ bot_le Unit S) ≤ H)
    (hA : ∀ j, fin_sum_inclusion (step_function_structure_entropy_decomposition_determinant.lift_equiv (A j)) (limit_of_frobenius_twists p N z s) ≤ ∑ v ∈ N, fin_sum_inclusion (step_function_structure_entropy_decomposition_determinant.lift_equiv (A j)) (z v))
    (z' : OnePoint K → filtration_structure_filtration_weight_decomposition M') (hz : ∀ v a, (z' v).step a = to_onnf_abbrev ((z v).step a)) (a : ℝ) :
    to_onnf_abbrev ((limit_of_frobenius_twists p N z s).step a) ≤ (limit_of_frobenius_twists p N z' s).step a := by
  refine (hgr _ _).2 fun j => ?_
  rw [← step_commutes_with_step, ← lax_compatibility p N z s (A j) (hA j)]
  exact lax p N _ s (ρ j) z' (fun v _ b => by rw [hz, step_commutes_with_step]; exact (hgr _ _).1 le_rfl j) a

theorem combined_bound_scales_linearly {R : ℝ} (hz : ∀ v ∈ N, (z v).bounded_support_step R) : (limit_of_frobenius_twists p N z s).bounded_support_step (N.card * R) := by
  have hc : ∀ c : ℝ, limit_of_frobenius_twists p N (fun _ => (step_function_structure_entropy_decomposition_determinant.const c : filtration_structure_filtration_weight_decomposition M)) s = step_function_structure_entropy_decomposition_determinant.const (N.card * c) := fun c => by
    simpa only [step_function_structure_entropy_decomposition_determinant.zero_shift_eq_const, P_at_zero_equals_zero, Finset.sum_const, nsmul_eq_mul]
      using sum_linear_map p N (fun _ => (0 : filtration_structure_filtration_weight_decomposition M)) s fun _ => c
  refine step_function_structure_entropy_decomposition_determinant.bounded_iff_step_between_constants.2 ⟨fun a => ?_, fun a => ?_⟩
  · simpa only [hc, mul_neg] using sum_step_monotone p N _ z s (fun v boolean_component_weight => (step_function_structure_entropy_decomposition_determinant.bounded_iff_step_between_constants.1 (hz v boolean_component_weight)).1) a
  · simpa only [hc] using sum_step_monotone p N z _ s (fun v boolean_component_weight => (step_function_structure_entropy_decomposition_determinant.bounded_iff_step_between_constants.1 (hz v boolean_component_weight)).2) a

theorem squared_distance_bound_integral_scaling_and_lax_approximation {R : ℝ} (hR : 0 ≤ R) (hz : ∀ v ∈ N, (z v).bounded_support_step R) (O : lattice_relation_data M) :
    dist (step_projection ⊤ O le_top (limit_of_frobenius_twists p N z s)) (limit_of_frobenius_twists p N (fun v => step_projection ⊤ O le_top (z v)) s) ^ 2 ≤
      2 * (N.card * R) * (2 * ∑ v ∈ N, p_adic_norm_formula (z v)) * √(finite_strict_complete_distance.theta_log_map O) := by
  obtain ⟨π, hπ⟩ := top_quotient_nat_trans_exists O
  have hd := step_function_structure_entropy_decomposition_determinant.dist_bound_by_value_difference (preserves_property_matrix_step_filtration_foundations ⊤ O le_top (combined_bound_scales_linearly p N z s hz))
    (combined_bound_scales_linearly p N _ s fun v boolean_component_weight => preserves_property_matrix_step_filtration_foundations ⊤ O le_top (hz v boolean_component_weight)) fun a => by
      rw [step_commutes_with_step, ← hπ Unit]
      exact lax p N z s π _ (fun v _ b => by rw [hπ Unit, step_commutes_with_step]) a
  simp only [sum_component, quotient_norm_decomposition_matrix_step_filtration_foundations, step_function_structure_entropy_decomposition_determinant.eval_top_equals_norm, Finset.sum_sub_distrib] at hd
  have h₂ : -∑ v ∈ N, fin_sum_inclusion (step_function_structure_entropy_decomposition_determinant.lift_equiv O) (z v) ≤ p_adic_norm_formula (step_function_structure_entropy_decomposition_determinant.lift_equiv O) * ∑ v ∈ N, p_adic_norm_formula (z v) := by
    rw [← Finset.sum_neg_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun v _ => (neg_le_abs _).trans (inner_le_norm_mul_norm_normed_cone_structure_3 _ _)
  have hD : ∑ v ∈ N, (z v).step_mean - ∑ v ∈ N, fin_sum_inclusion (step_function_structure_entropy_decomposition_determinant.lift_equiv O) (z v) - (∑ v ∈ N, (z v).step_mean -
      fin_sum_inclusion (step_function_structure_entropy_decomposition_determinant.lift_equiv O) (limit_of_frobenius_twists p N z s)) ≤ (2 * ∑ v ∈ N, p_adic_norm_formula (z v)) * p_adic_norm_formula (step_function_structure_entropy_decomposition_determinant.lift_equiv O) := by
    linarith [(le_abs_self _).trans (inner_le_norm_mul_norm_normed_cone_structure_3 (step_function_structure_entropy_decomposition_determinant.lift_equiv O) (limit_of_frobenius_twists p N z s)),
      mul_le_mul_of_nonneg_left (norm_sum_le_sum_norm_probabilistic_independence_bounds p N z s) (norm_nonneg_normed_cone_structure_3 (step_function_structure_entropy_decomposition_determinant.lift_equiv O))]
  have hO : p_adic_norm_formula (step_function_structure_entropy_decomposition_determinant.lift_equiv O) = √(finite_strict_complete_distance.theta_log_map O) := by
    rw [← Real.sqrt_sq (norm_nonneg_normed_cone_structure_3 (step_function_structure_entropy_decomposition_determinant.lift_equiv O)), step_function_structure_entropy_decomposition_determinant.step_second_moment_eq_val]; rfl
  rw [← hO]
  exact hd.trans ((mul_le_mul_of_nonneg_left hD
    (mul_nonneg zero_le_two (mul_nonneg (Nat.cast_nonneg _) hR))).trans_eq (by ring))

omit [Infinite K] in
theorem approximation_existence_step_refinement_convolution_3 {ε : ℝ} (hε : 0 < ε) : ∃ A : ℝ≥0, ∑ v ∈ N, dist (z v) ((z v).is_rat_trunc A) < ε := by
  obtain ⟨n, hn⟩ := ((tendsto_finsetSum N fun v _ => step_function_structure_entropy_decomposition_determinant.shift_approximates_x (z v)).eventually
    (gt_mem_nhds (by rwa [Finset.sum_const_zero]))).exists
  exact ⟨n, hn⟩

end entropy_decomposition_determinant.probabilistic_independence_bounds.integral_scaling_and_lax_approximation
