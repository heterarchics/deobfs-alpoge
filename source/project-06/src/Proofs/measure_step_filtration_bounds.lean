module

public import Proofs.filtration_swap_basis
public import Proofs.step_function_infimum
public import Proofs.modular_lattice_step_metric

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space matroid_structure_entropy_decomposition_determinant_2 matroid_structure_entropy_decomposition_determinant_2.Sub
namespace matrix_step_filtration_foundations.shifted_submodule_hilbert_sieve
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (𝔟 : integral_element_structure M) (c : pair_with_step_bound M)

theorem map_preserves_opaque_predicate_shifted_submodule_hilbert_sieve (y : M.F) : sieve_parameter_conditions c.z c.z' (c.map_gen_x.to_module_map y) := (c.H_dominates_image.step_decomposition_iff _).1 fun _ => c.comap_unit_satisfies_pairing _

theorem map_preserves_binary_operation_on_images (y : M.F) : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate c.z c.z' (c.map_gen_x.to_module_map y ⊞₂ c.z') :=
  (c.H_dominates_image.step_decomposition_iff _).2 (sieve_parameter_conditions.box c.H_dominates_image (map_preserves_opaque_predicate_shifted_submodule_hilbert_sieve c y) (zero_mem_congruence_set (swap c).H_dominates_image).symm)

theorem divisibility_preserved_under_map {y : M.F} {S : ℕ} (hy : is_step_function_matrix_step_filtration_foundations y S) : is_step_function_matrix_step_filtration_foundations (c.map_gen_x.to_module_map y) S :=
  ⟨fun a => congrArg (c.pair_filter_map Unit) (hy.1 a), (congrArg (c.pair_filter_map Unit) hy.2.1).trans (c.pair_filter_map_top_is_top _),
    (congrArg (c.pair_filter_map Unit) hy.2.2).trans (c.comap_bot_is_bot _)⟩

private theorem measure_monotone_under_sub {U : M.Sub Unit} (hU : step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level c.z c.z' U) :
    finite_strict_complete_distance.log_cubed_bound (M := M) (lead_from_matrix 𝔟 g c ⊓ U) ≤ finite_strict_complete_distance.log_cubed_bound (M := M) (𝔟.proj_map_x g c ⊓ U) := by
  rw [← (swap c).pair_filter_map_preserves_measure, basis_eq_swap_image]
  refine finite_strict_complete_distance.rank_mono_x (le_inf ((swap c).pair_filter_map_monotone _ inf_le_left) ?_)
  exact ((swap c).pair_filter_map_monotone _ inf_le_right).trans ((swap c).comap_unit_eq_self (swap_preserves_relation_shifted_submodule_hilbert_sieve.2 hU)).le

variable {n : ℕ} {N L : ℤ}
include hg

private theorem measure_step_difference_one (h₀ : (c.R : ℤ) ≤ N) (h₁ : N + c.R < n) :
    finite_strict_complete_distance.log_cubed_bound (submodule_map_by_matrix 𝔟 (step_at_integer c.z) g n N) - finite_strict_complete_distance.log_cubed_bound (submodule_map_by_matrix 𝔟 (step_at_integer c.z) g n (N + 1)) = 𝔟.rank_in_subset := by
  rw [← lead_from_matrix_dim 𝔟 hg c, ← lead_stabilizes 𝔟 hg h₀ h₁, lead_dim_formula (hilbert_sieve_le_sieve _ _), submodule_map_by_matrix, inf_assoc,
    inf_eq_right.2 (shifted_submodule_antitone_decreasing (step_at_integer_antitone _) _ _), submodule_map_by_matrix]

private theorem measure_difference_linear_in_D (h₀ : (c.R : ℤ) ≤ N) (D : ℕ) (h₁ : N + D + c.R ≤ n) :
    finite_strict_complete_distance.log_cubed_bound (submodule_map_by_matrix 𝔟 (step_at_integer c.z) g n N) - finite_strict_complete_distance.log_cubed_bound (submodule_map_by_matrix 𝔟 (step_at_integer c.z) g n (N + D)) = D * 𝔟.rank_in_subset := by
  induction D with
  | zero => simp
  | succ D ih =>
    have := measure_step_difference_one hg 𝔟 c (n := n) (N := N + D) (by omega) (by omega)
    rw [Nat.cast_succ, Nat.cast_succ, ← add_assoc]
    linarith [ih (by omega)]

private theorem measure_step_bound_with_meet (y : M.F) (h₀ : (c.R : ℤ) ≤ N) (h₁ : N + c.R < n) :
    finite_strict_complete_distance.log_cubed_bound (M := M) (submodule_map_by_matrix 𝔟 (step_at_integer y) g n L ⊓ shift_join (step_at_integer c.z) n N) -
        finite_strict_complete_distance.log_cubed_bound (M := M) (submodule_map_by_matrix 𝔟 (step_at_integer y) g n L ⊓ shift_join (step_at_integer c.z) n (N + 1)) ≤
      finite_strict_complete_distance.log_cubed_bound (M := M) (𝔟.proj_map_x g c ⊓ step_at_integer (c.map_gen_x.to_module_map y ⊞₂ c.z') (L - N)) := by
  have meet_step_sub := lead_dim_formula (S := submodule_map_by_matrix 𝔟 (step_at_integer y) g n L ⊓ shift_join (step_at_integer c.z) n N) inf_le_right
  rw [inf_assoc, inf_eq_right.2 (shifted_submodule_antitone_decreasing (step_at_integer_antitone _) _ _)] at meet_step_sub
  rw [← meet_step_sub]
  refine (finite_strict_complete_distance.rank_mono_x (le_inf ?_ ?_)).trans (measure_monotone_under_sub 𝔟 c (map_preserves_binary_operation_on_images c y _))
  · exact (lead_monotone_shifted_submodule_hilbert_sieve_2 (inf_le_inf_right _ inf_le_left)).trans (lead_stabilizes 𝔟 hg h₀ h₁).le
  · refine submodule_le_imp_sub_le fun w hw => ?_
    obtain ⟨x, hx, rfl⟩ := (lead_membership_char inf_le_right).1 hw
    refine Submodule.sum_mem _ fun i _ => ?_
    have box := step_function_structure_entropy_decomposition_determinant.step_infimum_bounded_by_sum_step (c.map_gen_x.to_module_map y) c.z' ((L - i : ℤ) : ℝ) ((-(N - i) : ℤ) : ℝ)
    rw [show ((L - i : ℤ) : ℝ) + ((-(N - i) : ℤ) : ℝ) = (L - N : ℤ) by push_cast; ring] at box
    exact sub_unit_le_implies_mem box (mem_inf_iff_mem_both.2 ⟨involution_maps_into_operator_image (shifted_submodule_membership.1 hx.1.2 i) (shifted_submodule_membership.1 hx.2 i), component_in_zprime_filter c _ _⟩)

omit hg in
private theorem support_measure_monotone_in_N {y y' : M.F} {S S' : ℕ} (hy : is_step_function_matrix_step_filtration_foundations y S) (hy' : is_step_function_matrix_step_filtration_foundations y' S') {N' : ℤ}
    (h : N' + S + S' ≤ N) : shift_join (step_at_integer y) n N ≤ shift_join (step_at_integer y') n N' := shifted_submodule_monotone fun i => by
  rcases lt_or_ge (S : ℤ) (N - i) with hi | hi
  · rw [step_at_integer_eq_bot_for_large_m hy hi]; exact bot_le
  · rw [step_at_integer_eq_top_for_small_m hy' (by omega)]; exact le_top

theorem support_measure_bound {y : M.F} {S : ℕ} (hy : is_step_function_matrix_step_filtration_foundations y S) :
    𝔟.congruence_bound g y - 𝔟.congruence_bound g c.z ≤ inner_product_form (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (𝔟.proj_map_x g c)) (c.map_gen_x.to_module_map y ⊞₂ c.z') := by
  obtain ⟨D, hD⟩ : ∃ D, D = S + c.R := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = D + c.R + 1 := ⟨_, rfl⟩
  let F : ℕ → ℝ := fun i => finite_strict_complete_distance.log_cubed_bound (M := M) (submodule_map_by_matrix 𝔟 (step_at_integer y) g (2 * L) L ⊓ shift_join (step_at_integer c.z) (2 * L) (L - D + i))
  have first : F 0 = finite_strict_complete_distance.log_cubed_bound (submodule_map_by_matrix 𝔟 (step_at_integer y) g (2 * L) L) :=
    congrArg finite_strict_complete_distance.log_cubed_bound (inf_eq_left.2 ((hilbert_sieve_le_sieve _ _).trans (support_measure_monotone_in_N hy c.int (by omega))))
  have last : F (2 * D) = finite_strict_complete_distance.log_cubed_bound (submodule_map_by_matrix 𝔟 (step_at_integer c.z) g (2 * L) (L + D)) := by
    simp only [F, show (L : ℤ) - D + (2 * D : ℕ) = L + D by omega, submodule_map_by_matrix]
    rw [inf_assoc, inf_eq_right.2 (support_measure_monotone_in_N c.int hy (by omega))]
  have interleave_map : F 0 - F (2 * D) ≤ ∑ i ∈ Finset.range (2 * D),
      finite_strict_complete_distance.log_cubed_bound (M := M) (𝔟.proj_map_x g c ⊓ (c.map_gen_x.to_module_map y ⊞₂ c.z').step (D - i)) := by
    rw [← Finset.sum_range_sub']
    refine Finset.sum_le_sum fun i hi => ?_
    have := Finset.mem_range.1 hi
    rw [step_real_eq_step_integer _ (m := L - (L - D + i)) (by push_cast; ring)]
    simp only [F, Nat.cast_succ, ← add_assoc]
    exact measure_step_bound_with_meet hg 𝔟 c y (by omega) (by omega)
  have steps := measure_difference_linear_in_D hg 𝔟 c (n := 2 * L) (N := L) (by omega) D (by omega)
  have total := is_step_function_matrix_step_filtration_foundations.meet_sum_expansion (hD ▸ (divisibility_preserved_under_map c hy).box c.pair_snd_has_int_bound) (𝔟.proj_map_x g c)
  rw [swap_image_rank_one hg] at total
  rw [𝔟.ergodic_avg_eq_finite_c hg (hy.mono (R' := L) (by omega)), 𝔟.ergodic_avg_eq_finite_c hg (c.int.mono (R' := L) (by omega)),
    integral_element_structure.local_energy_density, integral_element_structure.local_energy_density, ball_as_shifted_submodule, ball_as_shifted_submodule]
  simp only [submodule_map_by_matrix] at first last steps
  linarith

open MeasureTheory Filter Topology

private theorem lipschitz_bound_functional (y y' : M.F) : 𝔟.congruence_bound g y - 𝔟.congruence_bound g y' ≤ √𝔟.rank_in_subset * dist y y' := by
  have hr : 0 ≤ 𝔟.rank_in_subset := lead_from_matrix_dim 𝔟 hg ⟨0, 0, 0, infop_zero_right 0, is_step_function_matrix_step_filtration_foundations.zero_2⟩ ▸ finite_strict_complete_distance.rank_nonneg_matrix_rank_submodule _
  refine le_of_tendsto ((𝔟.ergodic_avg_limit_c hg y).sub (𝔟.ergodic_avg_limit_c hg y')) ?_
  filter_upwards [eventually_gt_atTop 0] with q hq
  have e : poly_resultant (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (𝔟.truncation_submodule g q)) * dist (truncate_sequence_matrix_step_filtration_foundations y q) (truncate_sequence_matrix_step_filtration_foundations y' q) = √𝔟.rank_in_subset * dist y y' * q := by
    refine (sq_eq_sq₀ (mul_nonneg (norm_nonneg_normed_cone_structure_2 _) dist_nonneg) (by positivity)).1 ?_
    rw [mul_pow, mul_pow, mul_pow, step_function_structure_entropy_decomposition_determinant.norm_sq_of_L_eq_val, finite_strict_complete_distance.val_unfold, 𝔟.basis_map_formula hg, iterate_dist_sq_scaling, Real.sq_sqrt hr]
    ring
  rw [← sub_div, sub_sub_sub_cancel_right, div_le_iff₀ (Nat.cast_pos.2 hq), ← e, dist_symm_normed_cone_structure, dist_symm_normed_cone_structure (truncate_sequence_matrix_step_filtration_foundations y' q)]
  exact bregman_one_sided_lipschitz _ _ _

private theorem continuous_in_y : Continuous (𝔟.congruence_bound g) :=
  (LipschitzWith.of_le_add_mul' √𝔟.rank_in_subset fun y y' => sub_le_iff_le_add'.1 (lipschitz_bound_functional hg 𝔟 y y')).continuous

private theorem functional_interval_integrable (x : M.F) :
    IntervalIntegrable (fun θ : ℝ => 𝔟.congruence_bound g ((x.is_unit_translation θ).is_unit_modulation 1 0 one_pos)) volume 0 1 :=
  Monotone.intervalIntegrable fun _ _ h => 𝔟.ergodic_avg_monotone hg fun _ => x.anti (sub_le_sub_left h _)

omit hg in
private theorem path_support_increment (y : M.F) (A : ℕ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    is_step_function_matrix_step_filtration_foundations (((y.is_unit_dilation A).is_unit_translation θ).is_unit_modulation 1 0 one_pos) (A + 1) := by
  have step : ∀ m : ℤ, (((y.is_unit_dilation A).is_unit_translation θ).is_unit_modulation 1 0 one_pos).step m = (y.is_unit_dilation A).step (m - θ) := by simp
  refine ⟨fun a => by simp, ?_, ?_⟩
  · rw [show -((A + 1 : ℕ) : ℝ) = (-(A + 1) : ℤ) by simp, step, step_function_structure_entropy_decomposition_determinant.restrict_step_eq_ite, ite_eq_left]
    push_cast
    linarith [hθ.1]
  · rw [show ((A + 1 : ℕ) : ℝ) + 1 = (A + 2 : ℤ) by push_cast; ring, step, step_function_structure_entropy_decomposition_determinant.restrict_step_eq_ite, ite_eq_right,
      ite_eq_right] <;> push_cast <;> linarith [hθ.2, (Nat.cast_nonneg A : (0 : ℝ) ≤ A)]

private theorem functional_decomposition (y : M.F) : inner_product_form (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (𝔟.proj_map_x g c)) (c.map_gen_x.to_module_map y ⊞₂ c.z') =
    (integral_element_structure.const (𝔟.proj_map_x g c)).congruence_bound g (c.map_gen_x.to_module_map y) + inner_product_form (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (𝔟.proj_map_x g c)) c.z' := by
  rw [integral_element_structure.const_ergodic_avg_eval hg]
  exact sieve_parameter_conditions.inner_add_le_right (swap c).H_dominates_image (map_preserves_opaque_predicate_shifted_submodule_hilbert_sieve c y).symm (sieve_parameter_conditions.symm (proj_map_integrality 𝔟 g c))

private theorem functional_bound_approximation (y : M.F) (A : ℕ) :
    𝔟.congruence_bound g (y.is_unit_dilation A) - 𝔟.congruence_bound g c.z ≤ inner_product_form (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (𝔟.proj_map_x g c)) (c.map_gen_x.to_module_map (y.is_unit_dilation A) ⊞₂ c.z') := by
  have int := functional_interval_integrable hg (integral_element_structure.const (𝔟.proj_map_x g c)) (c.map_gen_x.to_module_map (y.is_unit_dilation A))
  have mean := intervalIntegral.integral_mono_on zero_le_one (functional_interval_integrable hg 𝔟 (y.is_unit_dilation A))
    (int.add (intervalIntegrable_const (c := inner_product_form (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (𝔟.proj_map_x g c)) c.z' + 𝔟.congruence_bound g c.z))) fun θ hθ => by
      have := support_measure_bound hg 𝔟 c (path_support_increment y A hθ)
      rw [functional_decomposition hg, sub_le_iff_le_add, add_assoc] at this
      exact this
  rw [intervalIntegral.integral_add int intervalIntegrable_const, ← integral_element_structure.ergodic_avg_integral_rep hg,
    ← integral_element_structure.ergodic_avg_integral_rep hg, intervalIntegral.integral_const, sub_zero, one_smul] at mean
  rw [functional_decomposition hg]
  linarith

theorem functional_bound_main (y : M.F) :
    𝔟.congruence_bound g y - 𝔟.congruence_bound g c.z ≤ inner_product_form (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (𝔟.proj_map_x g c)) (c.map_gen_x.to_module_map y ⊞₂ c.z') := by
  have lim : Tendsto (fun A : ℕ => y.is_unit_dilation A) atTop (𝓝 y) :=
    tendsto_iff_dist_tendsto_zero.2 (by simpa only [dist_comm y] using step_function_structure_entropy_decomposition_determinant.truncation_converges_orthogonal_pair_lattice_steps y)
  have full_step_window_sub : Continuous c.map_gen_x.to_module_map :=
    (step_function_structure_entropy_decomposition_determinant.projection_lipschitz_one _ (c.map_gen_x.length_preserved_by_graded Unit) (c.map_gen_x.map_top_is_top Unit)).continuous
  have right : Continuous fun y => inner_product_form (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (𝔟.proj_map_x g c)) (c.map_gen_x.to_module_map y ⊞₂ c.z') :=
    inner_continuous_normed_cone_structure_2.comp (continuous_const.prodMk (infop_continuous.comp (full_step_window_sub.prodMk continuous_const)))
  exact le_of_tendsto_of_tendsto' ((((continuous_in_y hg 𝔟).tendsto y).comp lim).sub_const _)
    ((right.tendsto y).comp lim) (functional_bound_approximation hg 𝔟 c y)

end matrix_step_filtration_foundations.shifted_submodule_hilbert_sieve
end entropy_decomposition_determinant
