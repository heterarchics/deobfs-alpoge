module
public import Proofs.step_filter_decomp
public import Proofs.step_function_convolution_2
public import Proofs.step_function_lattice_metric

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space matroid_structure_entropy_decomposition_determinant_4 matroid_structure_entropy_decomposition_determinant_4.Sub
namespace matrix_step_filtration_foundations.shifted_submodule_hilbert_sieve
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (𝔟 : integral_element_structure M) (c : pair_with_step_bound M)

theorem holds_for_transformed_y (y : M.F) : valid_params_probabilistic_independence_bounds c.z c.z' (c.map_gen_x.to_module_map y) :=
  c.top_relation.witness_equivalence_under_condition.1 fun a => by rw [finite_strict_complete_distance.chain_transfer_class.step_eval_eq]; exact c.comap_unit_satisfies_pairing _

theorem shifted_point_in_target_set (y : M.F) : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate c.z c.z' (c.map_gen_x.to_module_map y ⊞₂ c.z') :=
  c.top_relation.between_add_closed (c.top_relation.witness_equivalence_under_condition.2 (holds_for_transformed_y c y)) c.top_relation.between_self

theorem shift_preserves_scale_bound {y : M.F} {S : ℕ} (hy : is_step_function_matrix_step_filtration_foundations y S) : is_step_function_matrix_step_filtration_foundations (c.map_gen_x.to_module_map y) S := by
  refine ⟨fun a => ?_, ?_, ?_⟩ <;> simp only [finite_strict_complete_distance.chain_transfer_class.step_eval_eq]
  · rw [← hy.1 a]
  · rw [hy.2.1]; exact c.map_gen_x.map_top_is_top Unit
  · rw [hy.2.2]; exact c.comap_bot_is_bot Unit

variable {n : ℕ} {N L : ℤ}

private theorem measure_bound_on_subunit {U : M.Sub Unit} (hU : step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level c.z c.z' U) :
    finite_strict_complete_distance.is_pow_of_succ (M := M) (lead_from_matrix 𝔟 g c ⊓ U) ≤ finite_strict_complete_distance.is_pow_of_succ (M := M) (𝔟.proj_map_x g c ⊓ U) := by
  rw [← (swap c).pair_filter_map_preserves_measure Unit, step_map_eq_swap_step]
  refine finite_strict_complete_distance.rank_monotone_in_naturals (le_inf ((swap c).cardinal_monotone Unit inf_le_left) ?_)
  exact ((swap c).cardinal_monotone Unit inf_le_right).trans ((swap c).comap_unit_eq_self (swap_invariant_pairing.2 hU)).le

omit hg in
private theorem count_comparison_under_scale_bounds {y y' : M.F} {S S' : ℕ} (hy : is_step_function_matrix_step_filtration_foundations y S) (hy' : is_step_function_matrix_step_filtration_foundations y' S')
    {N' : ℤ} (h : N' + S + S' ≤ N) : shift_join (step_at_integer y) n N ≤ shift_join (step_at_integer y') n N' :=
  shifted_submodule_monotone fun i => by
    rcases le_or_gt (N' - i) (-S') with h' | h'
    · rw [step_eq_top_below_range hy' h']; exact le_top
    · rw [step_eq_bot_above_range hy (by omega)]; exact bot_le

include hg

private theorem measure_step_difference_equals_unit (h₀ : (c.R : ℤ) ≤ N) (h₁ : N + c.R < n) :
    finite_strict_complete_distance.is_pow_of_succ (submodule_map_by_matrix 𝔟 (step_at_integer c.z) g n N) - finite_strict_complete_distance.is_pow_of_succ (submodule_map_by_matrix 𝔟 (step_at_integer c.z) g n (N + 1)) = 𝔟.rank_in_subset := by
  have e : submodule_map_by_matrix 𝔟 (step_at_integer c.z) g n N ⊓ shift_join (step_at_integer c.z) n (N + 1) = submodule_map_by_matrix 𝔟 (step_at_integer c.z) g n (N + 1) := by
    rw [submodule_map_by_matrix, submodule_map_by_matrix, inf_assoc, inf_eq_right.2 (shifted_submodule_antitone_decreasing (step_at_integer_antitone _) n N)]
  rw [← e, ← lead_measure_decomposition (hilbert_sieve_le_sieve 𝔟 _), lead_graded_equals_module 𝔟 hg h₀ h₁, graded_module_measure 𝔟 hg]

private theorem measure_D_step_difference (h₀ : (c.R : ℤ) ≤ N) (D : ℕ) (h₁ : N + D + c.R ≤ n) :
    finite_strict_complete_distance.is_pow_of_succ (submodule_map_by_matrix 𝔟 (step_at_integer c.z) g n N) - finite_strict_complete_distance.is_pow_of_succ (submodule_map_by_matrix 𝔟 (step_at_integer c.z) g n (N + D)) = D * 𝔟.rank_in_subset := by
  induction D with
  | zero => simp
  | succ D ih =>
    push_cast at h₁ ⊢
    rw [← add_assoc]
    linarith [measure_step_difference_equals_unit hg 𝔟 c (n := n) (N := N + D) (by omega) (by omega), ih (by omega)]

private theorem measure_intersection_step_bound (y : M.F) (h₀ : (c.R : ℤ) ≤ N) (h₁ : N + c.R < n) :
    finite_strict_complete_distance.is_pow_of_succ (M := M) (submodule_map_by_matrix 𝔟 (step_at_integer y) g n L ⊓ shift_join (step_at_integer c.z) n N) -
        finite_strict_complete_distance.is_pow_of_succ (M := M) (submodule_map_by_matrix 𝔟 (step_at_integer y) g n L ⊓ shift_join (step_at_integer c.z) n (N + 1)) ≤
      finite_strict_complete_distance.is_pow_of_succ (M := M) (𝔟.proj_map_x g c ⊓ step_at_integer (c.map_gen_x.to_module_map y ⊞₂ c.z') (L - N)) := by
  have hY : submodule_map_by_matrix 𝔟 (step_at_integer y) g n L ⊓ shift_join (step_at_integer c.z) n N ≤ shift_join (step_at_integer c.z) n N := inf_le_right
  rw [← inf_eq_right.2 (shifted_submodule_antitone_decreasing (step_at_integer_antitone _) n N), ← inf_assoc, ← lead_measure_decomposition hY]
  refine (finite_strict_complete_distance.rank_monotone_in_naturals (le_inf ?_ ?_)).trans (measure_bound_on_subunit 𝔟 c (shifted_point_in_target_set c y _))
  · rw [← lead_graded_equals_module 𝔟 hg h₀ h₁]
    exact lead_monotone_shifted_submodule_hilbert_sieve_3 (inf_le_inf_right _ inf_le_left)
  · refine matroid_structure_entropy_decomposition_determinant_4.Sub.injective_order fun v boolean_component_weight => ?_
    obtain ⟨x, hx, rfl⟩ := (lead_membership_iff hY).1 boolean_component_weight
    have hy := mem_geometric_grid.1 ((inf_le_left.trans (hilbert_sieve_le_sieve 𝔟 (step_at_integer y))) hx)
    have hz := mem_geometric_grid.1 (hY hx)
    refine Submodule.sum_mem _ fun i _ => ?_
    have h := step_function_structure_entropy_decomposition_determinant.step_inf_le_join_step (c.map_gen_x.to_module_map y) c.z' ((L - i : ℤ) : ℝ) ((-(N - i) : ℤ) : ℝ)
    rw [show ((L - i : ℤ) : ℝ) + ((-(N - i) : ℤ) : ℝ) = ((L - N : ℤ) : ℝ) by push_cast; ring] at h
    exact matroid_structure_entropy_decomposition_determinant_4.Sub.sub_le_implies_sub_le h ⟨coeff_maps_into (hy i) (hz i), projection_in_step_zprime c _ _⟩

theorem potential_difference_bound_shifted_submodule_hilbert_sieve {y : M.F} {S : ℕ} (hy : is_step_function_matrix_step_filtration_foundations y S) :
    𝔟.lipschitz_extension g y - 𝔟.lipschitz_extension g c.z ≤ inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule (𝔟.proj_map_x g c)) (c.map_gen_x.to_module_map y ⊞₂ c.z') := by
  set D := S + c.R + 1 with hD
  set T := D + c.R + 1 with hT
  set φ := 𝔟.proj_map_x g c
  set w := c.map_gen_x.to_module_map y ⊞₂ c.z'
  have hw : is_step_function_matrix_step_filtration_foundations w D := ((shift_preserves_scale_bound c hy).box c.pair_snd_has_int_bound).mono (by omega)
  have frame_value_subtraction : ∀ {x : M.F} {P : ℕ}, is_step_function_matrix_step_filtration_foundations x P → P ≤ T →
      𝔟.lipschitz_extension g x = finite_strict_complete_distance.is_pow_of_succ (submodule_map_by_matrix 𝔟 (step_at_integer x) g (2 * T) T) - T * 𝔟.rank_in_subset := fun hx hP => by
    rw [integral_element_structure.c_trunc_eq_c_finite hg 𝔟 (hx.mono hP), integral_element_structure.local_energy_density, eq_double]; rfl
  rw [frame_value_subtraction hy (by omega), frame_value_subtraction c.int (by omega)]
  set f : ℕ → ℝ := fun k =>
    finite_strict_complete_distance.is_pow_of_succ (M := M) (submodule_map_by_matrix 𝔟 (step_at_integer y) g (2 * T) T ⊓ shift_join (step_at_integer c.z) (2 * T) ((T : ℤ) - D + k))
  have pair_zero_eq_encode_decode_state : f 0 = finite_strict_complete_distance.is_pow_of_succ (submodule_map_by_matrix 𝔟 (step_at_integer y) g (2 * T) T) := by
    simp only [f, Nat.cast_zero, add_zero, inf_eq_left.2 ((hilbert_sieve_le_sieve 𝔟 (step_at_integer y)).trans
      (count_comparison_under_scale_bounds hy c.int (N := T) (N' := T - D) (by omega)))]
  have linear_combination_derivatives_root_height_bounds_3 : f (2 * D) = finite_strict_complete_distance.is_pow_of_succ (submodule_map_by_matrix 𝔟 (step_at_integer c.z) g (2 * T) (T + D)) := by
    simp only [f, submodule_map_by_matrix]
    rw [inf_assoc, show (T : ℤ) - D + ((2 * D : ℕ) : ℤ) = T + D by push_cast; ring,
      inf_eq_right.2 (count_comparison_under_scale_bounds c.int hy (by omega))]
  have min_remainder : ∀ k ∈ Finset.range (2 * D),
      f k - f (k + 1) ≤ finite_strict_complete_distance.is_pow_of_succ (M := M) (φ ⊓ w.step ((D : ℝ) - k)) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have h := measure_intersection_step_bound hg 𝔟 c (n := 2 * T) (N := (T : ℤ) - D + k) (L := T) y (by omega)
      (by push_cast; omega)
    simp only [f, Nat.cast_add, Nat.cast_one, ← add_assoc]
    rwa [step_at_integer, show (((T : ℤ) - (T - D + k) : ℤ) : ℝ) = (D : ℝ) - k by push_cast; ring] at h
  have sum := Finset.sum_le_sum min_remainder
  have h_ideal_membership_3 := hw.meet_val_sum_identity φ
  rw [Finset.sum_range_sub', pair_zero_eq_encode_decode_state, linear_combination_derivatives_root_height_bounds_3] at sum
  rw [swap_image_rank_one hg] at h_ideal_membership_3
  linarith [measure_D_step_difference hg 𝔟 c (n := 2 * T) (N := T) (by omega) D (by push_cast; omega)]

open MeasureTheory Filter Topology

private theorem potential_lipschitz_bound (y y' : M.F) : 𝔟.lipschitz_extension g y - 𝔟.lipschitz_extension g y' ≤ √𝔟.rank_in_subset * dist y y' := by
  refine le_of_tendsto ((integral_element_structure.evaluation_tendsto hg 𝔟 y).sub (integral_element_structure.evaluation_tendsto hg 𝔟 y')) ?_
  filter_upwards [eventually_gt_atTop 0] with q hq
  have hq' : (0 : ℝ) < q := Nat.cast_pos.2 hq
  have ha : norm_from_origin (step_function_structure_entropy_decomposition_determinant.of_submodule (𝔟.truncation_submodule g q)) = √(q * 𝔟.rank_in_subset) := by
    rw [← Real.sqrt_sq (norm_nonneg_normed_cone_structure_3 _), step_function_structure_entropy_decomposition_determinant.step_second_moment_eq_val, finite_strict_complete_distance.val_unfold, integral_element_structure.degree_of_group_action 𝔟 hg]
  have hb : dist (truncate_sequence_matrix_step_filtration_foundations y q) (truncate_sequence_matrix_step_filtration_foundations y' q) = √q * dist y y' := by
    rw [← Real.sqrt_sq dist_nonneg, trunc_distance_scaling, Real.sqrt_mul hq'.le, Real.sqrt_sq dist_nonneg]
  have h := inner_lipschitz_in_second_arg (step_function_structure_entropy_decomposition_determinant.of_submodule (𝔟.truncation_submodule g q)) (truncate_sequence_matrix_step_filtration_foundations y q) (truncate_sequence_matrix_step_filtration_foundations y' q)
  rw [ha, hb, Real.sqrt_mul hq'.le, inner_symm_normed_cone_structure, inner_symm_normed_cone_structure (step_function_structure_entropy_decomposition_determinant.of_submodule _) (truncate_sequence_matrix_step_filtration_foundations y' q), mul_mul_mul_comm,
    Real.mul_self_sqrt hq'.le] at h
  rw [div_sub_div_same, sub_sub_sub_cancel_right, div_le_iff₀ hq']
  linarith

private theorem potential_monotone_in_theta (x : M.F) :
    Monotone fun θ : ℝ => 𝔟.lipschitz_extension g ((x.translate_step θ).quantize_step 1 0 one_pos) :=
  fun θ θ' h => integral_element_structure.beta_monotone_in_step hg 𝔟 fun a => by
    simp only [step_function_structure_entropy_decomposition_determinant.ceil_shift_step_eq, step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate]
    exact x.anti (by linarith)

omit hg in
private theorem shift_commutes_with_theta_construction (x : M.F) (θ : ℝ) :
    c.map_gen_x.to_module_map ((x.translate_step θ).quantize_step 1 0 one_pos) =
      ((c.map_gen_x.to_module_map x).translate_step θ).quantize_step 1 0 one_pos := by
  ext a
  simp only [finite_strict_complete_distance.chain_transfer_class.step_eval_eq, step_function_structure_entropy_decomposition_determinant.ceil_shift_step_eq, step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate]

omit hg in
private theorem theta_construction_preserves_scale_bound (y : M.F) (A : ℕ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    is_step_function_matrix_step_filtration_foundations (((y.is_rat_trunc A).translate_step θ).quantize_step 1 0 one_pos) (A + 1) := by
  have hA := step_function_structure_entropy_decomposition_determinant.shift_preserves_orthogonal_pair_lattice_steps y A
  refine ⟨fun a => ?_, hA.low _ ?_, hA.high _ ?_⟩ <;> simp [step_function_structure_entropy_decomposition_determinant.ceil_shift_step_eq, step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate]
  · linarith [hθ.1, Int.ceil_lt_add_one (-1 + -(A : ℝ))]
  · linarith [hθ.2, Int.le_ceil ((A : ℝ) + 1 + 1)]

private theorem decomposition_shifted_submodule_hilbert_sieve (y : M.F) : inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule (𝔟.proj_map_x g c)) (c.map_gen_x.to_module_map y ⊞₂ c.z') =
    (integral_element_structure.const (𝔟.proj_map_x g c)).lipschitz_extension g (c.map_gen_x.to_module_map y) + inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule (𝔟.proj_map_x g c)) c.z' := by
  rw [integral_element_structure.beta_const_eq_eval hg]
  exact valid_params_probabilistic_independence_bounds.additive_pairing c.top_relation.symm (holds_for_transformed_y c y).symm (proj_map_integrality 𝔟 g c).symm

private theorem potential_bound_for_approximation (y : M.F) (A : ℕ) :
    𝔟.lipschitz_extension g (y.is_rat_trunc A) - 𝔟.lipschitz_extension g c.z ≤
      inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule (𝔟.proj_map_x g c)) (c.map_gen_x.to_module_map (y.is_rat_trunc A) ⊞₂ c.z') := by
  have i₁ := (potential_monotone_in_theta hg 𝔟 (y.is_rat_trunc A)).intervalIntegrable (μ := volume) (a := 0) (b := 1)
  have i₂ := (potential_monotone_in_theta hg (integral_element_structure.const (𝔟.proj_map_x g c)) (c.map_gen_x.to_module_map (y.is_rat_trunc A)))
    |>.intervalIntegrable (μ := volume) (a := 0) (b := 1)
  have h := intervalIntegral.integral_mono_on zero_le_one (i₁.sub intervalIntegrable_const)
    (i₂.add (intervalIntegrable_const (c := inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule (𝔟.proj_map_x g c)) c.z'))) fun θ hθ => by
      rw [← shift_commutes_with_theta_construction, ← decomposition_shifted_submodule_hilbert_sieve hg 𝔟 c]
      exact potential_difference_bound_shifted_submodule_hilbert_sieve hg 𝔟 c (theta_construction_preserves_scale_bound y A hθ)
  rw [intervalIntegral.integral_sub i₁ intervalIntegrable_const,
    intervalIntegral.integral_add i₂ intervalIntegrable_const, ← integral_element_structure.ergodic_avg_integral_rep hg,
    ← integral_element_structure.ergodic_avg_integral_rep hg] at h
  rw [decomposition_shifted_submodule_hilbert_sieve hg 𝔟 c]
  simpa using h

theorem main_potential_bound (y : M.F) :
    𝔟.lipschitz_extension g y - 𝔟.lipschitz_extension g c.z ≤ inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule (𝔟.proj_map_x g c)) (c.map_gen_x.to_module_map y ⊞₂ c.z') := by
  set φ := 𝔟.proj_map_x g c
  set k := √𝔟.rank_in_subset + norm_from_origin (step_function_structure_entropy_decomposition_determinant.of_submodule φ)
  have bound : ∀ A : ℕ, 𝔟.lipschitz_extension g y - 𝔟.lipschitz_extension g c.z - inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule φ) (c.map_gen_x.to_module_map y ⊞₂ c.z') ≤
      k * dist y (y.is_rat_trunc A) := fun A => by
    have h₁ := potential_lipschitz_bound hg 𝔟 y (y.is_rat_trunc A)
    have h₂ := potential_bound_for_approximation hg 𝔟 c y A
    rw [decomposition_shifted_submodule_hilbert_sieve hg 𝔟 c, integral_element_structure.beta_const_eq_eval hg] at h₂ ⊢
    have h₃ := inner_lipschitz_in_second_arg (step_function_structure_entropy_decomposition_determinant.of_submodule φ) (c.map_gen_x.to_module_map (y.is_rat_trunc A)) (c.map_gen_x.to_module_map y)
    have h₄ := c.map_gen_x.determinant_lipschitz_one.dist_le_mul (y.is_rat_trunc A) y
    rw [NNReal.coe_one, one_mul, dist_comm (y.is_rat_trunc A)] at h₄
    nlinarith [norm_nonneg_normed_cone_structure_3 (step_function_structure_entropy_decomposition_determinant.of_submodule φ)]
  have lim := (step_function_structure_entropy_decomposition_determinant.shift_approximates_x y).const_mul k
  rw [mul_zero] at lim
  exact sub_nonpos.1 (ge_of_tendsto' lim bound)

end matrix_step_filtration_foundations.shifted_submodule_hilbert_sieve
end entropy_decomposition_determinant
