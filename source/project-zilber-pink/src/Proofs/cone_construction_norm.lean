module

public import Proofs.shear_frame_submodule
public import Proofs.step_function_norm_bounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.lattice_element_bounds_and_evaluations
open normed_smul_metric_space

variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

theorem one_point_coord_nonzero (s : K) : ((s, 1) : K × K) ≠ 0 := fun h => one_ne_zero (congrArg Prod.snd h)

theorem basis_element_nonneg_lattice_element_bounds_and_evaluations (𝔟 : matrix_step_filtration_foundations.integral_element_structure M) (h : 𝔟.bdd_above_condition) : 0 ≤ 𝔟.digit_weighted_with_piecewise_gamma := 𝔟.digit_extraction_is_nonnegative

theorem chain_element_nonneg (c : matrix_step_filtration_foundations.step_function_structure_matrix_step_filtration_foundations M) : 0 ≤ c.digit_weighted_with_piecewise_gamma := c.digit_extraction_is_nonnegative

theorem zero_element_property : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (0 : M.F) 0 := matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations.integrable_zero_2

variable [Infinite K] (hM : M.lift_sum_formula = 1) {k : ℕ} {c : Fin k → K} (hc : Function.Injective c)
  (U : Fin k → M.Sub Unit)

theorem decomposition_properties (D : matrix_step_filtration_foundations.matrix_step_function_data_structure M k) : D.filtered_ring_structure_witt_verschiebung_filtration (D.h hM) = (D.h hM).cofinite_limit_distance (D.h hM) ∧ ∀ p ≠ 0,
    matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations ((D.h hM).box_sum_over_finite_set p) D.is_real_vector ∧ ((D.h hM).box_sum_over_finite_set p).step_mean = ∑ v, (D.z v).step_mean ∧
      p_adic_norm_formula ((D.h hM).box_sum_over_finite_set p) ^ 2 = (D.h hM).cofinite_limit_distance (D.h hM) :=
  ⟨D.norm_of_d_eq_total_norm, fun _ hp => ⟨D.bound_at_infinity hp, D.equals_sum hp, (D.prime_power_vanishing.self_discriminant_is_square hp).symm⟩⟩

abbrev canonical_cone_element : matrix_step_filtration_foundations.step_function_structure_matrix_step_filtration_foundations M := (build_frame_data_probabilistic_independence_bounds_3 c hc U).h hM

theorem construction_value_is_sum (s : K) : ((canonical_cone_element hM hc U).box_sum_over_finite_set (s, 1)).step_mean = ∑ v, val (U v) := by
  exact ((decomposition_properties hM (build_frame_data_probabilistic_independence_bounds_3 c hc U)).2 _ (one_point_coord_nonzero s)).2.1.trans
    (by simp [build_frame_data_probabilistic_independence_bounds_3, step_function_structure_entropy_decomposition_determinant.step_mean_eq_val])

theorem construction_squared_norm_identity (s : K) :
    p_adic_norm_formula ((canonical_cone_element hM hc U).box_sum_over_finite_set (s, 1)) ^ 2 = (canonical_cone_element hM hc U).cofinite_limit_distance (canonical_cone_element hM hc U) :=
  ((decomposition_properties hM _).2 _ (one_point_coord_nonzero s)).2.2

theorem construction_step_zero_is_top (s : K) : ((canonical_cone_element hM hc U).box_sum_over_finite_set (s, 1)).step 0 = ⊤ := by
  let E := build_frame_data_probabilistic_independence_bounds_3 c hc fun _ => (⊥ : M.Sub Unit)
  let E₀ := build_frame_data_probabilistic_independence_bounds_3 (c ∘ Fin.castLE k.zero_le) (hc.comp (Fin.castLE_injective _))
    fun _ => (⊥ : M.Sub Unit)
  have zero : E.prime_power_vanishing.box_sum_over_finite_set (s, 1) = 0 := by
    have := matrix_step_filtration_foundations.shift_under_embedding E₀ E (Fin.castLEEmb k.zero_le) 0 (fun v => v.elim0) (fun v => v.elim0)
      (fun _ _ => step_function_structure_entropy_decomposition_determinant.step_bot_eq_zero) (s, 1) 1 one_ne_zero
    simpa [matrix_step_filtration_foundations.eval_at_pair_k0 E₀ _ (one_point_coord_nonzero s)] using this
  have le : (E.prime_power_vanishing.box_sum_over_finite_set (s, 1)).step 0 ≤ ((canonical_cone_element hM hc U).box_sum_over_finite_set (s, 1)).step 0 :=
    matrix_step_filtration_foundations.integral_element_structure.monotone_in_height_filtration_winding_number_lattice (matrix_step_filtration_foundations.step_monotone_in_z E (build_frame_data_probabilistic_independence_bounds_3 c hc U) rfl (fun v a => by
      simp only [E, build_frame_data_probabilistic_independence_bounds_3, step_function_structure_entropy_decomposition_determinant.indicator_step_value]; split_ifs <;> simp) 0) (s, 1)
  rw [zero, step_function_structure_entropy_decomposition_determinant.zero_step_in_distinguished_subset] at le
  exact top_le_iff.1 (by simpa using le)

theorem construction_step_above_k_is_bot (s : K) {a : ℝ} (ha : (k : ℝ) < a) :
    ((canonical_cone_element hM hc U).box_sum_over_finite_set (s, 1)).step a = ⊥ := by
  have hI := (build_frame_data_probabilistic_independence_bounds_3 c hc U).bound_at_infinity (one_point_coord_nonzero s)
  have hR : (build_frame_data_probabilistic_independence_bounds_3 c hc U).is_real_vector = k := by simp [matrix_step_filtration_foundations.matrix_step_function_data_structure.is_real_vector, build_frame_data_probabilistic_independence_bounds_3]
  rw [hR] at hI
  have hk : (k : ℤ) + 1 ≤ ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast ha)
  rw [hI.1 a]
  exact eq_bot_iff.2 ((step_function_structure_entropy_decomposition_determinant.anti _ (by exact_mod_cast hk)).trans hI.2.2.le)

theorem norm_plus_value_bound (s : K) : p_adic_norm_formula ((canonical_cone_element hM hc U).box_sum_over_finite_set (s, 1)) ^ 2 + (canonical_cone_element hM hc U).digit_weighted_with_piecewise_gamma ≤
    ∑ v, fin_sum_inclusion (step_function_structure_entropy_decomposition_determinant.lift_equiv (U v)) ((canonical_cone_element hM hc U).box_sum_over_finite_set (c v, 1)) := by
  have total_coeff_degree : (canonical_cone_element hM hc U).cofinite_limit_distance (canonical_cone_element hM hc U) = ∑ v, (canonical_cone_element hM hc U).local_energy_density
      (matrix_step_filtration_foundations.one_point_matrix_matrix_step_filtration_foundations (c v : OnePoint K)) (step_function_structure_entropy_decomposition_determinant.lift_equiv (U v)) 1 - (canonical_cone_element hM hc U).digit_weighted_with_piecewise_gamma :=
    (build_frame_data_probabilistic_independence_bounds_3 c hc U).norm_of_d_eq_total_norm.symm
  have node : ∀ v, (canonical_cone_element hM hc U).local_energy_density (matrix_step_filtration_foundations.one_point_matrix_matrix_step_filtration_foundations (c v : OnePoint K)) (step_function_structure_entropy_decomposition_determinant.lift_equiv (U v)) 1 ≤
      fin_sum_inclusion (step_function_structure_entropy_decomposition_determinant.lift_equiv (U v)) ((canonical_cone_element hM hc U).box_sum_over_finite_set (c v, 1)) := fun v => by
    simpa [shear_matrix_eq] using
      (matrix_step_filtration_foundations.height_limit_upper_lower_bounds (one_point_det_nonzero_probabilistic_independence_bounds (c v)) (canonical_cone_element hM hc U) _ 1 (sub_unit_property (U v))).2
  linarith [construction_squared_norm_identity hM hc U s,
    Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => node v]

theorem update_construction_distance_bound (v : Fin k) (s : K) :
    dist ((canonical_cone_element hM hc U).box_sum_over_finite_set (s, 1)) ((canonical_cone_element hM hc (Function.update U v ⊥)).box_sum_over_finite_set (s, 1)) ≤ 1 := by
  refine (matrix_step_filtration_foundations.eval_pairing_le_sum_of_distances (build_frame_data_probabilistic_independence_bounds_3 c hc U) (build_frame_data_probabilistic_independence_bounds_3 c hc (Function.update U v ⊥)) rfl _
    (one_point_coord_nonzero s)).trans ?_
  rw [Finset.sum_eq_single v (fun w _ hw => by simp [build_frame_data_probabilistic_independence_bounds_3, Function.update_of_ne hw])
    (by simp)]
  simp only [build_frame_data_probabilistic_independence_bounds_3, Function.update_self]
  have sq : dist (step_function_structure_entropy_decomposition_determinant.lift_equiv (U v)) (step_function_structure_entropy_decomposition_determinant.lift_equiv ⊥) ^ 2 ≤ 1 := by
    rw [dist_sq_expansion_normed_cone_structure, step_function_structure_entropy_decomposition_determinant.step_second_moment_eq_val, step_function_structure_entropy_decomposition_determinant.step_second_moment_eq_val, step_function_structure_entropy_decomposition_determinant.pairing_of_L_eq_inf_val, inf_bot_eq, valued_complete_lattice.val_bot, ← hM]
    have boolean_component_weight : val (U v) ≤ M.lift_sum_formula := step_function_structure_entropy_decomposition_determinant.val_le_diameter (U v)
    linarith
  nlinarith [dist_nonneg (x := step_function_structure_entropy_decomposition_determinant.lift_equiv (U v)) (y := step_function_structure_entropy_decomposition_determinant.lift_equiv ⊥)]

theorem update_submodule_eval_eq_succ_above {k : ℕ} {c : Fin (k + 1) → K} (hc : Function.Injective c)
    (U : Fin (k + 1) → M.Sub Unit) (v : Fin (k + 1)) (s : K) :
    (canonical_cone_element hM hc (Function.update U v ⊥)).box_sum_over_finite_set (s, 1) =
      (canonical_cone_element hM (hc.comp v.succAbove_right_injective) (U ∘ v.succAbove)).box_sum_over_finite_set (s, 1) := by
  have := matrix_step_filtration_foundations.shift_under_embedding (build_frame_data_probabilistic_independence_bounds_3 _ (hc.comp v.succAbove_right_injective) (U ∘ v.succAbove))
    (build_frame_data_probabilistic_independence_bounds_3 c hc (Function.update U v ⊥)) v.succAboveEmb 0 (fun _ => ⟨1, by simp [build_frame_data_probabilistic_independence_bounds_3]⟩)
    (fun w => by simp [build_frame_data_probabilistic_independence_bounds_3]) (fun w hw => ?_)
    (s, 1) 1 one_ne_zero
  · simpa using this
  · obtain rfl : w = v := by_contra fun h => hw (Fin.exists_succAbove_eq h)
    simp [build_frame_data_probabilistic_independence_bounds_3, step_function_structure_entropy_decomposition_determinant.step_bot_eq_zero]

theorem dist_evals_bounded_by_two {c' : Fin k → K} (hc' : Function.Injective c') (U' : Fin k → M.Sub Unit)
    (v : Fin k) (h : ∀ w ≠ v, c w = c' w ∧ U w = U' w) (s : K) :
    dist ((canonical_cone_element hM hc U).box_sum_over_finite_set (s, 1)) ((canonical_cone_element hM hc' U').box_sum_over_finite_set (s, 1)) ≤ 2 := by
  cases k with
  | zero => exact v.elim0
  | succ n =>
    have joint_condition_transfer : (canonical_cone_element hM hc (Function.update U v ⊥)).box_sum_over_finite_set (s, 1) =
        (canonical_cone_element hM hc' (Function.update U' v ⊥)).box_sum_over_finite_set (s, 1) := by
      rw [update_submodule_eval_eq_succ_above, update_submodule_eval_eq_succ_above]
      congr 2 <;> funext w
      exacts [(h _ (v.succAbove_ne w)).1, (h _ (v.succAbove_ne w)).2]
    have tail_span : dist ((canonical_cone_element hM hc (Function.update U v ⊥)).box_sum_over_finite_set (s, 1)) ((canonical_cone_element hM hc' U').box_sum_over_finite_set (s, 1))
        ≤ 1 := by
      rw [joint_condition_transfer, dist_comm]
      exact update_construction_distance_bound hM hc' U' v s
    exact (dist_triangle _ _ _).trans (by linarith [update_construction_distance_bound hM hc U v s])

end entropy_decomposition_determinant.probabilistic_independence_bounds.lattice_element_bounds_and_evaluations
