module

public import Proofs.shear_frame_construction
public import Proofs.lattice_ball_norm_bound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.lattice_element_bounds_and_evaluations
open normed_smul_metric_space

variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

theorem pair_s_one_ne_zero (s : K) : ((s, 1) : K × K) ≠ 0 := fun h => one_ne_zero (congrArg Prod.snd h)

theorem basis_val_nonneg (𝔟 : matrix_step_filtration_foundations.integral_element_structure M) (h : 𝔟.bdd_above_condition) : 0 ≤ 𝔟.bound_sum_involving_T6 := by
  refine le_ciSup_of_le h 0 ?_
  have top : finite_strict_complete_distance.r_log_bound (⊤ : M.Sub (Fin 0)) = 0 := by simp [finite_strict_complete_distance.val_top_formula]
  have := finite_strict_complete_distance.val_strictMono_2.monotone (le_top : 𝔟.b 0 ≤ ⊤)
  simp only [Nat.cast_zero, zero_mul]
  linarith

theorem cone_val_nonneg (c : matrix_step_filtration_foundations.step_function_structure_matrix_step_filtration_foundations M) : 0 ≤ c.bound_sum_involving_T6 := integral_nonneg fun a => basis_val_nonneg _ (c.deg a)

theorem relation_zero_zero_lattice_element_bounds_and_evaluations : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (0 : M.F) 0 := by
  refine ⟨fun a => ?_, step_function_structure_entropy_decomposition_determinant.const_step_eq_top_le (by norm_num), step_function_structure_entropy_decomposition_determinant.const_step_eq_bot_gt (by norm_num)⟩
  have h₀ : ((⌈a⌉ : ℤ) : ℝ) ≤ 0 ↔ a ≤ 0 := by rw [← Int.ceil_nonpos (a := a)]; norm_cast
  simp only [step_function_structure_entropy_decomposition_determinant.zero_step_eq_ite, h₀]

variable [Infinite K] (hM : M.top_val = 1) {k : ℕ} {c : Fin k → K} (hc : Function.Injective c) (U : Fin k → M.Sub Unit)

theorem decomposition_properties (D : matrix_step_filtration_foundations.matrix_step_function_data_structure M k) : D.filtered_ring_structure_witt_verschiebung_filtration (D.h hM) = (D.h hM).cofinite_limit_distance (D.h hM) ∧ ∀ p ≠ 0,
    matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations ((D.h hM).ef p) D.is_real_vector ∧ ((D.h hM).ef p).step_mean = ∑ v, (D.z v).step_mean ∧
      hermitian_norm ((D.h hM).ef p) ^ 2 = (D.h hM).cofinite_limit_distance (D.h hM) :=
  ⟨D.defect_equals_self_pairing, fun _ hp => ⟨D.ratio_bound_at_origin hp, D.euclidean_sequence_length_sum hp, (D.horner_eval.self_cross_ratio_is_square hp).symm⟩⟩

abbrev canonical_cone_element : matrix_step_filtration_foundations.step_function_structure_matrix_step_filtration_foundations M := (build_frame_data_probabilistic_independence_bounds_2 c hc U).h hM

theorem norm_eq_sum_val (s : K) : ((canonical_cone_element hM hc U).ef (s, 1)).step_mean = ∑ v, val (U v) := by
  refine (((decomposition_properties hM (build_frame_data_probabilistic_independence_bounds_2 c hc U)).2 _ (pair_s_one_ne_zero s)).2.1).trans ?_
  exact Finset.sum_congr rfl fun v _ => step_function_structure_entropy_decomposition_determinant.mass_of_L_eq_val (U v)

theorem norm_sq_eq_inner_lattice_element_bounds_and_evaluations (s : K) : hermitian_norm ((canonical_cone_element hM hc U).ef (s, 1)) ^ 2 = (canonical_cone_element hM hc U).cofinite_limit_distance (canonical_cone_element hM hc U) :=
  ((decomposition_properties hM (build_frame_data_probabilistic_independence_bounds_2 c hc U)).2 _ (pair_s_one_ne_zero s)).2.2

theorem step_zero_is_top (s : K) : ((canonical_cone_element hM hc U).ef (s, 1)).step 0 = ⊤ := by
  let D₀ : matrix_step_filtration_foundations.matrix_step_function_data_structure M k := { build_frame_data_probabilistic_independence_bounds_2 c hc U with z := fun _ => 0, R := fun _ => 0, int := fun _ => relation_zero_zero_lattice_element_bounds_and_evaluations }
  have top : ((D₀.h hM).ef (s, 1)).step (-(D₀.is_real_vector : ℝ)) = ⊤ :=
    ((decomposition_properties hM D₀).2 _ (pair_s_one_ne_zero s)).1.2.1
  have is_real_vector : D₀.is_real_vector = 0 := Finset.sum_const_zero
  rw [is_real_vector, Nat.cast_zero, neg_zero] at top
  rw [eq_top_iff, ← top]
  refine matrix_step_filtration_foundations.integral_element_structure.valuation_monotone_in_basis (matrix_step_filtration_foundations.step_monotonicity_from_z_ordering D₀ (build_frame_data_probabilistic_independence_bounds_2 c hc U) rfl (fun v a => ?_) 0) _
  change (0 : M.F).step a ≤ (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (U v)).step a
  rw [step_function_structure_entropy_decomposition_determinant.zero_step_eq_ite, step_function_structure_entropy_decomposition_determinant.indicator_step_eq_ite]
  split_ifs <;> simp

theorem step_above_k_is_bot (s : K) {a : ℝ} (ha : (k : ℝ) < a) : ((canonical_cone_element hM hc U).ef (s, 1)).step a = ⊥ := by
  have approximation_step_frobenius_approximation_convergence : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations ((canonical_cone_element hM hc U).ef (s, 1)) (build_frame_data_probabilistic_independence_bounds_2 c hc U).is_real_vector :=
    ((decomposition_properties hM (build_frame_data_probabilistic_independence_bounds_2 c hc U)).2 _ (pair_s_one_ne_zero s)).1
  have is_real_vector : (build_frame_data_probabilistic_independence_bounds_2 c hc U).is_real_vector = k := by simp [matrix_step_filtration_foundations.matrix_step_function_data_structure.is_real_vector, build_frame_data_probabilistic_independence_bounds_2]
  rw [is_real_vector] at approximation_step_frobenius_approximation_convergence
  rw [approximation_step_frobenius_approximation_convergence.1, eq_bot_iff, ← approximation_step_frobenius_approximation_convergence.2.2]
  refine step_function_structure_entropy_decomposition_determinant.anti _ ?_
  have : (k : ℤ) < ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast ha)
  exact_mod_cast this

theorem norm_sq_plus_val_bound (s : K) : hermitian_norm ((canonical_cone_element hM hc U).ef (s, 1)) ^ 2 + (canonical_cone_element hM hc U).bound_sum_involving_T6 ≤
    ∑ v, inner_product_def (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (U v)) ((canonical_cone_element hM hc U).ef (c v, 1)) := by
  have deg : (build_frame_data_probabilistic_independence_bounds_2 c hc U).filtered_ring_structure_witt_verschiebung_filtration (canonical_cone_element hM hc U) = (canonical_cone_element hM hc U).cofinite_limit_distance (canonical_cone_element hM hc U) :=
    (decomposition_properties hM (build_frame_data_probabilistic_independence_bounds_2 c hc U)).1
  rw [norm_sq_eq_inner_lattice_element_bounds_and_evaluations, ← deg, matrix_step_filtration_foundations.matrix_step_function_data_structure.filtered_ring_structure_witt_verschiebung_filtration, sub_add_cancel]
  refine Finset.sum_le_sum fun v _ => ?_
  simpa [build_frame_data_probabilistic_independence_bounds_2, shear_matrix_eq] using
    (matrix_step_filtration_foundations.limUnder_bounded_by (shear_matrix_det_nonzero (c v)) (canonical_cone_element hM hc U) (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (U v)) 1 (unit_sub_eval_eq_one (U v))).2

theorem dist_update_bound_lattice_element_bounds_and_evaluations (v : Fin k) (s : K) :
    dist ((canonical_cone_element hM hc U).ef (s, 1)) ((canonical_cone_element hM hc (Function.update U v ⊥)).ef (s, 1)) ≤ 1 := by
  refine (matrix_step_filtration_foundations.eval_distance_le_sum_of_distances (build_frame_data_probabilistic_independence_bounds_2 c hc U) (build_frame_data_probabilistic_independence_bounds_2 c hc (Function.update U v ⊥)) rfl _ (pair_s_one_ne_zero s)).trans ?_
  rw [Finset.sum_eq_single v (fun w _ hw => by simp [build_frame_data_probabilistic_independence_bounds_2, Function.update_of_ne hw]) (by simp)]
  simpa [build_frame_data_probabilistic_independence_bounds_2, step_function_structure_entropy_decomposition_determinant.step_fun_bot_equals_zero, hermitian_norm] using weight_valuation_le_one (L := M.Sub Unit) hM (U v)

theorem update_bot_eq_succAbove_eval {k : ℕ} {c : Fin (k + 1) → K} (hc : Function.Injective c) (U : Fin (k + 1) → M.Sub Unit)
    (v : Fin (k + 1)) (s : K) : (canonical_cone_element hM hc (Function.update U v ⊥)).ef (s, 1) =
      (canonical_cone_element hM (hc.comp v.succAbove_right_injective) (U ∘ v.succAbove)).ef (s, 1) := by
  have := matrix_step_filtration_foundations.scaling_under_embedding_shift (build_frame_data_probabilistic_independence_bounds_2 _ (hc.comp v.succAbove_right_injective) (U ∘ v.succAbove))
    (build_frame_data_probabilistic_independence_bounds_2 c hc (Function.update U v ⊥)) v.succAboveEmb 0 (fun w => ⟨1, (one_smul _ _).symm⟩)
    (fun w => by simp [build_frame_data_probabilistic_independence_bounds_2]) (fun w hw => ?_) (s, 1) 1 one_ne_zero
  · simpa using this
  · obtain rfl : w = v := by simpa using hw
    simp [build_frame_data_probabilistic_independence_bounds_2, step_function_structure_entropy_decomposition_determinant.step_fun_bot_equals_zero]

theorem eval_close_when_agree_except_one {c' : Fin k → K} (hc' : Function.Injective c') (U' : Fin k → M.Sub Unit) (v : Fin k)
    (h : ∀ w ≠ v, c w = c' w ∧ U w = U' w) (s : K) :
    dist ((canonical_cone_element hM hc U).ef (s, 1)) ((canonical_cone_element hM hc' U').ef (s, 1)) ≤ 2 := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by have := v.pos; omega⟩
  have h₁ := dist_update_bound_lattice_element_bounds_and_evaluations hM hc U v s
  have h₂ := dist_update_bound_lattice_element_bounds_and_evaluations hM hc' U' v s
  have aeval_tower_composition_algebra_tower_analytic_eval : c' ∘ v.succAbove = c ∘ v.succAbove := funext fun w => (h _ (v.succAbove_ne w)).1.symm
  have nat_equiv_unit_finsupp : U' ∘ v.succAbove = U ∘ v.succAbove := funext fun w => (h _ (v.succAbove_ne w)).2.symm
  rw [update_bot_eq_succAbove_eval] at h₁ h₂
  simp only [aeval_tower_composition_algebra_tower_analytic_eval, nat_equiv_unit_finsupp] at h₂
  linarith [dist_triangle_right ((canonical_cone_element hM hc U).ef (s, 1)) ((canonical_cone_element hM hc' U').ef (s, 1))
    ((canonical_cone_element hM (hc.comp v.succAbove_right_injective) (U ∘ v.succAbove)).ef (s, 1))]

end entropy_decomposition_determinant.probabilistic_independence_bounds.lattice_element_bounds_and_evaluations
