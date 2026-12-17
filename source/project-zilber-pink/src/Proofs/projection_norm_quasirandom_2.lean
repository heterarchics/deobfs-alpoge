module

public import Proofs.probabilistic_independence_bounds_9
public import Proofs.lattice_filtration_expansion

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds (step_decomposition_degree_sum good_curve_structure step_function_periodic_bounded build_frame_data_probabilistic_independence_bounds_3 scaled_frame_vector_probabilistic_independence_bounds_3 step_submodule_probabilistic_independence_bounds_3)
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds (shear_matrix_eq truncated_composition_in_kernel projection_commutes_with_smul_probabilistic_independence_bounds_3)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.matrix_reduction_relation
open _root_.entropy_decomposition_determinant _root_.entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space lattice_element_bounds_and_evaluations

section Field
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {k m : ℕ}

def upper_triangular_shear_matrix_projection_norm_quasirandom_bounds (i : Fin (m + 1)) : Matrix (Fin 2) (Fin 2) ℤ := !![1, -((i : ℕ) + 1); 0, 1]

theorem of_fin_succ_embedding (i : Fin (m + 1)) :
    matrix_step_filtration_foundations.one_point_matrix_matrix_step_filtration_foundations (fin_succ_cast_to_field K i : OnePoint K) = matrix_map_int_to_ring K (upper_triangular_shear_matrix_projection_norm_quasirandom_bounds i) := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [shear_matrix_eq, fin_succ_cast_to_field, upper_triangular_shear_matrix_projection_norm_quasirandom_bounds]

theorem bounded_projection_norm_quasirandom_bounds (i : Fin (m + 1)) : matrix_max_abs_entry (upper_triangular_shear_matrix_projection_norm_quasirandom_bounds i) ≤ m + 1 := by
  refine Finset.sup_le fun ⟨a, b⟩ _ => ?_
  have := i.isLt
  fin_cases a <;> fin_cases b <;> simp [upper_triangular_shear_matrix_projection_norm_quasirandom_bounds]; omega

theorem unnamed_projection_norm_quasirandom_bounds {c : Fin k → K} (h : Function.Injective c) (U : Fin k → M.Sub Unit) {x : K}
    (hx : ∀ v, x ≠ c v) : (build_frame_data_probabilistic_independence_bounds_3 c h U).bounded_prime_predicate (x, 1) :=
  ⟨fun e => one_ne_zero (congrArg Prod.snd e), fun v e => hx v <| by
    simpa [matrix_step_filtration_foundations.matrix_step_function_data_structure.linear_combination_of_evaluations, build_frame_data_probabilistic_independence_bounds_3, shear_matrix_eq, ← sub_eq_add_neg, sub_eq_zero] using e⟩

theorem scaling_identity_projection_norm_quasirandom_bounds [Infinite K] (hM : M.lift_sum_formula = 1) {ι : Type} {ν : ι → K} {ϑ : ℝ≥0} {r : ℕ}
    {z : ι → M.F} {σ : Fin (2 * r) → ι} (h : Function.Injective (ν ∘ σ)) {x : K}
    (hx : ∀ v, x ≠ ν (σ v)) :
    scaled_frame_vector_probabilistic_independence_bounds_3 hM ν ϑ r z σ x = (ϑ • (build_frame_data_probabilistic_independence_bounds_3 _ h (scaled_ker_projection ϑ r z σ)).box_sum_over_finite_set (x, 1)).translate_step (-(r * ϑ)) := by
  rw [injective_formula_lattice_element_bounds_and_evaluations_2 hM h]
  congr 2
  exact matrix_step_filtration_foundations.matrix_step_function_data_structure.step_id_on_valid _ (unnamed_projection_norm_quasirandom_bounds h _ hx)

theorem step_commutes_smul {W : admissible_structure_entropy_decomposition_determinant K} (g : equiv_relabeling_as_monodromy_matrix) (z : W.M.F) (a : ℝ) :
    step_function_structure_entropy_decomposition_determinant.lift_equiv ((g • z).step a) = g • (step_function_structure_entropy_decomposition_determinant.lift_equiv (z.step a) : W.M.F) :=
  step_function_structure_entropy_decomposition_determinant.ext <| funext fun b => by
    simp only [admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def, admissible_structure_entropy_decomposition_determinant.step_commutes_with_group_action_admissible_group_action, step_function_structure_entropy_decomposition_determinant.indicator_step_value]
    split_ifs <;> simp

end Field

variable {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {C : ℝ} {k m : ℕ}

theorem exists_extension_with_constraints {σ : Fin k → Fin (m + 1)} (h : Function.Injective (fin_succ_cast_to_field ℚ ∘ σ))
    {U : Fin k → A.M.Sub Unit} (hU : ∀ v, A.finite_step_range_condition (step_function_structure_entropy_decomposition_determinant.lift_equiv (U v))) :
    ∃ E : matroid_structure_entropy_decomposition_determinant_3.bounded_matrix_family A k, E.tomatrix_step_function_data_structure = build_frame_data_probabilistic_independence_bounds_3 _ h U ∧ E.H = m + 1 ∧ ∀ v, E.parameterized_level_map v = upper_triangular_shear_matrix_projection_norm_quasirandom_bounds (σ v) :=
  ⟨⟨build_frame_data_probabilistic_independence_bounds_3 _ h U, fun v => upper_triangular_shear_matrix_projection_norm_quasirandom_bounds (σ v), fun v => of_fin_succ_embedding (σ v),
    fun _ => by simp [upper_triangular_shear_matrix_projection_norm_quasirandom_bounds], hU, m + 1, fun v => bounded_projection_norm_quasirandom_bounds (σ v)⟩,
    rfl, rfl, fun _ => rfl⟩

variable {ϑ : ℝ≥0} {r : ℕ} {z₀ : A.M.F} (g : Fin (m + 1) → equiv_relabeling_as_monodromy_matrix) {σ : Fin (2 * r) → Fin (m + 1)}

theorem averaging_preserves_membership_and_weight (hA : good_curve_structure d C) (h_threshold_pos : 0 < ϑ) (fin : A.finite_step_range_condition z₀)
    (eta_decay_rate : step_function_periodic_bounded z₀ ϑ (r * ϑ)) :
    (∀ v, A.finite_step_range_condition (step_function_structure_entropy_decomposition_determinant.lift_equiv (scaled_ker_projection ϑ r (fun i => g i • z₀) σ v))) ∧
      ϑ * ∑ v, d.D (step_function_structure_entropy_decomposition_determinant.lift_equiv (scaled_ker_projection ϑ r (fun i => g i • z₀) σ v)) = d.D z₀ := by
  obtain ⟨hfin, hsum⟩ := step_decomposition_degree_sum hA fin (NNReal.coe_pos.2 h_threshold_pos) eta_decay_rate
  refine ⟨fun v => ?_, hsum ▸ congrArg _ (Finset.sum_congr rfl fun v _ => ?_)⟩ <;> erw [step_commutes_smul]
  exacts [(hfin _).map_submodule_by_linear _, d.degree_invariant_under_torsor _ (hfin _)]

theorem averaging_weight_upper_bound (hA : good_curve_structure d C) (h_threshold_pos : 0 < ϑ) (fin : A.finite_step_range_condition z₀)
    (eta_decay_rate : step_function_periodic_bounded z₀ ϑ (r * ϑ)) (h : Function.Injective (fin_succ_cast_to_field ℚ ∘ σ)) :
    A.finite_step_range_condition (scaled_frame_vector_probabilistic_independence_bounds_3 A.mass (fin_succ_cast_to_field ℚ) ϑ r (fun i => g i • z₀) σ 0) ∧
      d.D (scaled_frame_vector_probabilistic_independence_bounds_3 A.mass (fin_succ_cast_to_field ℚ) ϑ r (fun i => g i • z₀) σ 0) ≤
        d.D z₀ + ϑ * (C * (2 * r) ^ 2 * Real.log (2 * (m + 1) * (2 * r))) := by
  have almost_every := averaging_preserves_membership_and_weight (σ := σ) g hA h_threshold_pos fin eta_decay_rate
  obtain ⟨E, hE, hH, -⟩ := exists_extension_with_constraints h almost_every.1
  have h0 : ∀ v, (0 : ℚ) ≠ fin_succ_cast_to_field ℚ (σ v) := fun v => (Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)).symm
  have last_component_5 : scaled_frame_vector_probabilistic_independence_bounds_3 A.mass (fin_succ_cast_to_field ℚ) ϑ r (fun i => g i • z₀) σ 0 =
      (ϑ • E.box_sum_over_finite_set (imag_det_def (0, 1))).translate_step (-(r * ϑ)) := by simp [scaling_identity_projection_norm_quasirandom_bounds A.mass h h0, hE, imag_det_def]
  have smooth_function_bound_prop := hA.elliptic_height E (0, 1) (isCoprime_zero_left.2 isUnit_one)
    (by simpa [imag_det_def, hE] using unnamed_projection_norm_quasirandom_bounds h _ h0)
  simp [matrix_step_filtration_foundations.matrix_step_function_data_structure.is_real_vector, hE, build_frame_data_probabilistic_independence_bounds_3, hH, ht] at smooth_function_bound_prop
  refine ⟨last_component_5 ▸ ((matroid_structure_entropy_decomposition_determinant_3.field_element_property _ E.fin _).smul _).translate_step _, ?_⟩
  rw [last_component_5, d.D_smul_eq, ← almost_every.2, ← mul_add]
  exact mul_le_mul_of_nonneg_left (by simpa [hE, build_frame_data_probabilistic_independence_bounds_3] using smooth_function_bound_prop) ϑ.2

theorem reduction_distance_bound_projection_norm_quasirandom_bounds (P : Nat.Primes) (h : Function.Injective (fin_succ_cast_to_field ℚ ∘ σ))
    (h' : Function.Injective (fin_succ_cast_to_field (algebraic_closure_zmod P) ∘ σ)) {E : matroid_structure_entropy_decomposition_determinant_3.bounded_matrix_family A (2 * r)}
    (hE : E.tomatrix_step_function_data_structure = build_frame_data_probabilistic_independence_bounds_3 _ h (scaled_ker_projection ϑ r (fun i => g i • z₀) σ)) (hg : ∀ v, E.parameterized_level_map v = upper_triangular_shear_matrix_projection_norm_quasirandom_bounds (σ v))
    {δ : ℝ} (hδ : ∀ E' : matrix_step_filtration_foundations.matrix_step_function_data_structure (A.res P).M (2 * r), E.matrix_family_local_compat P E' → ∀ x : ℤ × ℤ,
      E'.bounded_prime_predicate (x.1, x.2) → dist (A.field_map P (E.box_sum_over_finite_set (imag_det_def x))) (E'.box_sum_over_finite_set (x.1, x.2)) ≤ δ) (x : ℕ)
    (hx : ∀ v, (x : algebraic_closure_zmod P) ≠ fin_succ_cast_to_field _ (σ v)) :
    dist (A.field_map P (scaled_frame_vector_probabilistic_independence_bounds_3 A.mass (fin_succ_cast_to_field ℚ) ϑ r (fun i => g i • z₀) σ x))
      (scaled_frame_vector_probabilistic_independence_bounds_3 (A.res P).mass (fin_succ_cast_to_field _) ϑ r (fun i => g i • A.field_map P z₀) σ x) ≤ ϑ * δ := by
  have red : E.matrix_family_local_compat P (build_frame_data_probabilistic_independence_bounds_3 _ h' (scaled_ker_projection ϑ r (fun i => g i • A.field_map P z₀) σ)) :=
    ⟨fun v => hg v ▸ of_fin_succ_embedding (σ v), fun v => by
      show step_function_structure_entropy_decomposition_determinant.lift_equiv (step_submodule_probabilistic_independence_bounds_3 ϑ r (g (σ v) • A.field_map P z₀) v) = A.field_map P (E.tomatrix_step_function_data_structure.z v)
      rw [hE, ← projection_commutes_with_smul_probabilistic_independence_bounds_3]; exact (matroid_structure_entropy_decomposition_determinant_3.map_commutes_with_sub_lift P _).symm, (congrArg matrix_step_filtration_foundations.matrix_step_function_data_structure.R hE).symm⟩
  have hxQ : ∀ v, (x : ℚ) ≠ fin_succ_cast_to_field ℚ (σ v) := fun v e => hx v (by rw [Nat.cast_inj.1 e]; rfl)
  have key := hδ _ red (x, 1) (by simpa using unnamed_projection_norm_quasirandom_bounds h' _ hx)
  simp only [hE, imag_det_def, Int.cast_natCast, Int.cast_one] at key
  rw [scaling_identity_projection_norm_quasirandom_bounds A.mass h hxQ, scaling_identity_projection_norm_quasirandom_bounds (A.res P).mass h' hx, matroid_structure_entropy_decomposition_determinant_3.proj_translation,
    matroid_structure_entropy_decomposition_determinant_3.proj_smul_x, step_function_structure_entropy_decomposition_determinant.dist_preserved_under_step_map, normed_smul_metric_space.dist_smul_nnreal]
  exact mul_le_mul_of_nonneg_left key ϑ.2

end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.matrix_reduction_relation
