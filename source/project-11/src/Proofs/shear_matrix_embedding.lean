module

public import Proofs.sc_parameter_definitions
public import Proofs.scaled_frame_collision

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.field_lifting_and_implicit_function
open normed_smul_metric_space lattice_element_bounds_and_evaluations

section Field
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {k m : ℕ}

def upper_triangular_shear_matrix_projection_norm_quasirandom_bounds (i : Fin (m + 1)) : Matrix (Fin 2) (Fin 2) ℤ := !![1, -((i : ℕ) + 1); 0, 1]

theorem one_point_matrix_action_identity (i : Fin (m + 1)) : matrix_step_filtration_foundations.one_point_to_matrix_matrix_step_filtration_foundations (fin_succ_cast_to_field K i : OnePoint K) = matrix_map_int_to_ring K (upper_triangular_shear_matrix_projection_norm_quasirandom_bounds i) := by
  rw [shear_matrix_eq]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [upper_triangular_shear_matrix_projection_norm_quasirandom_bounds, fin_succ_cast_to_field]

theorem shear_matrix_order_bound (i : Fin (m + 1)) : matrix_max_abs_entry (upper_triangular_shear_matrix_projection_norm_quasirandom_bounds i) ≤ m + 1 := by
  refine Finset.sup_le fun ⟨a, b⟩ _ => ?_
  have := i.2
  fin_cases a <;> fin_cases b <;> simp [upper_triangular_shear_matrix_projection_norm_quasirandom_bounds]
  omega

theorem injective_avoidance_property {c : Fin k → K} (h : Function.Injective c) (U : Fin k → M.Sub Unit) {x : K}
    (hx : ∀ v, x ≠ c v) : (build_frame_data_probabilistic_independence_bounds_2 c h U).twisted_all_steps_in_complement (x, 1) :=
  ⟨pair_s_one_ne_zero x, fun v => by simpa [matrix_step_filtration_foundations.matrix_step_function_data_structure.linear_2, build_frame_data_probabilistic_independence_bounds_2, shear_matrix_eq, ← sub_eq_add_neg, sub_eq_zero] using hx v⟩

theorem infinite_field_evaluation_formula [Infinite K] (hM : M.top_val = 1) {ι : Type} {ν : ι → K} {ϑ : ℝ≥0} {r : ℕ} {z : ι → M.F}
    {σ : Fin (2 * r) → ι} (h : Function.Injective (ν ∘ σ)) {x : K} (hx : ∀ v, x ≠ ν (σ v)) :
    scaled_frame_vector_probabilistic_independence_bounds_2 hM ν ϑ r z σ x = (ϑ • (build_frame_data_probabilistic_independence_bounds_2 _ h (approximation_step_frobenius_approximation_convergence ϑ r z σ)).support_pair (x, 1)).bounded_shift (-(r * ϑ)) := by
  rw [scaled_frame_vector_injective_case hM h, ← matrix_step_filtration_foundations.matrix_step_function_data_structure.step_identity_on_valid_points _ (injective_avoidance_property h _ hx)]

theorem step_commutes_with_smul {W : admissible_structure_entropy_decomposition_determinant K} (g : equiv_relabeling_as_monodromy_matrix) (z : W.M.F) (a : ℝ) :
    step_function_structure_entropy_decomposition_determinant.ite_one_zero ((g • z).step a) = g • (step_function_structure_entropy_decomposition_determinant.ite_one_zero (z.step a) : W.M.F) :=
  (step_function_structure_entropy_decomposition_determinant.map_commutes_with_orthogonal_pair_lattice_steps_2 _ (W.log_bound_invariant g Unit) ((W.act.hom g).app Unit).map_top' _).symm
end Field

variable {A : adelic_structure} {d : entropy_structure A} {C : ℝ} {k m : ℕ}

theorem exists_embedding_with_prescribed_vertices {σ : Fin k → Fin (m + 1)} (h : Function.Injective (fin_succ_cast_to_field ℚ ∘ σ)) {U : Fin k → A.M.Sub Unit}
    (hU : ∀ v, A.finite_step_range_condition (step_function_structure_entropy_decomposition_determinant.ite_one_zero (U v))) :
    ∃ E : adelic_structure.bounded_matrix_family A k, E.tomatrix_step_function_data_structure = build_frame_data_probabilistic_independence_bounds_2 _ h U ∧ E.H = m + 1 ∧ ∀ v, E.degree_shifted_map v = upper_triangular_shear_matrix_projection_norm_quasirandom_bounds (σ v) :=
  ⟨{ tomatrix_step_function_data_structure := build_frame_data_probabilistic_independence_bounds_2 _ h U
     degree_shifted_map := fun v => upper_triangular_shear_matrix_projection_norm_quasirandom_bounds (σ v)
     cast := fun v => one_point_matrix_action_identity (σ v)
     one := fun v => by simp [upper_triangular_shear_matrix_projection_norm_quasirandom_bounds]
     fin := hU
     H := m + 1
     bound := fun v => shear_matrix_order_bound (σ v) }, rfl, rfl, fun _ => rfl⟩

variable {ϑ : ℝ≥0} {r : ℕ} {z₀ : A.M.F} (g : Fin (m + 1) → equiv_relabeling_as_monodromy_matrix) {σ : Fin (2 * r) → Fin (m + 1)}

theorem scaled_partition_preserves_mass_and_diameter_sum (hA : good_curve_structure d C) (h_threshold_pos : 0 < ϑ) (fin : A.finite_step_range_condition z₀) (digit_weight : step_function_periodic_bounded z₀ ϑ (r * ϑ)) :
    (∀ v, A.finite_step_range_condition (step_function_structure_entropy_decomposition_determinant.ite_one_zero (approximation_step_frobenius_approximation_convergence ϑ r (fun i => g i • z₀) σ v))) ∧
      ϑ * ∑ v, d.D (step_function_structure_entropy_decomposition_determinant.ite_one_zero (approximation_step_frobenius_approximation_convergence ϑ r (fun i => g i • z₀) σ v)) = d.D z₀ := by
  obtain ⟨h₁, h₂⟩ := step_decomposition_sum hA fin (show (0 : ℝ) < ϑ from h_threshold_pos) digit_weight
  simp only [approximation_step_frobenius_approximation_convergence, step_submodule_probabilistic_independence_bounds_2, step_commutes_with_smul]
  exact ⟨fun v => (h₁ _).map_scalar_mult _, by rw [← h₂]; congr 1; exact Finset.sum_congr rfl fun v _ => d.degree_invariant_under_torsor _ (h₁ _)⟩

theorem exists_point_in_A_with_bounded_diameter (hA : good_curve_structure d C) (h_threshold_pos : 0 < ϑ) (fin : A.finite_step_range_condition z₀) (digit_weight : step_function_periodic_bounded z₀ ϑ (r * ϑ))
    (h : Function.Injective (fin_succ_cast_to_field ℚ ∘ σ)) :
    A.finite_step_range_condition (scaled_frame_vector_probabilistic_independence_bounds_2 A.mass (fin_succ_cast_to_field ℚ) ϑ r (fun i => g i • z₀) σ 0) ∧
      d.D (scaled_frame_vector_probabilistic_independence_bounds_2 A.mass (fin_succ_cast_to_field ℚ) ϑ r (fun i => g i • z₀) σ 0) ≤
        d.D z₀ + ϑ * (C * (2 * r) ^ 2 * Real.log (2 * (m + 1) * (2 * r))) := by
  obtain ⟨h₁, h₂⟩ := scaled_partition_preserves_mass_and_diameter_sum g (σ := σ) hA h_threshold_pos fin digit_weight
  obtain ⟨E, hE, hH, -⟩ := exists_embedding_with_prescribed_vertices h h₁
  have off : ∀ v, (0 : ℚ) ≠ fin_succ_cast_to_field ℚ (σ v) := fun v => (Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)).symm
  have point : int_pair_to_rat_pair (0, 1) = (0, 1) := by simp [int_pair_to_rat_pair]
  have total_rank_sum : E.total_rank_sum = 2 * r := by simp [hE, matrix_step_filtration_foundations.matrix_step_function_data_structure.total_rank_sum, build_frame_data_probabilistic_independence_bounds_2]
  have pair_zero_eq_encode_decode_state := hA.elliptic_height E (0, 1) isCoprime_one_right (by rw [point, hE]; exact injective_avoidance_property h _ off)
  rw [infinite_field_evaluation_formula A.mass h off, d.depth_scalar_mul_exact]
  refine ⟨((adelic_structure.mass_le_height_all_rational_points _ h₁ _).smul _).bounded_shift _, ?_⟩
  rw [point, total_rank_sum, hH, hE] at pair_zero_eq_encode_decode_state
  rw [← h₂, ← mul_add]
  refine mul_le_mul_of_nonneg_left (pair_zero_eq_encode_decode_state.trans_eq ?_) ϑ.2
  simp [ht, build_frame_data_probabilistic_independence_bounds_2]

theorem reduction_preserves_mass_distance_bound (P : Nat.Primes) (h : Function.Injective (fin_succ_cast_to_field ℚ ∘ σ))
    (h' : Function.Injective (fin_succ_cast_to_field (algebraic_closure_zmod P) ∘ σ)) {E : adelic_structure.bounded_matrix_family A (2 * r)}
    (hE : E.tomatrix_step_function_data_structure = build_frame_data_probabilistic_independence_bounds_2 _ h (approximation_step_frobenius_approximation_convergence ϑ r (fun i => g i • z₀) σ)) (hg : ∀ v, E.degree_shifted_map v = upper_triangular_shear_matrix_projection_norm_quasirandom_bounds (σ v)) {δ : ℝ}
    (hδ : ∀ E' : matrix_step_filtration_foundations.matrix_step_function_data_structure (A.res P).M (2 * r), E.reduction_compatibility_submodule_elimination_and_entropy P E' → ∀ x : ℤ × ℤ, E'.twisted_all_steps_in_complement (x.1, x.2) →
      dist (A.res_functorial_map P (E.support_pair (int_pair_to_rat_pair x))) (E'.support_pair (x.1, x.2)) ≤ δ) (x : ℕ) (hx : ∀ v, (x : algebraic_closure_zmod P) ≠ fin_succ_cast_to_field _ (σ v)) :
    dist (A.res_functorial_map P (scaled_frame_vector_probabilistic_independence_bounds_2 A.mass (fin_succ_cast_to_field ℚ) ϑ r (fun i => g i • z₀) σ x))
      (scaled_frame_vector_probabilistic_independence_bounds_2 (A.res P).mass (fin_succ_cast_to_field _) ϑ r (fun i => g i • A.res_functorial_map P z₀) σ x) ≤ ϑ * δ := by
  have off : ∀ v, (x : ℚ) ≠ fin_succ_cast_to_field ℚ (σ v) := fun v e => hx v (congrArg _ (Nat.cast_injective e))
  have red : E.reduction_compatibility_submodule_elimination_and_entropy P (build_frame_data_probabilistic_independence_bounds_2 _ h' (approximation_step_frobenius_approximation_convergence ϑ r (fun i => g i • A.res_functorial_map P z₀) σ)) := by
    refine ⟨fun v => (hg v).symm ▸ one_point_matrix_action_identity (σ v), fun v => ?_, by rw [hE]; rfl⟩
    rw [hE]
    simp only [build_frame_data_probabilistic_independence_bounds_2, approximation_step_frobenius_approximation_convergence, step_submodule_probabilistic_independence_bounds_2, adelic_structure.commutes_with_submodule_elimination_and_entropy, ← projection_commutes_with_smul_probabilistic_independence_bounds_2, adelic_structure.step_commutes_with_red]
  have key := hδ _ red (x, 1) (by simpa using injective_avoidance_property h' _ hx)
  rw [infinite_field_evaluation_formula _ h off, infinite_field_evaluation_formula _ h' hx, adelic_structure.proj_translation, adelic_structure.proj_smul_x, step_function_structure_entropy_decomposition_determinant.shift_preserves_distance_orthogonal_pair_lattice_steps,
    normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure]
  refine mul_le_mul_of_nonneg_left ?_ ϑ.2
  simpa [int_pair_to_rat_pair, hE] using key

end entropy_decomposition_determinant.probabilistic_independence_bounds.field_lifting_and_implicit_function
