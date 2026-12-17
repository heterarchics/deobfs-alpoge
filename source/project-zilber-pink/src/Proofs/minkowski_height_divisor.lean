module
public import Proofs.diagram_data_mackey
public import Proofs.empty_module_14
import Proofs.submodule_coloring_predicate
import Proofs.kernel_equivariance_local

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds (kernel_quotient_valid)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.measure_minkowski_constructions
open _root_.entropy_decomposition_determinant _root_.entropy_decomposition_determinant.measure_minkowski_constructions
open normed_smul_metric_space

theorem height_eq_divisor_height {K : Type} [Field K] [Infinite K] {M : finite_strict_complete_distance.{0} K} (hM : M.lift_sum_formula = 1) {k : ℕ} (D : matrix_step_filtration_foundations.matrix_step_function_data_structure M k)
    {N : Fin k → OnePoint K} (hg : ∀ v, D.g v = matrix_step_filtration_foundations.one_point_matrix_matrix_step_filtration_foundations (N v)) {s : K × K} (hs : s ≠ 0) :
    mackey_point_evaluation hM N D.z s = (D.h hM).box_sum_over_finite_set s :=
  eq_dual_map hM D N (fun v => ⟨1, by rw [hg v, one_smul]⟩) hs

def three_by_three_integer_matrices : Fin 3 → Matrix (Fin 2) (Fin 2) ℤ := ![!![1, 0; 0, 1], !![1, -1; 0, 1], !![0, 1; -1, 0]]
theorem embed_fin3_to_matrix_eq (K : Type) [Field K] (v : Fin 3) : matrix_step_filtration_foundations.one_point_matrix_matrix_step_filtration_foundations (projective_three_points K v) = matrix_map_int_to_ring K (three_by_three_integer_matrices v) := by
  ext a b
  fin_cases v <;> fin_cases a <;> fin_cases b <;> simp [three_by_three_integer_matrices, projective_three_points, matrix_step_filtration_foundations.one_point_matrix_matrix_step_filtration_foundations, matrix_map_int_to_ring]
theorem det_eq_one_measure_minkowski_constructions_3 (v : Fin 3) : (three_by_three_integer_matrices v).det = 1 := by
  fin_cases v <;> simp [three_by_three_integer_matrices, Matrix.det_fin_two]
theorem lift_matrix_height_bound (v : Fin 3) : matrix_max_abs_entry (three_by_three_integer_matrices v) ≤ 1 := by
  refine Finset.sup_le fun ⟨a, b⟩ _ => ?_
  fin_cases v <;> fin_cases a <;> fin_cases b <;> simp [three_by_three_integer_matrices]
theorem pair_zero_one_ne_zero_measure_minkowski_constructions_3 (K : Type) [Field K] : ((0, 1) : K × K) ≠ 0 := by
  simp [Prod.ext_iff]

variable {A : matroid_structure_entropy_decomposition_determinant_3} {Γ : Type} {Z : saturation_set → Γ} {I : Finset pair_index_type_entropy_decomposition_determinant} {l : ℝ≥0} {ρ : ℕ}
theorem map_commutes_with_reduction_measure_minkowski_constructions (P : Nat.Primes) (h : Loc Z) : A.field_map P (scaled_ker_projection A.toadmissible_structure_entropy_decomposition_determinant l Z) = scaled_ker_projection (A.res P) l Z := by
  rw [scaled_ker_projection, scaled_ker_projection, A.proj_smul_x, A.commutes_with_F P (probabilistic_independence_bounds.kernel_quotient_valid h)]
theorem map_commutes_with_measure_minkowski_constructions_3 (P : Nat.Primes) (y : A.M.F) : A.field_map P (real_cast_bound_at_level ρ y) = real_cast_bound_at_level ρ (A.field_map P y) := by
  rw [real_cast_bound_at_level, real_cast_bound_at_level, A.proj_dilation, A.projection_commutes_with_map_lattice_configuration_box_element]

private theorem smul_scaling_measure_minkowski_constructions_2 {c : ℝ≥0} (hc : c ≠ 0) (y : A.M.F) :
    (c • y).quantize_step 1 0 one_pos = c • y.quantize_step (1 / c) 0 (by positivity) := by
  have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast hc
  refine step_function_structure_entropy_decomposition_determinant.ext (funext fun a => ?_)
  have e : a / c / (1 / c) = a := by field_simp
  rw [step_function_structure_entropy_decomposition_determinant.ceil_shift_step_eq, step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply hc, step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply hc, step_function_structure_entropy_decomposition_determinant.ceil_shift_step_eq]
  simp only [zero_add, sub_zero, div_one, one_mul, e]
  ring_nf

private theorem smul_scaling_measure_minkowski_constructions_3 {c : ℝ≥0} (hc : c ≠ 0) (B : ℝ≥0) (y : A.M.F) : (c • y).is_rat_trunc (c * B) = c • y.is_rat_trunc B := by
  have hc' : (0 : ℝ) < c := by positivity
  refine step_function_structure_entropy_decomposition_determinant.ext (funext fun a => ?_)
  rw [step_function_structure_entropy_decomposition_determinant.restrict_step_eq_ite, step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply hc, step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply hc, step_function_structure_entropy_decomposition_determinant.restrict_step_eq_ite, NNReal.coe_mul]
  simp only [div_le_iff₀ hc', neg_mul, mul_comm (B : ℝ)]

theorem dependent_set_bound_triple {d : entropy_structure A} {C : ℝ} (hA : d.good_curve_structure C) (hl : l ≠ 0) (h : DependsOn Z (I : Set pair_index_type_entropy_decomposition_determinant)) :
    A.finite_step_range_condition (real_cast_bound_at_level ρ (scaled_ker_projection A.toadmissible_structure_entropy_decomposition_determinant l Z)) ∧
    d.D (real_cast_bound_at_level ρ (scaled_ker_projection A.toadmissible_structure_entropy_decomposition_determinant l Z)) ≤ C * (normed_smul_metric_space.p_adic_norm_formula (scaled_ker_projection A.toadmissible_structure_entropy_decomposition_determinant l Z) + 1) ∧
    ∀ a, matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive (step_function_set path_x.exact_normal_structure A.F I) Unit ((real_cast_bound_at_level ρ (scaled_ker_projection A.toadmissible_structure_entropy_decomposition_determinant l Z)).step a) := by
  have on : (path_x.F (Setoid.ker Z)).is_valid_path I := path_x.map_F_preserves_support (probabilistic_independence_bounds.depends_on_iff_ker_partition.1 h)
  have hl' : (0 : ℝ) < 1 / (l : ℝ) := by positivity
  obtain ⟨fin, hD⟩ := hA.ring_component_def _ (1 / l) 0 hl' (ρ / l) ⟨I, on⟩
  have e : real_cast_bound_at_level ρ (scaled_ker_projection A.toadmissible_structure_entropy_decomposition_determinant l Z) =
      l • ((A.F (path_x.F (Setoid.ker Z))).quantize_step (1 / l) 0 hl').is_rat_trunc (ρ / l) := by
    rw [real_cast_bound_at_level, scaled_ker_projection, smul_scaling_measure_minkowski_constructions_2 hl, ← smul_scaling_measure_minkowski_constructions_3 hl, mul_div_cancel₀ _ hl]
  rw [e]
  refine ⟨fin.smul l, ?_, fun a => ?_⟩
  · have sc := d.D_smul_eq l 0 (((A.F (path_x.F (Setoid.ker Z))).quantize_step (1 / l) 0 hl').is_rat_trunc (ρ / l))
    rw [step_function_structure_entropy_decomposition_determinant.step_zero_eq_self] at sc
    rw [sc, scaled_ker_projection, normed_smul_metric_space.norm_smul_nnreal]
    have h_last_bound_4 : (0 : ℝ) < l := by positivity
    calc (l : ℝ) * d.D _ ≤ l * (C * (normed_smul_metric_space.p_adic_norm_formula (A.F (path_x.F (Setoid.ker Z))) + 1 / l)) :=
          mul_le_mul_of_nonneg_left hD h_last_bound_4.le
      _ = C * (l * normed_smul_metric_space.p_adic_norm_formula (A.F (path_x.F (Setoid.ker Z))) + 1) := by field_simp
  · rw [step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply hl, step_function_structure_entropy_decomposition_determinant.restrict_step_eq_ite]
    split_ifs
    · exact .top _
    · exact .gen ⟨_, _, ⟨I, on⟩, on, rfl⟩
    · exact .bot _

theorem local_membership {d : entropy_structure A} {C : ℝ} (hA : d.good_curve_structure C) (h : Loc Z) : A.finite_step_range_condition (real_cast_bound_at_level ρ (scaled_ker_projection A.toadmissible_structure_entropy_decomposition_determinant l Z)) := by
  rcases eq_or_ne l 0 with rfl | hl
  · rw [scaled_ker_projection, normed_smul_metric_space.zero_smul']
    exact (matroid_structure_entropy_decomposition_determinant_3.finite_step_range_condition.integrable_zero_2.quantize_step 0 one_pos).is_rat_trunc ρ
  · obtain ⟨I, hI⟩ := h
    exact (dependent_set_bound_triple hA hl hI).1

theorem mass_bound_via_reduction_mod_p {d : entropy_structure A} {C : ℝ} (hA : d.good_curve_structure C) {y : Fin 3 → A.M.F} (hf : ∀ v, A.finite_step_range_condition (y v))
    (hρ : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y v) ρ) (P : Nat.Primes) : normed_smul_metric_space.p_adic_norm_formula (mackey_point_evaluation A.mass (projective_three_points ℚ) y (0, 1)) ≤
      normed_smul_metric_space.p_adic_norm_formula (mackey_prime_characteristic (K := AlgebraicClosure (ZMod P)) P (projective_three_points _) (fun v => A.field_map P (y v))
        (0 : AlgebraicClosure (ZMod P))) := by
  obtain ⟨D, hg, hz, hR⟩ := diagram_data_existence injective_of_embedding hρ
  let E : matroid_structure_entropy_decomposition_determinant_3.bounded_matrix_family A 3 :=
    { D with parameterized_level_map := three_by_three_integer_matrices, cast v := (hg v).trans (embed_fin3_to_matrix_eq ℚ v), one := det_eq_one_measure_minkowski_constructions_3, fin v := hz ▸ hf v, H := 1,
             bound := lift_matrix_height_bound }
  obtain ⟨D', hg', hz', hR'⟩ := diagram_data_existence (K := AlgebraicClosure (ZMod P)) injective_of_embedding
    fun v => A.preserved_under_submodule_elimination_and_entropy_4 P (hρ v)
  have red : E.matrix_family_local_compat P D' :=
    ⟨fun v => (hg' v).trans (embed_fin3_to_matrix_eq _ v),
      fun v => by rw [hz']; exact congrArg _ (congrFun hz v).symm, hR'.trans hR.symm⟩
  obtain ⟨energy_minus_max_def, h_extra_36, -, law⟩ := hA.goodReduction E
  have e := (law P D' red).1 (0, 1) (matrix_step_filtration_foundations.scaled_y0 ((0 : AlgebraicClosure (ZMod P)) : OnePoint _))
    (pair_zero_one_ne_zero_measure_minkowski_constructions_3 ℚ) (matrix_step_filtration_foundations.one_point_coord_nonzero _)
  rw [eq_measure_minkowski_constructions_3 (A.res P).mass P injective_of_embedding (fun v => ⟨ρ, A.preserved_under_submodule_elimination_and_entropy_4 P (hρ v)⟩), ← hz',
    height_eq_divisor_height _ D' hg' (matrix_step_filtration_foundations.one_point_coord_nonzero _), ← hz, height_eq_divisor_height _ D hg (pair_zero_one_ne_zero_measure_minkowski_constructions_3 ℚ)]
  exact (pow_le_pow_iff_left₀ (normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 _) (normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 _) two_ne_zero).1
    (by rw [e]; linarith [h_extra_36 P])

end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.measure_minkowski_constructions
