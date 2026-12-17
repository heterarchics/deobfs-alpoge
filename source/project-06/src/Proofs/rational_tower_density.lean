module

public import Proofs.ball_radius_norm_bounds
public import Proofs.empty_module_12
import Proofs.orthogonal_invariant_preservation
import Proofs.orthogonal_pair_projection
import Proofs.telescoping_integral_bounds

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space

variable {A : adelic_structure}

abbrev good_curve_structure (d : entropy_structure A) (C : ℝ) : Prop := d.good_curve_structure C

structure IsRat (d : entropy_structure A) (y : A.M.F) (R B : ℝ) : Prop where
  fin : A.finite_step_range_condition y
  mean : y.step_mean = 0
  range : step_function_bounded_support_probabilistic_independence_bounds y R
  ht : d.D y ≤ B

theorem tower_is_dense (A : adelic_structure) : A.toadmissible_structure_entropy_decomposition_determinant.IsDense :=
  ⟨fun ι _ => Set.eq_univ_of_forall (A.dense ι), 2, by norm_num, by norm_num⟩
instance : A.toadmissible_structure_entropy_decomposition_determinant.IsDense := tower_is_dense A

theorem sub_unit_measure_eq_one (A : adelic_structure) : top_val (A.M.Sub Unit) = 1 := A.mass
theorem projection_commutes_with_smul_probabilistic_independence_bounds_2 (P) (g : equiv_relabeling_as_monodromy_matrix) (y : A.M.F) : A.fiber_map_x P (g • y) = g • A.fiber_map_x P y := adelic_structure.equivariant_under_to P g y
theorem map_preserves_lattice_configuration_box_element_3 (P) (y : A.M.F) : (A.fiber_map_x P y).step_mean = y.step_mean ∧ poly_resultant (A.fiber_map_x P y) = poly_resultant y :=
  ⟨adelic_structure.map_preserves_lattice_configuration_box_element_3 P y, adelic_structure.map_preserves_lattice_configuration_box_element_4 P y⟩
theorem map_is_lipschitz_one_lattice_configuration_box_element (P) (y z : A.M.F) : dist (A.fiber_map_x P y) (A.fiber_map_x P z) ≤ dist y z := by
  simpa using (adelic_structure.map_is_lipschitz_one_lattice_configuration_box_element P).dist_le_mul y z
theorem projection_preserves_range_and_boundedness (P) {y : A.M.F} {δ R : ℝ} :
    (step_function_bounded_support_probabilistic_independence_bounds y R → step_function_bounded_support_probabilistic_independence_bounds (A.fiber_map_x P y) R) ∧ (step_function_periodic_bounded y δ R → step_function_periodic_bounded (A.fiber_map_x P y) δ R) :=
  order_embedding_preserves_conditions _ (A.preserves_lattice_configuration_box_element P) (A.top_is_top_lattice_configuration_box_element P)
theorem projection_of_limit_equals_limit_of_restriction (P) {Γ : Type} {Z : product_finite_type → Γ} (h : Loc Z) : A.fiber_map_x P (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant Z) = kernel_quotient_path_construction (A.res P) Z :=
  A.res_map_compatibility P (kernel_F_is_valid_point h)
theorem projection_of_finite_sum_equals_finite_sum_of_restriction (P) (I : Finset pair_index_type_entropy_decomposition_determinant) : A.fiber_map_x P (indexed_module_construction A.toadmissible_structure_entropy_decomposition_determinant I) = indexed_module_construction (A.res P) I :=
  A.res_map_compatibility P (top_level_finset_satisfies_property I)
theorem finitely_supported_implies_exists_index {y : A.M.F} (h : A.finite_step_range_condition y) : ∃ I, renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 I y :=
  h.implies_exists.imp fun I hI => step_in_subobject_implies_condition fun t => finite_strict_complete_distance.generated_submodule_in_closure_matroid_filtration_valuation_2 (hI I subset_rfl t)
theorem mean_zero_implies {y : A.M.F} (h : y.step_mean = 0) : is_nonpositive_on_special_set y := zero_norm_implies_norm_one A.prod h

variable {d : entropy_structure A} {C : ℝ}
private theorem scaling_preserves_dimension (y : A.M.F) (c : ℝ) : d.D (y.is_unit_translation c) = d.D y := by simpa using d.D_smul_scaling 1 c y
namespace IsRat
variable {y : A.M.F} {R B : ℝ}
theorem mono (h : IsRat d y R B) {R' B' : ℝ} (hR : R ≤ R') (hB : B ≤ B') : IsRat d y R' B' :=
  ⟨h.fin, h.mean, h.range.mono hR, h.ht.trans hB⟩
set_option linter.unusedVariables false
theorem zero_2 (hA : good_curve_structure d C) : IsRat d 0 0 0 :=
  ⟨.zero_2, step_function_structure_entropy_decomposition_determinant.mass_zero, ⟨step_function_structure_entropy_decomposition_determinant.const_step_eq_top_le (by simp), fun _ => step_function_structure_entropy_decomposition_determinant.const_step_eq_bot_gt⟩, d.D_zero.le⟩
theorem g (hA : good_curve_structure d C) (h : IsRat d y R B) (g : equiv_relabeling_as_monodromy_matrix) : IsRat d (g • y) R B :=
  ⟨h.fin.map_scalar_mult g, (group_action_preserves_moments g y).2.trans h.mean, (group_action_preserves_conditions (δ := 0) g).1 h.range, (d.degree_invariant_under_torsor g h.fin).trans_le h.ht⟩
theorem smul (hA : good_curve_structure d C) (h : IsRat d y R B) (c : ℝ≥0) : IsRat d (c • y) (c * R) (c * B) :=
  ⟨h.fin.smul c, by rw [step_function_structure_entropy_decomposition_determinant.mass_smul, h.mean, mul_zero], h.range.smul c, by
    rw [← scaling_preserves_dimension _ 0, d.D_smul_scaling]
    exact mul_le_mul_of_nonneg_left h.ht c.2⟩
theorem shift_by_neg_mean (hA : good_curve_structure d C) (h : A.finite_step_range_condition y) (hR : step_function_bounded_support_probabilistic_independence_bounds y R) : IsRat d y.shift_by_neg_mean (R + |y.step_mean|) (d.D y) :=
  ⟨h.is_unit_translation _, step_function_structure_entropy_decomposition_determinant.vanishes_orthogonal_pair_lattice_steps (sub_unit_measure_eq_one A) y, abs_neg y.step_mean ▸ hR.is_unit_translation _, (scaling_preserves_dimension y _).le⟩
theorem is_unit_dilation (hA : good_curve_structure d C) (h : IsRat d y R B) (a : ℝ≥0) :
    IsRat d (y.is_unit_dilation a).shift_by_neg_mean (a + |(y.is_unit_dilation a).step_mean|) B :=
  (shift_by_neg_mean hA (h.fin.is_unit_dilation a) (ball_of_z a y)).mono le_rfl ((d.distance_nonnegative_scaling_bound h.fin a).trans h.ht)
theorem is_unit_modulation (hA : good_curve_structure d C) (h : IsRat d y R B) {δ R' : ℝ} (hδ : 0 < δ) (hR : R + 2 * δ ≤ R') :
    ∃ w, A.finite_step_range_condition w ∧ step_function_periodic_bounded w δ R' ∧ d.D w ≤ B ∧ dist w y ≤ 2 * δ ∧ |w.step_mean| ≤ 2 * δ := by
  obtain ⟨θ, ⟨lattice_height_bound, θ₁⟩, hD⟩ := d.extend_metric_to_depth_n h.fin hδ
  have step : ∀ a, ((y.is_unit_modulation δ θ hδ).is_unit_translation (-θ)).step a = y.step (θ + δ * ⌈a / δ⌉) := fun a => by simp
  have of_target : dist ((y.is_unit_modulation δ θ hδ).is_unit_translation (-θ)) y ≤ 2 * δ := by
    have shift := step_function_structure_entropy_decomposition_determinant.dist_translate_eq_abs_orthogonal_pair_lattice_steps_2 (sub_unit_measure_eq_one A) (y.is_unit_modulation δ θ hδ) (-θ)
    have round := step_function_structure_entropy_decomposition_determinant.floor_shift_dist_bound (θ := θ) hδ y
    rw [sub_unit_measure_eq_one A, Real.sqrt_one, mul_one, dist_comm] at round
    rw [abs_neg, abs_of_nonneg lattice_height_bound] at shift
    linarith [dist_triangle ((y.is_unit_modulation δ θ hδ).is_unit_translation (-θ)) (y.is_unit_modulation δ θ hδ) y]
  refine ⟨_, (h.fin.is_unit_modulation θ hδ).is_unit_translation _, ⟨fun a => ?_, ?_, fun a ha => ?_⟩, ?_, of_target,
    (proj_distance_le_distance (sub_unit_measure_eq_one A) _ h.mean).2.trans of_target⟩
  · rw [step, step, mul_div_cancel_left₀ _ hδ.ne', Int.ceil_intCast]
  · have := mul_lt_mul_of_pos_left (Int.ceil_lt_add_one (-R' / δ)) hδ
    rw [mul_add, mul_div_cancel₀ _ hδ.ne'] at this
    exact top_le_iff.1 (h.range.1.ge.trans ((y.anti (by linarith)).trans (step _).ge))
  · have := mul_le_mul_of_nonneg_left (Int.le_ceil (a / δ)) hδ.le
    rw [mul_div_cancel₀ _ hδ.ne'] at this
    exact (step a).trans (h.range.2 _ (by linarith))
  · exact (scaling_preserves_dimension _ _).trans_le (hD.trans h.ht)
end IsRat
set_option linter.unusedVariables false in
theorem step_decomposition_sum (hA : good_curve_structure d C) {z : A.M.F} (h : A.finite_step_range_condition z) {ϑ : ℝ} (h_threshold_pos : 0 < ϑ) {r : ℕ} (hz : step_function_periodic_bounded z ϑ (r * ϑ)) :
    (∀ a, A.finite_step_range_condition (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (z.step a))) ∧
    ϑ * ∑ v : Fin (2 * r), d.D (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (z.step (((v : ℕ) + 1 - r) * ϑ))) = d.D z := by
  refine ⟨fun a => .is_unit_of_is_unit_submodule (h.2 a), ?_⟩
  rw [entropy_structure.D, step_function_is_staircase.integral_discretization h_threshold_pos hz d.deg d.degree_bot_eq_zero_height_and_prime_bounds_2 d.degree_top_eq_zero_height_and_prime_bounds_2 le_rfl, ← mul_neg, ← Finset.sum_neg_distrib]
  simp only [d.D_of_lifted_sub]
  refine congrArg _ (Finset.sum_bij (fun v _ => (v : ℕ) + 1 - (r : ℤ)) (fun v _ => ?_) (fun v _ w _ e => ?_)
    (fun i hi => ?_) fun v _ => by push_cast; rfl)
  · rw [Finset.mem_Ioc]
    omega
  · exact Fin.ext (by omega)
  · rw [Finset.mem_Ioc] at hi
    exact ⟨⟨(i + r - 1).toNat, by omega⟩, Finset.mem_univ _, by simp only; omega⟩

theorem is_rat_pair_approximation (hA : good_curve_structure d C) {y z : A.M.F} {R R' B B' δ S : ℝ} (hy : IsRat d y R B) (hz : IsRat d z R' B')
    (hδ : 0 < δ) (hR : R + 2 * δ ≤ S) (hR' : R' + 2 * δ ≤ S) : ∃ (y' z' : A.M.F) (f : Nat.Primes → ℝ),
      dist y' y ≤ 2 * δ ∧ dist z' z ≤ 2 * δ ∧ A.finite_step_range_condition (y' ⊞₂ z') ∧ step_function_bounded_support_probabilistic_independence_bounds (y' ⊞₂ z') (R + R' + 4 * δ) ∧
      d.D (y' ⊞₂ z') ≤ B + B' + C * S * (2 * S / δ) ∧ (∀ P, 0 ≤ f P) ∧
      (∀ T : Finset Nat.Primes, ∑ P ∈ T, f P * Real.log (P : ℕ) ≤ B + B' + C * S * (2 * S / δ)) ∧
      ∀ P, dist (A.fiber_map_x P (y' ⊞₂ z')) (A.fiber_map_x P y' ⊞₂ A.fiber_map_x P z') ^ 2 ≤ 8 * S * f P ∧
        dist y' z' ^ 2 ≤ dist (A.fiber_map_x P y') (A.fiber_map_x P z') ^ 2 + 8 * S * f P := by
  obtain ⟨y', successor_x, my, dyadic_divisibility, ny, -⟩ := hy.is_unit_modulation hA hδ le_rfl
  obtain ⟨z', cubic_polynomial_log_height_main_inequality, substitution_preserves_property, h_structure, nz, -⟩ := hz.is_unit_modulation hA hδ le_rfl
  have measurable_p_y : step_function_is_staircase y' δ S := ⟨my.1, my.2.mono hR⟩
  have alg_hom_composition_identity : step_function_is_staircase z' δ S := ⟨substitution_preserves_property.1, substitution_preserves_property.2.mono hR'⟩
  have hS : δ ≤ S := by linarith [hy.range.ball_radius_nonneg_probabilistic_independence_bounds_2 (sub_unit_measure_eq_one A)]
  have h_regulator_bound : 0 ≤ S := hδ.le.trans hS
  have box := hA.box y' z' δ S hδ hS successor_x cubic_polynomial_log_height_main_inequality measurable_p_y alg_hom_composition_identity
  have log : C * S * Real.log (2 * S / δ) ≤ C * S * (2 * S / δ) :=
    mul_le_mul_of_nonneg_left (Real.log_le_self (by positivity)) (mul_nonneg hA.nonneg h_regulator_bound)
  have part : ∀ T : Finset Nat.Primes, ∑ P ∈ T, A.mod_index P y' z' * Real.log (P : ℕ) + d.D (y' ⊞₂ z') ≤
      B + B' + C * S * (2 * S / δ) := fun T => by
    have := (d.summable_log_times hδ successor_x cubic_polynomial_log_height_main_inequality measurable_p_y alg_hom_composition_identity).sum_le_tsum T fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) (adelic_structure.nonneg_three_step_matrix_construction_2 ℓ y' z')
    simp only [entropy_structure.joint_deficiency] at box
    simp only [mul_comm (A.mod_index _ y' z')]
    linarith
  refine ⟨y', z', fun P => A.mod_index P y' z', ny, nz, successor_x.box cubic_polynomial_log_height_main_inequality, (my.2.box substitution_preserves_property.2).mono (by linarith),
    by simpa using part ∅, fun P => adelic_structure.nonneg_three_step_matrix_construction_2 P y' z',
    fun T => by linarith [part T, d.depth_nonnegative (successor_x.box cubic_polynomial_log_height_main_inequality)], fun P => ?_⟩
  obtain ⟨gp, prod⟩ := d.approximation_error_bound_height_and_prime_bounds hδ successor_x cubic_polynomial_log_height_main_inequality measurable_p_y alg_hom_composition_identity P
  refine ⟨gp, ?_⟩
  rw [dist_sq_formula_geodesic_square_embedding, dist_sq_formula_geodesic_square_embedding, adelic_structure.map_preserves_lattice_configuration_box_element_4, adelic_structure.map_preserves_lattice_configuration_box_element_4]
  linarith

end entropy_decomposition_determinant.probabilistic_independence_bounds
