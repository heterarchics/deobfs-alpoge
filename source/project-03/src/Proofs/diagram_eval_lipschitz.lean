module

public import Proofs.minkowski_frobenius_defs
import Proofs.energy_interpolation_inequality
import Proofs.evaluation_lipschitz_scaling
import Proofs.gaussian_fourth_power
import Proofs.setoid_kernel_refinement
import Proofs.step_filtration_morphism
import Proofs.measure_valuation_moments

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions
open normed_smul_metric_space

variable {K : Type} [Field K] [Infinite K] {M : finite_strict_complete_distance.{0} K} {k : ℕ} (hM : M.top_val = 1)
set_option linter.unusedSectionVars false

private theorem one_point_det_nonzero_measure_minkowski_constructions {a b : OnePoint K} (h : a ≠ b) :
    matrix_step_filtration_foundations.one_point_to_matrix_matrix_step_filtration_foundations a 0 0 * matrix_step_filtration_foundations.one_point_to_matrix_matrix_step_filtration_foundations b 0 1 ≠ matrix_step_filtration_foundations.one_point_to_matrix_matrix_step_filtration_foundations a 0 1 * matrix_step_filtration_foundations.one_point_to_matrix_matrix_step_filtration_foundations b 0 0 := by
  cases a <;> cases b <;> simp_all [matrix_step_filtration_foundations.one_point_to_matrix_matrix_step_filtration_foundations, eq_comm]
private def mk_configured_data {N : Fin k → OnePoint K} (hN : Function.Injective N) {z : Fin k → M.F} {ρ : Fin k → ℕ}
    (hz : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (z v) (ρ v)) : matrix_step_filtration_foundations.matrix_step_function_data_structure M k where
  g v := matrix_step_filtration_foundations.one_point_to_matrix_matrix_step_filtration_foundations (N v)
  det v := by rw [matrix_step_filtration_foundations.one_point_matrix_det_one_matrix_step_filtration_foundations_2]; exact one_ne_zero
  reduced_matrix_construction _ _ h := one_point_det_nonzero_measure_minkowski_constructions (hN.ne h)
  z := z
  R := ρ
  int := hz
private theorem b_is_injective (D : matrix_step_filtration_foundations.matrix_step_function_data_structure M k) {N : Fin k → OnePoint K}
    (hg : ∀ v, ∃ c : K, D.g v 0 = c • matrix_step_filtration_foundations.one_point_to_matrix_matrix_step_filtration_foundations (N v) 0) : Function.Injective N := fun v w e => by
  by_contra hvw
  obtain ⟨c, hc⟩ := hg v
  obtain ⟨c', hc'⟩ := hg w
  refine D.reduced_matrix_construction hvw ?_
  simp only [hc, hc', e, Pi.smul_apply, smul_eq_mul]
  ring

set_option linter.unusedVariables false in
theorem diagram_eval_eq_hom (D : matrix_step_filtration_foundations.matrix_step_function_data_structure M k) (N : Fin k → OnePoint K) (hg : ∀ v, ∃ c : K, D.g v 0 = c • matrix_step_filtration_foundations.one_point_to_matrix_matrix_step_filtration_foundations (N v) 0)
    {s : K × K} (hs : s ≠ 0) : mackey_point_evaluation hM N D.z s = (D.h hM).ef s := by
  have ex : ∃ D' : matrix_step_filtration_foundations.matrix_step_function_data_structure M k, (∀ v, D'.g v = matrix_step_filtration_foundations.one_point_to_matrix_matrix_step_filtration_foundations (N v)) ∧ D'.z = D.z :=
    ⟨mk_configured_data (b_is_injective D hg) D.int, fun _ => rfl, rfl⟩
  have T_r_determine_point := matrix_step_filtration_foundations.scaling_under_embedding_shift ex.choose D (.refl _) 0 (fun v => (ex.choose_spec.1 v).symm ▸ hg v)
    (fun v => by simp [ex.choose_spec.2, step_function_structure_entropy_decomposition_determinant.shift_zero_eq_id_orthogonal_pair_lattice_steps]) (by simp) s 1 one_ne_zero
  rw [mackey_point_evaluation, dite_eq_left ex]
  simpa [step_function_structure_entropy_decomposition_determinant.shift_zero_eq_id_orthogonal_pair_lattice_steps] using T_r_determine_point.symm
theorem diagram_data_existence {N : Fin k → OnePoint K} (hN : Function.Injective N) {z : Fin k → M.F} {ρ : Fin k → ℕ}
    (hz : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (z v) (ρ v)) : ∃ D : matrix_step_filtration_foundations.matrix_step_function_data_structure M k, (∀ v, D.g v = matrix_step_filtration_foundations.one_point_to_matrix_matrix_step_filtration_foundations (N v)) ∧ D.z = z ∧ D.R = ρ :=
  ⟨mk_configured_data hN hz, fun _ => rfl, rfl, rfl⟩
private theorem diagram_eval_eq_constructed {N : Fin k → OnePoint K} (hN : Function.Injective N) {z : Fin k → M.F} {ρ : Fin k → ℕ}
    (hz : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (z v) (ρ v)) {s : K × K} (hs : s ≠ 0) : mackey_point_evaluation hM N z s = (mk_configured_data hN hz).mk_step_function_data.ef s :=
  diagram_eval_eq_hom hM (mk_configured_data hN hz) N (fun _ => ⟨1, (one_smul _ _).symm⟩) hs
private theorem zero_vectors_hom_zero (D : matrix_step_filtration_foundations.matrix_step_function_data_structure M k) (hz : ∀ v, D.z v = 0) {s : K × K} (hs : s ≠ 0) : D.mk_step_function_data.ef s = 0 := by
  let D₀ : matrix_step_filtration_foundations.matrix_step_function_data_structure M 0 := ⟨Fin.elim0, (·.elim0), (·.elim0), Fin.elim0, Fin.elim0, (·.elim0)⟩
  have drop := matrix_step_filtration_foundations.scaling_under_embedding_shift D₀ D Function.Embedding.ofIsEmpty 0 (·.elim0) (·.elim0) (fun v _ => hz v) s 1 one_ne_zero
  simpa [matrix_step_filtration_foundations.eval_is_zero_dim0 D₀ s hs, step_function_structure_entropy_decomposition_determinant.shift_zero_eq_id_orthogonal_pair_lattice_steps] using drop
theorem diagram_eval_lipschitz_bound {N : Fin k → OnePoint K} (hN : Function.Injective N) {z z' : Fin k → M.F}
    (hz : ∀ v, ∃ ρ, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (z v) ρ) (hz' : ∀ v, ∃ ρ, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (z' v) ρ) {s : K × K} (hs : s ≠ 0) :
    dist (mackey_point_evaluation hM N z s) (mackey_point_evaluation hM N z' s) ≤ ∑ v, dist (z v) (z' v) ∧ normed_smul_metric_space.norm_from_origin (mackey_point_evaluation hM N z s) ≤ ∑ v, normed_smul_metric_space.norm_from_origin (z v) := by
  choose ρ hz using hz
  choose ρ' hz' using hz'
  rw [diagram_eval_eq_constructed hM hN hz hs, diagram_eval_eq_constructed hM hN hz' hs]
  refine ⟨matrix_step_filtration_foundations.eval_distance_le_sum_of_distances (mk_configured_data hN hz) (mk_configured_data hN hz') rfl s hs, ?_⟩
  have := matrix_step_filtration_foundations.eval_distance_le_sum_of_distances (mk_configured_data hN hz) (mk_configured_data hN fun _ => matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations.zero_2) rfl s hs
  rwa [zero_vectors_hom_zero (mk_configured_data hN fun _ => matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations.zero_2) (fun _ => rfl) hs] at this
theorem diagram_eval_norm_independent {N : Fin k → OnePoint K} (hN : Function.Injective N) {z : Fin k → M.F}
    (hz : ∀ v, ∃ ρ, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (z v) ρ) {s s' : K × K} (hs : s ≠ 0) (hs' : s' ≠ 0) :
    normed_smul_metric_space.norm_from_origin (mackey_point_evaluation hM N z s) = normed_smul_metric_space.norm_from_origin (mackey_point_evaluation hM N z s') := by
  choose ρ hz using hz
  rw [diagram_eval_eq_constructed hM hN hz hs, diagram_eval_eq_constructed hM hN hz hs', ← sq_eq_sq₀ (norm_nonneg_normed_cone_structure_2 _) (norm_nonneg_normed_cone_structure_2 _),
    step_function_structure_entropy_decomposition_determinant.second_moment_eq_integral_sq, step_function_structure_entropy_decomposition_determinant.second_moment_eq_integral_sq, matrix_step_filtration_foundations.step_function_structure_matrix_step_filtration_foundations.normalize_well_defined _ hs hs']
theorem injective_of_embedding : Function.Injective (projective_three_points K) := fun v w h => by
  fin_cases v <;> fin_cases w <;> simp_all [projective_three_points]
theorem exists_rho_for_element (ρ : ℕ) (x : M.F) : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (frobenius_power_apply ρ x) ρ := by
  refine .step_constant_implies_bounded (fun a => ?_) (step_function_structure_entropy_decomposition_determinant.truncation_has_bounded_support _ ρ)
  have low : ((⌈a⌉ : ℤ) : ℝ) ≤ -ρ ↔ a ≤ -ρ := by exact_mod_cast Int.ceil_le (z := -ρ)
  have high : ((⌈a⌉ : ℤ) : ℝ) ≤ ρ ↔ a ≤ ρ := by exact_mod_cast Int.ceil_le (z := ρ)
  simp only [frobenius_power_apply, step_function_structure_entropy_decomposition_determinant.restrict_step_eq_ite, NNReal.coe_natCast, low, high, step_function_structure_entropy_decomposition_determinant.ceil_shift_step_eq, sub_zero, div_one, Int.ceil_intCast]

open Classical in
private theorem finset_image_fin_three (N : Fin 3 → OnePoint K) : Finset.univ.image N = {N 0, N 1, N 2} := by
  ext v
  simp [Fin.exists_fin_succ, eq_comm]
open Classical in
private theorem sum_constant_over_one_points {N : Fin k → OnePoint K} (hN : Function.Injective N) (f : OnePoint K → ℝ) :
    ∑ v ∈ Finset.univ.image N, f v = ∑ v, f (N v) := Finset.sum_image hN.injOn

variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
include hM
theorem eq_measure_minkowski_constructions_2 {N : Fin k → OnePoint K} (hN : Function.Injective N) {z : Fin k → M.F}
    (hz : ∀ v, ∃ ρ, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (z v) ρ) (s : OnePoint K) : mackey_prime_characteristic p N z s = mackey_point_evaluation hM N z (matrix_step_filtration_foundations.scaled_base_point s) := by
  choose ρ hz using hz
  rw [diagram_eval_eq_constructed hM hN hz (matrix_step_filtration_foundations.pair_s_one_ne_zero s)]
  refine probabilistic_independence_bounds.eq_of_divisor_data_no_bound p _ _ s _ N (by simp) (fun v => ?_) fun v => (hN.extend_apply z 0 v).symm
  change matrix_step_filtration_foundations.one_point_to_matrix_matrix_step_filtration_foundations (N v) 0 0 * (matrix_step_filtration_foundations.scaled_base_point (N v)).1 + matrix_step_filtration_foundations.one_point_to_matrix_matrix_step_filtration_foundations (N v) 0 1 * (matrix_step_filtration_foundations.scaled_base_point (N v)).2 = 0
  cases N v <;> simp [matrix_step_filtration_foundations.one_point_to_matrix_matrix_step_filtration_foundations, matrix_step_filtration_foundations.scaled_base_point]
theorem dist_and_weight_bound {N : Fin k → OnePoint K} (hN : Function.Injective N) (z z' : Fin k → M.F) (s : OnePoint K) :
    dist (mackey_prime_characteristic p N z s) (mackey_prime_characteristic p N z' s) ≤ ∑ v, dist (z v) (z' v) ∧ normed_smul_metric_space.norm_from_origin (mackey_prime_characteristic p N z s) ≤ ∑ v, normed_smul_metric_space.norm_from_origin (z v) :=
  ⟨(probabilistic_independence_bounds.dist_agg_le_sum_dist p _ _ _ s).trans_eq (by simp only [sum_constant_over_one_points hN, hN.extend_apply]),
    (probabilistic_independence_bounds.norm_agg_le_sum_norm p _ _ s).trans_eq (by simp only [sum_constant_over_one_points hN, hN.extend_apply])⟩
set_option linter.unusedVariables false in
theorem weight_independent_of_point {N : Fin k → OnePoint K} (hN : Function.Injective N) (z : Fin k → M.F) (s s' : OnePoint K) :
    normed_smul_metric_space.norm_from_origin (mackey_prime_characteristic p N z s) = normed_smul_metric_space.norm_from_origin (mackey_prime_characteristic p N z s') := probabilistic_independence_bounds.norm_independent_of_basepoint_probabilistic_independence_bounds_2 p _ _ s s'
theorem triangle_inequality_let (x y z : M.F) : let h := mackey_prime_characteristic p (projective_three_points K) ![x, y, z] (0 : K)
    normed_smul_metric_space.norm_from_origin h ^ 2 ≤ normed_smul_metric_space.inner_product_form x h + normed_smul_metric_space.inner_product_form (y ⊞₂ z) h := by
  have inj := injective_of_embedding (K := K)
  have main := lagrange_norm_inequality p hM (projective_three_points K 0) (projective_three_points K 1) (projective_three_points K 2) (inj.ne (by decide)) (inj.ne (by decide))
    (inj.ne (by decide)) (Function.extend (projective_three_points K) ![x, y, z] 0)
  simp only [inj.extend_apply] at main
  rw [mackey_prime_characteristic, finset_image_fin_three]
  exact main
omit hM in
theorem scalar_mul_commutes_measure_minkowski_constructions_2 (W : admissible_structure_entropy_decomposition_determinant K) (g : exists_renaming_subgroup) {N : Fin k → OnePoint K} (hN : Function.Injective N)
    (z : Fin k → W.M.F) (s : OnePoint K) : g • mackey_prime_characteristic p N z s = mackey_prime_characteristic p N (fun v => g • z v) s := by
  classical
  refine (probabilistic_independence_bounds.agg_commutes_with_hom p _ _ s (W.act.hom g) (W.log_bound_invariant g Unit)).symm.trans (probabilistic_independence_bounds.congr_valuation_probabilistic_independence_bounds p _ _ _ s fun v boolean_component_weight => ?_)
  obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 boolean_component_weight
  rw [hN.extend_apply, hN.extend_apply]
  rfl

omit hM [Infinite K] [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable (W : admissible_structure_entropy_decomposition_determinant K) {Γ Δ : Type}
theorem weight_squared_formula_measure_minkowski_constructions (l : ℝ≥0) {Z : product_finite_type → Γ} (h : Loc Z) : normed_smul_metric_space.norm_from_origin (approximation_step_frobenius_approximation_convergence W l Z) ^ 2 = l ^ 2 * probabilistic_independence_bounds.H Z := by
  rw [← probabilistic_independence_bounds.gaussian_variance_eq_entropy (W := W) h, ← mul_pow, ← norm_smul_normed_cone_structure]
  rfl
theorem inner_product_formula_measure_minkowski_constructions (l l' : ℝ≥0) {Z : product_finite_type → Γ} {Z' : product_finite_type → Δ} (h : Loc Z) (h' : probabilistic_independence_bounds.measurable_wrt Z' Z) :
    normed_smul_metric_space.inner_product_form (approximation_step_frobenius_approximation_convergence W l Z) (approximation_step_frobenius_approximation_convergence W l' Z') = l * l' * probabilistic_independence_bounds.H Z' := by
  rw [← probabilistic_independence_bounds.cross_inner_product_eq_entropy_sub (W := W) h h', ← smul_distance_invariant]
  rfl
theorem dist_scaled_configurations_bound (l : ℝ≥0) {Z : product_finite_type → Γ} {Z' : product_finite_type → Δ} (h : Loc Z) (h' : Loc Z') : dist (approximation_step_frobenius_approximation_convergence W l Z) (approximation_step_frobenius_approximation_convergence W l Z') ≤
    l * (√(probabilistic_independence_bounds.H (probabilistic_independence_bounds.computable_pair_computable_function_closure_5_2 Z Z') - probabilistic_independence_bounds.H Z') + √(probabilistic_independence_bounds.H (probabilistic_independence_bounds.computable_pair_computable_function_closure_5_2 Z Z') - probabilistic_independence_bounds.H Z)) :=
  (normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure l _ _).trans_le (mul_le_mul_of_nonneg_left (probabilistic_independence_bounds.dist_bound_via_join_entropy h h') l.coe_nonneg)
theorem approximation_step_scaled_identity (g : exists_renaming_subgroup) (l : ℝ≥0) {Z : product_finite_type → Γ} (h : Loc Z) : g • approximation_step_frobenius_approximation_convergence W l Z = approximation_step_frobenius_approximation_convergence W l (loc_rename g Z) :=
  (W.action_commutes_with_smul g l _).trans (congrArg (l • ·) (probabilistic_independence_bounds.group_action_on g h))
private theorem distribution_is_gaussian (l : ℝ≥0) {Z : product_finite_type → Γ} (h : Loc Z) :
    (approximation_step_frobenius_approximation_convergence W l Z).C_measure_equals = (ProbabilityTheory.gaussianReal 0 1).map fun z => l * √(probabilistic_independence_bounds.H Z) * z := by
  have law : (W.F (path_x.F (Setoid.ker Z))).C_measure_equals = _ := probabilistic_independence_bounds.gaussian_measure_is_gaussian_real h
  rw [approximation_step_frobenius_approximation_convergence, step_function_structure_entropy_decomposition_determinant.scalar_mul_val_map, law, ProbabilityTheory.gaussianReal_map_const_mul,
    ProbabilityTheory.gaussianReal_map_const_mul, mul_zero, mul_zero]
  congr 1
  ext
  simp [mul_pow, Real.sq_sqrt (probabilistic_independence_bounds.entropy_nonnegativity_finite_probability_entropy Z), probabilistic_independence_bounds.entropy_nonnegativity_finite_probability_entropy Z]
theorem dist_to_approximation_bound_measure_minkowski_constructions_2 (l : ℝ≥0) {Z : product_finite_type → Γ} (h : Loc Z) {ρ : ℕ} (hρ : 0 < ρ) :
    dist (approximation_step_frobenius_approximation_convergence W l Z) (frobenius_power_apply ρ (approximation_step_frobenius_approximation_convergence W l Z)) ≤ 2 + 2 * (l ^ 2 * probabilistic_independence_bounds.H Z) / ρ := by
  have tail := gaussian_fourth_moment.gaussian_approximation_error (distribution_is_gaussian W l h) (ρ := ρ) (Nat.cast_pos.2 hρ)
  have round := step_function_structure_entropy_decomposition_determinant.floor_shift_dist_bound (θ := 0) one_pos (approximation_step_frobenius_approximation_convergence W l Z)
  have clip := (step_function_structure_entropy_decomposition_determinant.clamp_operator_lipschitz (ρ : ℝ≥0)).dist_le_mul (approximation_step_frobenius_approximation_convergence W l Z) ((approximation_step_frobenius_approximation_convergence W l Z).quantize_step 1 0 one_pos)
  rw [mul_pow, Real.sq_sqrt (probabilistic_independence_bounds.entropy_nonnegativity_finite_probability_entropy Z), NNReal.coe_natCast] at tail
  rw [show entropy_decomposition_determinant.top_val (W.M.Sub Unit) = 1 from W.mass, Real.sqrt_one] at round
  rw [NNReal.coe_one, one_mul] at clip
  exact (dist_triangle _ ((approximation_step_frobenius_approximation_convergence W l Z).truncate_step ρ) _).trans ((add_le_add tail (clip.trans round)).trans (by linarith))

end entropy_decomposition_determinant.measure_minkowski_constructions
