module

public import Proofs.minkowski_frobenius_constructions
import Proofs.trilinear_energy_bounds
import Proofs.step_function_lipschitz_2
import Proofs.gaussian_moment_bounds_2
import Proofs.kernel_equivariance_local
import Proofs.step_function_transforms
import Proofs.orthogonal_pair_moments

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.measure_minkowski_constructions.gaussian_fourth_moment
export _root_.entropy_decomposition_determinant.measure_minkowski_constructions.gaussian_fourth_moment (gaussian_quantile_distance_bound)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.measure_minkowski_constructions.gaussian_fourth_moment
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.measure_minkowski_constructions
export _root_.entropy_decomposition_determinant.measure_minkowski_constructions (three_point_cocycle_distance_bound)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.measure_minkowski_constructions
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds (entropy_nonneg_of_random_variable dist_W_triangle_bound limit_component_identity norm_independent_of_basepoint_probabilistic_independence_bounds_3 inner_W_eq_H limit_satisfies_property)
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds (W_Z_is_gaussian)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.measure_minkowski_constructions
open _root_.entropy_decomposition_determinant _root_.entropy_decomposition_determinant.measure_minkowski_constructions
open normed_smul_metric_space

variable {K : Type} [Field K] [Infinite K] {M : finite_strict_complete_distance.{0} K} {k : ℕ} (hM : M.lift_sum_formula = 1)

private theorem one_point_cross_ratio_nonzero {a b : OnePoint K} (h : a ≠ b) :
    matrix_step_filtration_foundations.one_point_matrix_matrix_step_filtration_foundations a 0 0 * matrix_step_filtration_foundations.one_point_matrix_matrix_step_filtration_foundations b 0 1 ≠ matrix_step_filtration_foundations.one_point_matrix_matrix_step_filtration_foundations a 0 1 * matrix_step_filtration_foundations.one_point_matrix_matrix_step_filtration_foundations b 0 0 := by
  induction a using OnePoint.rec <;> induction b using OnePoint.rec
  all_goals first
    | exact absurd rfl h
    | (simp [matrix_step_filtration_foundations.one_point_matrix_matrix_step_filtration_foundations]; done)
    | (intro e; apply h; simp_all [matrix_step_filtration_foundations.one_point_matrix_matrix_step_filtration_foundations])

private def construct_diagram_data {N : Fin k → OnePoint K} (hN : Function.Injective N) {z : Fin k → M.F} {ρ : Fin k → ℕ}
    (hz : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (z v) (ρ v)) : matrix_step_filtration_foundations.matrix_step_function_data_structure M k where
  g v := matrix_step_filtration_foundations.one_point_matrix_matrix_step_filtration_foundations (N v)
  det v := by rw [matrix_step_filtration_foundations.one_point_matrix_det_one_matrix_step_filtration_foundations_3]; exact one_ne_zero
  reduced_matrix_construction _ _ h := one_point_cross_ratio_nonzero (hN.ne h)
  z := z
  R := ρ
  int := hz
private theorem one_point_injective_from_span (D : matrix_step_filtration_foundations.matrix_step_function_data_structure M k) {N : Fin k → OnePoint K}
    (hg : ∀ v, ∃ c : K, D.g v 0 = c • matrix_step_filtration_foundations.one_point_matrix_matrix_step_filtration_foundations (N v) 0) : Function.Injective N := by
  intro v w hvw
  by_contra kernel_nonzero
  obtain ⟨c, hc⟩ := hg v
  obtain ⟨d, hd⟩ := hg w
  have ev : ∀ j, D.g v 0 j = c * matrix_step_filtration_foundations.one_point_matrix_matrix_step_filtration_foundations (N v) 0 j := fun j => by
    simpa only [Pi.smul_apply, smul_eq_mul] using congrFun hc j
  have embed_torsion : ∀ j, D.g w 0 j = d * matrix_step_filtration_foundations.one_point_matrix_matrix_step_filtration_foundations (N v) 0 j := fun j => by
    simpa only [Pi.smul_apply, smul_eq_mul, hvw] using congrFun hd j
  apply D.reduced_matrix_construction kernel_nonzero
  rw [ev, ev, embed_torsion, embed_torsion]
  ring

theorem eq_dual_map (D : matrix_step_filtration_foundations.matrix_step_function_data_structure M k) (N : Fin k → OnePoint K) (hg : ∀ v, ∃ c : K, D.g v 0 = c • matrix_step_filtration_foundations.one_point_matrix_matrix_step_filtration_foundations (N v) 0)
    {s : K × K} (hs : s ≠ 0) : mackey_point_evaluation hM N D.z s = (D.h hM).box_sum_over_finite_set s := by
  have ex : ∃ E : matrix_step_filtration_foundations.matrix_step_function_data_structure M k, (∀ v, E.g v = matrix_step_filtration_foundations.one_point_matrix_matrix_step_filtration_foundations (N v)) ∧ E.z = D.z :=
    ⟨construct_diagram_data (one_point_injective_from_span D hg) D.int, fun _ => rfl, rfl⟩
  unfold mackey_point_evaluation
  rw [dite_cond_eq_true (eq_true ex)]
  obtain ⟨h_witt_in_filter, h_z_bounded⟩ := ex.choose_spec
  have key := matrix_step_filtration_foundations.shift_under_embedding ex.choose D (Function.Embedding.refl _) 0
    (fun v => by obtain ⟨c, hc⟩ := hg v; exact ⟨c, by rw [h_witt_in_filter v]; exact hc⟩)
    (fun v => by rw [h_z_bounded]; simp [step_function_structure_entropy_decomposition_determinant.step_zero_eq_self])
    (fun w hw => (hw ⟨w, rfl⟩).elim) s 1 one_ne_zero
  simpa [step_function_structure_entropy_decomposition_determinant.step_zero_eq_self] using key.symm

theorem diagram_data_existence {N : Fin k → OnePoint K} (hN : Function.Injective N) {z : Fin k → M.F} {ρ : Fin k → ℕ}
    (hz : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (z v) (ρ v)) : ∃ D : matrix_step_filtration_foundations.matrix_step_function_data_structure M k, (∀ v, D.g v = matrix_step_filtration_foundations.one_point_matrix_matrix_step_filtration_foundations (N v)) ∧ D.z = z ∧ D.R = ρ :=
  ⟨construct_diagram_data hN hz, fun _ => rfl, rfl, rfl⟩
private theorem eq_concrete_dual {N : Fin k → OnePoint K} (hN : Function.Injective N) {z : Fin k → M.F} {ρ : Fin k → ℕ}
    (hz : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (z v) (ρ v)) {s : K × K} (hs : s ≠ 0) : mackey_point_evaluation hM N z s = (construct_diagram_data hN hz).prime_power_vanishing.box_sum_over_finite_set s := by
  exact eq_dual_map hM (construct_diagram_data hN hz) N (fun _ => ⟨1, (one_smul K _).symm⟩) hs

private theorem zero_vectors_hom_zero (D : matrix_step_filtration_foundations.matrix_step_function_data_structure M k) (hz : ∀ v, D.z v = 0) {s : K × K} (hs : s ≠ 0) : D.prime_power_vanishing.box_sum_over_finite_set s = 0 := by
  let D₀ : matrix_step_filtration_foundations.matrix_step_function_data_structure M 0 := ⟨Fin.elim0, (·.elim0), (·.elim0), Fin.elim0, Fin.elim0, (·.elim0)⟩
  have drop := matrix_step_filtration_foundations.shift_under_embedding D₀ D Function.Embedding.ofIsEmpty 0 (·.elim0) (·.elim0) (fun v _ => hz v) s 1 one_ne_zero
  simpa [matrix_step_filtration_foundations.eval_at_pair_k0 D₀ s hs, step_function_structure_entropy_decomposition_determinant.step_zero_eq_self] using drop
theorem lipschitz_and_norm_bound_measure_minkowski_constructions_2 {N : Fin k → OnePoint K} (hN : Function.Injective N) {z z' : Fin k → M.F}
    (hz : ∀ v, ∃ ρ, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (z v) ρ) (hz' : ∀ v, ∃ ρ, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (z' v) ρ) {s : K × K} (hs : s ≠ 0) :
    dist (mackey_point_evaluation hM N z s) (mackey_point_evaluation hM N z' s) ≤ ∑ v, dist (z v) (z' v) ∧ normed_smul_metric_space.p_adic_norm_formula (mackey_point_evaluation hM N z s) ≤ ∑ v, normed_smul_metric_space.p_adic_norm_formula (z v) := by
  choose ρ hz using hz
  choose ρ' hz' using hz'
  rw [eq_concrete_dual hM hN hz hs, eq_concrete_dual hM hN hz' hs]
  constructor
  · exact matrix_step_filtration_foundations.eval_pairing_le_sum_of_distances (construct_diagram_data hN hz) (construct_diagram_data hN hz') rfl s hs
  · have key := matrix_step_filtration_foundations.eval_pairing_le_sum_of_distances (construct_diagram_data hN hz) (construct_diagram_data (M := M) hN fun _ => matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations.integrable_zero_2) rfl s hs
    rwa [zero_vectors_hom_zero (M := M) (construct_diagram_data hN fun _ => matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations.integrable_zero_2) (fun _ => rfl) hs] at key
theorem diagram_eval_norm_independent {N : Fin k → OnePoint K} (hN : Function.Injective N) {z : Fin k → M.F}
    (hz : ∀ v, ∃ ρ, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (z v) ρ) {s s' : K × K} (hs : s ≠ 0) (hs' : s' ≠ 0) :
    normed_smul_metric_space.p_adic_norm_formula (mackey_point_evaluation hM N z s) = normed_smul_metric_space.p_adic_norm_formula (mackey_point_evaluation hM N z s') := by
  choose ρ hz using hz
  rw [eq_concrete_dual hM hN hz hs, eq_concrete_dual hM hN hz hs', ← sq_eq_sq₀ (norm_nonneg_normed_cone_structure_3 _) (norm_nonneg_normed_cone_structure_3 _),
    step_function_structure_entropy_decomposition_determinant.second_moment_as_integral, step_function_structure_entropy_decomposition_determinant.second_moment_as_integral, matrix_step_filtration_foundations.step_function_structure_matrix_step_filtration_foundations.direction_well_defined _ hs hs']
theorem injective_of_embedding : Function.Injective (projective_three_points K) := fun v w h => by
  fin_cases v <;> fin_cases w <;> simp_all [projective_three_points]
theorem exists_rho_for_element (ρ : ℕ) (x : M.F) : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (real_cast_bound_at_level ρ x) ρ := by
  refine .integer_step_implies_bounded (fun a => ?_) (step_function_structure_entropy_decomposition_determinant.shift_preserves_orthogonal_pair_lattice_steps _ ρ)
  have low : ((⌈a⌉ : ℤ) : ℝ) ≤ -ρ ↔ a ≤ -ρ := by exact_mod_cast Int.ceil_le (z := -ρ)
  have high : ((⌈a⌉ : ℤ) : ℝ) ≤ ρ ↔ a ≤ ρ := by exact_mod_cast Int.ceil_le (z := ρ)
  simp only [real_cast_bound_at_level, step_function_structure_entropy_decomposition_determinant.restrict_step_eq_ite, NNReal.coe_natCast, low, high, step_function_structure_entropy_decomposition_determinant.ceil_shift_step_eq, sub_zero, div_one, Int.ceil_intCast]

open Classical in
private theorem finset_image_fin_three (N : Fin 3 → OnePoint K) : Finset.univ.image N = {N 0, N 1, N 2} := by
  ext v
  simp [Fin.exists_fin_succ, eq_comm]
open Classical in
private theorem sum_over_equals_indexed_sum {N : Fin k → OnePoint K} (hN : Function.Injective N) (f : OnePoint K → ℝ) :
    ∑ v ∈ Finset.univ.image N, f v = ∑ v, f (N v) := by
  exact Finset.sum_image fun _ _ _ _ h => hN h

variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
include hM
theorem eq_measure_minkowski_constructions_3 {N : Fin k → OnePoint K} (hN : Function.Injective N) {z : Fin k → M.F}
    (hz : ∀ v, ∃ ρ, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (z v) ρ) (s : OnePoint K) : mackey_prime_characteristic p N z s = mackey_point_evaluation hM N z (matrix_step_filtration_foundations.scaled_y0 s) := by
  classical
  choose ρ hz using hz
  have space_nonempty : matrix_step_filtration_foundations.scaled_y0 s ≠ 0 := by induction s using OnePoint.rec <;> simp [matrix_step_filtration_foundations.scaled_y0]
  have vanishing_of_matrix_power : ∀ v, (construct_diagram_data hN hz).linear_combination_of_evaluations v (matrix_step_filtration_foundations.scaled_y0 (N v)) = 0 := fun v => by
    show matrix_step_filtration_foundations.one_point_matrix_matrix_step_filtration_foundations (N v) 0 0 * (matrix_step_filtration_foundations.scaled_y0 (N v)).1 + matrix_step_filtration_foundations.one_point_matrix_matrix_step_filtration_foundations (N v) 0 1 * (matrix_step_filtration_foundations.scaled_y0 (N v)).2 = 0
    generalize N v = t
    induction t using OnePoint.rec <;> simp [matrix_step_filtration_foundations.one_point_matrix_matrix_step_filtration_foundations, matrix_step_filtration_foundations.scaled_y0]
  have H := matrix_step_filtration_foundations.matrix_step_function_data_structure.neg_at_zero (construct_diagram_data hN hz) (matrix_step_filtration_foundations.chain_threshold_structure.main_conclusion_under_induction K p) (Finset.univ.image N)
    (Function.extend N z 0) N (fun v => by simp) vanishing_of_matrix_power fun v => (hN.extend_apply z 0 v).symm
  have e := (probabilistic_independence_bounds.limit_satisfies_property p (Finset.univ.image N) (Function.extend N z 0)).limit_is_lipschitz H
  simp only [dist_self, Finset.sum_const_zero] at e
  rw [eq_concrete_dual hM hN hz space_nonempty, mackey_prime_characteristic, ← probabilistic_independence_bounds.limit_component_identity, dist_le_zero.1 e]
  simp only [matrix_step_filtration_foundations.step_function_structure_matrix_step_filtration_foundations.lattice_point_projection_formula, matrix_step_filtration_foundations.chain_threshold_structure.down_zero_is_id]

theorem lipschitz_and_norm_bound_measure_minkowski_constructions_3 {N : Fin k → OnePoint K} (hN : Function.Injective N) (z z' : Fin k → M.F) (s : OnePoint K) :
    dist (mackey_prime_characteristic p N z s) (mackey_prime_characteristic p N z' s) ≤ ∑ v, dist (z v) (z' v) ∧ normed_smul_metric_space.p_adic_norm_formula (mackey_prime_characteristic p N z s) ≤ ∑ v, normed_smul_metric_space.p_adic_norm_formula (z v) := by
  have dist_le : ∀ z z' : Fin k → M.F,
      dist (mackey_prime_characteristic p N z s) (mackey_prime_characteristic p N z' s) ≤ ∑ v, dist (z v) (z' v) := fun z z' => by
    classical
    have minimizer_stability := step_function_structure_entropy_decomposition_determinant.map_lipschitz_one (matrix_step_filtration_foundations.transfer_structure_embedding_tower_proportionality.ev (Λ := matrix_step_filtration_foundations.chain_threshold_structure.main_conclusion_under_induction K p) (M := M) s) (matrix_step_filtration_foundations.transfer_structure_embedding_tower_proportionality.elem_val_eq s)
      (matrix_step_filtration_foundations.transfer_structure_embedding_tower_proportionality.top_eval_is_top_complete_lattice_valuation_rank_3 s)
    have d := minimizer_stability.dist_le_mul (probabilistic_independence_bounds.omega_comap p (Finset.univ.image N) (Function.extend N z 0))
      (probabilistic_independence_bounds.omega_comap p (Finset.univ.image N) (Function.extend N z' 0))
    have H := (probabilistic_independence_bounds.limit_satisfies_property p (Finset.univ.image N) (Function.extend N z 0)).limit_is_lipschitz
      (probabilistic_independence_bounds.limit_satisfies_property p (Finset.univ.image N) (Function.extend N z' 0))
    rw [sum_over_equals_indexed_sum hN] at H
    simp only [hN.extend_apply] at H
    rw [NNReal.coe_one, one_mul] at d
    rw [mackey_prime_characteristic, mackey_prime_characteristic, ← probabilistic_independence_bounds.limit_component_identity, ← probabilistic_independence_bounds.limit_component_identity]
    exact d.trans H
  refine ⟨dist_le z z', ?_⟩
  have zero : mackey_prime_characteristic p N (fun _ => (0 : M.F)) s = 0 := by
    have space_nonempty : matrix_step_filtration_foundations.scaled_y0 s ≠ 0 := by induction s using OnePoint.rec <;> simp [matrix_step_filtration_foundations.scaled_y0]
    rw [eq_measure_minkowski_constructions_3 hM p hN (fun _ => ⟨0, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations.integrable_zero_2⟩) s,
      eq_concrete_dual hM hN (ρ := fun _ => 0) (fun _ => matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations.integrable_zero_2) space_nonempty]
    exact zero_vectors_hom_zero _ (fun _ => rfl) space_nonempty
  have := dist_le z fun _ => 0
  rwa [zero] at this

theorem weight_independent_of_point {N : Fin k → OnePoint K} (hN : Function.Injective N) (z : Fin k → M.F) (s s' : OnePoint K) :
    normed_smul_metric_space.p_adic_norm_formula (mackey_prime_characteristic p N z s) = normed_smul_metric_space.p_adic_norm_formula (mackey_prime_characteristic p N z s') := probabilistic_independence_bounds.norm_independent_of_basepoint_probabilistic_independence_bounds_3 p _ _ s s'
theorem triangle_inequality_fiber (x y z : M.F) : let h := mackey_prime_characteristic p (projective_three_points K) ![x, y, z] (0 : K)
    normed_smul_metric_space.p_adic_norm_formula h ^ 2 ≤ normed_smul_metric_space.fin_sum_inclusion x h + normed_smul_metric_space.fin_sum_inclusion (y ⊞₂ z) h := by
  rw [mackey_prime_characteristic, finset_image_fin_three]
  have inj := injective_of_embedding (K := K)
  have main := three_point_cocycle_distance_bound p hM (projective_three_points K 0) (projective_three_points K 1) (projective_three_points K 2) (inj.ne (by decide)) (inj.ne (by decide))
    (inj.ne (by decide)) (Function.extend (projective_three_points K) ![x, y, z] 0)
  simp only [inj.extend_apply] at main
  exact main
omit hM in
theorem equivariant_map_commutes_with_smul_measure_minkowski_constructions (W : admissible_structure_entropy_decomposition_determinant K) (g : exists_renaming_subgroup) {N : Fin k → OnePoint K} (hN : Function.Injective N)
    (z : Fin k → W.M.F) (s : OnePoint K) : g • mackey_prime_characteristic p N z s = mackey_prime_characteristic p N (fun v => g • z v) s := by
  classical
  refine (probabilistic_independence_bounds.commorphism_preserves_weighted_sum p _ _ s (W.act.hom g) (W.log_bound_invariant g Unit)).symm.trans (probabilistic_independence_bounds.sum_congr_probabilistic_independence_bounds p _ _ _ s fun v boolean_component_weight => ?_)
  obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 boolean_component_weight
  simp only [hN.extend_apply]; rfl

omit hM [Infinite K] [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable (W : admissible_structure_entropy_decomposition_determinant K) {Γ Δ : Type}
theorem weight_squared_formula_measure_minkowski_constructions (l : ℝ≥0) {Z : saturation_set → Γ} (h : Loc Z) : normed_smul_metric_space.p_adic_norm_formula (scaled_ker_projection W l Z) ^ 2 = l ^ 2 * probabilistic_independence_bounds.H Z := by
  rw [← probabilistic_independence_bounds.norm_sq_W_eq_H (W := W) h, ← mul_pow, ← norm_smul_nnreal]
  rfl
theorem inner_product_formula_measure_minkowski_constructions (l l' : ℝ≥0) {Z : saturation_set → Γ} {Z' : saturation_set → Δ} (h : Loc Z) (h' : probabilistic_independence_bounds.measurable_wrt Z' Z) :
    normed_smul_metric_space.fin_sum_inclusion (scaled_ker_projection W l Z) (scaled_ker_projection W l' Z') = l * l' * probabilistic_independence_bounds.H Z' := by
  rw [← probabilistic_independence_bounds.inner_W_eq_H (W := W) h h', ← bracket_group_invariant]
  rfl
theorem dist_scaled_configurations_bound (l : ℝ≥0) {Z : saturation_set → Γ} {Z' : saturation_set → Δ} (h : Loc Z) (h' : Loc Z') : dist (scaled_ker_projection W l Z) (scaled_ker_projection W l Z') ≤
    l * (√(probabilistic_independence_bounds.H (probabilistic_independence_bounds.pair_height_add Z Z') - probabilistic_independence_bounds.H Z') + √(probabilistic_independence_bounds.H (probabilistic_independence_bounds.pair_height_add Z Z') - probabilistic_independence_bounds.H Z)) :=
  (normed_smul_metric_space.dist_smul_nnreal l _ _).trans_le (mul_le_mul_of_nonneg_left (probabilistic_independence_bounds.dist_W_triangle_bound h h') l.coe_nonneg)
theorem equiv_pair_smul_commute (g : exists_renaming_subgroup) (l : ℝ≥0) {Z : saturation_set → Γ} (h : Loc Z) : g • scaled_ker_projection W l Z = scaled_ker_projection W l (loc_action g Z) :=
  (W.action_commutes_with_smul g l _).trans (congrArg (l • ·) (probabilistic_independence_bounds.W_equivariance g h))
private theorem distribution_is_gaussian (l : ℝ≥0) {Z : saturation_set → Γ} (h : Loc Z) :
    (scaled_ker_projection W l Z).measure_m_equals_opaque_constant = (ProbabilityTheory.gaussianReal 0 1).map fun z => l * √(probabilistic_independence_bounds.H Z) * z := by
  have law : (W.F (path_x.F (Setoid.ker Z))).measure_m_equals_opaque_constant = _ := probabilistic_independence_bounds.W_Z_is_gaussian h
  rw [scaled_ker_projection, step_function_structure_entropy_decomposition_determinant.scalar_mul_orthogonal_pair_lattice_steps, law, ProbabilityTheory.gaussianReal_map_const_mul,
    ProbabilityTheory.gaussianReal_map_const_mul, mul_zero, mul_zero]
  congr 1
  ext
  simp [mul_pow, Real.sq_sqrt (probabilistic_independence_bounds.entropy_nonneg_of_random_variable Z), probabilistic_independence_bounds.entropy_nonneg_of_random_variable Z]
theorem dist_to_approximation_bound_measure_minkowski_constructions_3 (l : ℝ≥0) {Z : saturation_set → Γ} (h : Loc Z) {ρ : ℕ} (hρ : 0 < ρ) :
    dist (scaled_ker_projection W l Z) (real_cast_bound_at_level ρ (scaled_ker_projection W l Z)) ≤ 2 + 2 * (l ^ 2 * probabilistic_independence_bounds.H Z) / ρ := by
  have tail := gaussian_fourth_moment.gaussian_quantile_distance_bound (distribution_is_gaussian W l h) (ρ := ρ) (Nat.cast_pos.2 hρ)
  have round := step_function_structure_entropy_decomposition_determinant.approx_point_within_delta (θ := 0) one_pos (scaled_ker_projection W l Z)
  have clip := (step_function_structure_entropy_decomposition_determinant.clamp_operator_lipschitz (ρ : ℝ≥0)).dist_le_mul (scaled_ker_projection W l Z) ((scaled_ker_projection W l Z).quantize_step 1 0 one_pos)
  rw [mul_pow, Real.sq_sqrt (probabilistic_independence_bounds.entropy_nonneg_of_random_variable Z), NNReal.coe_natCast] at tail
  rw [show entropy_decomposition_determinant.lift_sum_formula (W.M.Sub Unit) = 1 from W.mass, Real.sqrt_one] at round
  rw [NNReal.coe_one, one_mul] at clip
  refine (dist_triangle _ ((scaled_ker_projection W l Z).is_rat_trunc ρ) _).trans ?_
  unfold real_cast_bound_at_level; linarith [clip.trans round]

end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.measure_minkowski_constructions
