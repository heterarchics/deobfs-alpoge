module

public import Proofs.convolution_shift_compat
import Proofs.measurable_independence
import Proofs.finite_moment_bound

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.shift_invariant_data
open normed_smul_metric_space renaming_stabilizer_and_projections
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ} {η l : ℝ}

theorem convex_comb_distance_identity (x y : reduction_structure_residue_map_module_structure W n) {α : ℝ} (hα : 0 ≤ α) (E : product_finite_type → ZMod (p ^ n)) :
    metric_convex_combination α (x E) (y E) = matrix_patch x y α.toNNReal E := by
  lift α to ℝ≥0 using hα
  rw [metric_convex_combination, matrix_patch, Real.toNNReal_coe]
  rfl
theorem scale_one_gives_second (x y : reduction_structure_residue_map_module_structure W n) : matrix_patch x y 1 = y := funext fun E => by simp [matrix_patch]

theorem geodesic_point_bound {E : product_finite_type → ZMod (p ^ n)} (hE : proper_analytic_action_data E) : ∃ E' : product_finite_type → ZMod (p ^ n), proper_analytic_action_data (computable_pair_computable_function_closure_5_2 E E') :=
  let ⟨E', u, ind⟩ := integer_module_rank_bound (ZMod (p ^ n)) hE.1
  ⟨E', indep_pair_iff_probabilistic_independence_bounds_2.2 ⟨hE, u, ind.symm⟩⟩

variable [W.IsDense] {D : dense_data_structure W}
theorem zero_is_in_set_D (D : dense_data_structure W) (hp : 3 ≤ p) : moment_bound_double_factorial (0 : W.M.F) := by
  obtain ⟨E, -, -, hE, -⟩ := exists_disjoint_surjective_is (Empty → ZMod p) ∅
  simpa [box_finset_sum] using D.lift_output_integrality hp (E := fun α ω => E ω α) hE (fun _ => 0) fun α => α.elim

theorem pythagorean_norm_identity {x y : reduction_structure_residue_map_module_structure W n} (hx : eqv_and_measurable_structure x) (hy : Eqv y) {E₁ E₂ : product_finite_type → ZMod (p ^ n)} (hE : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 E₁ E₂))
    (s : ℤ) : hermitian_norm (x (linear_form_shift E₁ E₂ s) ⊞₂ y E₂) ^ 2 = hermitian_norm (x E₁) ^ 2 + hermitian_norm (y E₂) ^ 2 := by
  obtain ⟨u₁, sum_problem_instance_parameters, ind⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 (combined_seq_pair_property hE s)
  rw [norm_add_sq_2, inner_prod_independent_families ind (hx.phi_satisfies_property _ u₁) (hx.eqv.holds_operator_norm_indicator_properties u₁) (hy.holds_operator_norm_indicator_properties sum_problem_instance_parameters),
    equiv_map_constant_on hx.eqv u₁ (indep_pair_iff_probabilistic_independence_bounds_2.1 hE).1, mul_zero, add_zero]

variable (T : algebraic_cocycle_data D n η l) {j : ℕ}

theorem T_G_in_set (hp : 3 ≤ p) (hj : j ≤ n) {E : product_finite_type → ZMod (p ^ n)} (hE : proper_analytic_action_data E) : moment_bound_double_factorial (T.G j E) := by
  obtain _ | j := j
  · exact T.S_G_at_zero_is_zero E ▸ zero_is_in_set_D D hp
  · obtain ⟨E', h_k_exists_2⟩ := geodesic_point_bound hE
    exact scale_one_gives_second (T.G j) (T.G (j + 1)) ▸ (T.lift_output_integrality j hj 1 le_rfl E E' h_k_exists_2).1

variable (hj : j < n)
include hj

omit [W.IsDense] in
theorem convex_comb_T_G_bounds (h : sieve_parameter_conditions p η l) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) {E : product_finite_type → ZMod (p ^ n)} (hE : proper_analytic_action_data E) :
    moment_bound_double_factorial (metric_convex_combination α (T.G j E) (T.G (j + 1) E)) ∧ hermitian_norm (metric_convex_combination α (T.G j E) (T.G (j + 1) E)) ^ 2 ≤ (j + 1) * eval_option_pl_u η ∧
      dist (metric_convex_combination α (T.G j E) (T.G (j + 1) E)) (T.G (j + 1) E) ^ 2 = (1 - α) ^ 2 * eval_option_pl_u η := by
  have le : α.toNNReal ≤ 1 := Real.toNNReal_le_one.2 hα.2
  have w₀ : 0 ≤ eval_option_pl_u η := by linarith [h.le_eta.1, h.eta_pos]
  obtain ⟨E', h_k_exists_2⟩ := geodesic_point_bound hE
  have self := T.lift_interpolation_inner_product j hj _ le _ le E hE
  have top := T.lift_interpolation_inner_product j hj _ le 1 le_rfl E hE
  rw [dist_self_eq_norm_sq, Real.coe_toNNReal _ hα.1] at self
  rw [scale_one_gives_second, Real.coe_toNNReal _ hα.1, NNReal.coe_one] at top
  rw [convex_comb_distance_identity _ _ hα.1, dist_sq_formula_geodesic_square_embedding, self, top, (T.S_G_dense_approximation_value (j + 1) hj E hE).2]
  refine ⟨(T.lift_output_integrality j hj _ le E E' h_k_exists_2).1, mul_le_mul_of_nonneg_right ?_ w₀, ?_⟩
  · nlinarith [hα.1, hα.2]
  · push_cast
    ring

variable {E₁ E₂ : product_finite_type → ZMod (p ^ n)} (hE : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 E₁ E₂))
include hE

omit [W.IsDense] in
theorem truncated_statement_p7 (hp : 7 ≤ p) {r : reduction_structure_residue_map_module_structure W n} (hr : r = T.f j ∨ r = T.G (j + 1)) :
    let x := fun v : Fin 3 => l.toNNReal • r (linear_form_shift E₁ E₂ (degree_triple v)) ⊞₂ l.toNNReal • T.G j E₂
    let u := morphism_evaluation_at_points p (fun v => (degree_triple v : ℤ)) x 6
    is_nonpositive_on_special_set u ∧ step_indicator_diff_orthogonal_pair_lattice_steps W (epsilon_bound_probabilistic_independence_bounds η l) u = T.q j (linear_form_shift E₁ E₂ 6) ⊞₂ epsilon_bound_v2 η l • T.G j E₂ ∧
    ∀ {Δ : Type} (Z : product_finite_type → Δ) (y : Fin 3 → W.M.F), Indep (computable_pair_computable_function_closure_5_2 E₁ E₂) Z → (∀ v, stabilizer_of_fixed_point Z (y v)) →
      morphism_evaluation_at_points p (fun v => (degree_triple v : ℤ)) (fun v => x v ⊞₂ y v) 6 = u ⊞₂ morphism_evaluation_at_points p (fun v => (degree_triple v : ℤ)) y 6 := by
  intro x u
  have shift : convolution_shift_compatibility_convolution_shift_and_tower_norm_bounds r (T.G j) := by
    rcases hr with rfl | rfl
    exacts [T.lifted_G_additive_shift j hj, T.shifted_proper_analytic j hj]
  have label : ∀ v, approximation_step_frobenius_approximation_convergence (reduction_structure_residue_map_module_structure.mul l.toNNReal r) (reduction_structure_residue_map_module_structure.mul l.toNNReal (T.G j)) E₁ E₂ (pair_index_to_nat p (degree_triple v)) = x v := fun v =>
    (shift.smul l.toNNReal).eval_add_shift_formula hE _
  have base_case_implies_step : pair_index_to_nat p 6 = (6 : ZMod p) := by simp [pair_index_to_nat]
  obtain ⟨split, phi_satisfies_property, cut⟩ := T.lift_sum_decomposition j hj r hr E₁ E₂ hE
  have hu := sum_eval_eq_integral_eval label 6
  refine ⟨?_, ?_, fun Z y morphism_evaluation_at_points hy => ?_⟩
  · rwa [← image_finset_eq_univ, ← base_case_implies_step, ← hu] at phi_satisfies_property
  · rwa [← image_finset_eq_univ, ← base_case_implies_step, ← hu, convolution_shift_compatibility_convolution_shift_and_tower_norm_bounds.eval_add_shift_formula (T.cocycle_action j hj) hE] at cut
  · have ext := (pair_index_injective (injective_nat_to_zmod_p hp)).extend_apply y fun _ => 0
    rw [sum_eval_eq_integral_eval (w := fun v => _ ⊞₂ _) fun v => congrArg₂ (· ⊞₂ ·) (label v) (ext v), sum_eval_eq_integral_eval ext]
    refine (split Z _ _ _ morphism_evaluation_at_points fun v ratio_le_sum_cross => ?_).trans (congrArg (· ⊞₂ _) hu.symm)
    obtain ⟨i, rfl⟩ : ∃ i, pair_index_to_nat p (degree_triple i) = v := by simpa [sl3_generators] using ratio_le_sum_cross
    exact (ext i).symm ▸ hy i

variable {k : ℕ} {c : Fin k → ℤ} (hk : 3 ≤ k) (hc : Function.Injective fun i => (c i : ZMod p))
include hk hc

theorem truncated_statement_alpha_bound (h : sieve_parameter_conditions p η l) {α : ℝ} (hα : 2 * Real.exp (eval_option_pl_u η) / k ≤ α) (hα₁ : α ≤ 1) (s : ℤ) :
    let x := fun v : Fin k =>
      epsilon_bound_lo η l • (metric_convex_combination α (T.G j (linear_form_shift E₁ E₂ (c v))) (T.G (j + 1) (linear_form_shift E₁ E₂ (c v))) ⊞₂ T.G j E₂)
    (∀ v, (k * hermitian_norm (x v)) ^ 2 - hermitian_norm (morphism_evaluation_at_points p c x s) ^ 2 ≤ 2 * k * lo η l * (hi_embedding η l - lo η l)) ∧
    dist (((k : ℝ≥0) * epsilon_bound_lo η l)⁻¹ • morphism_evaluation_at_points p c x s)
      (metric_convex_combination (α - 1 / k) (T.G j (linear_form_shift E₁ E₂ s)) (T.G (j + 1) (linear_form_shift E₁ E₂ s)) ⊞₂
        metric_convex_combination (1 / k) (T.G j E₂) (T.G (j + 1) E₂)) ≤ η * √(2 * eval_option_pl_u η) / k := by
  intro x
  have k₃ : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have k₀ : (0 : ℝ) < k := by linarith
  have h_lo_nonneg : 0 ≤ lo η l := mul_nonneg (by linarith [h.sum_type_cardinality_bound]) (by linarith [h.eta_lt_quarter])
  have lo_le_hi : lo η l ≤ hi_embedding η l := by rw [lo, hi_embedding]; nlinarith [h.eta_pos, h.sum_type_cardinality_bound]
  have inv : 1 / k ≤ α := by
    refine le_trans (div_le_div_of_nonneg_right ?_ k₀.le) hα
    linarith [Real.one_le_exp (show 0 ≤ eval_option_pl_u η by linarith [h.le_eta.1, h.eta_pos])]
  have inv₀ : (0 : ℝ) ≤ 1 / k := by positivity
  lift α to ℝ≥0 using inv₀.trans inv
  have le : α ≤ 1 := by exact_mod_cast hα₁
  have coe_inv : (1 / k : ℝ) = ((k : ℝ≥0)⁻¹ : ℝ≥0) := by simp
  have inv' : (k : ℝ≥0)⁻¹ ≤ α := by rwa [coe_inv, NNReal.coe_le_coe] at inv
  obtain ⟨Z_equiv, -, -⟩ := T.lift_interpolation_properties j hj α le
  have low := T.S_G_is j hj.le
  have label : ∀ t, approximation_step_frobenius_approximation_convergence (matrix_patch (T.G j) (T.G (j + 1)) α) (T.G j) E₁ E₂ (pair_index_to_nat p t) =
      matrix_patch (T.G j) (T.G (j + 1)) α (linear_form_shift E₁ E₂ t) ⊞₂ T.G j E₂ := convolution_shift_compatibility_convolution_shift_and_tower_norm_bounds.eval_add_shift_formula (T.lift_interpolation_congruence j hj α le) hE
  have hx : ∀ v, x v = epsilon_bound_lo η l • (matrix_patch (T.G j) (T.G (j + 1)) α (linear_form_shift E₁ E₂ (c v)) ⊞₂ T.G j E₂) := fun v => by
    simp only [x, convex_comb_distance_identity _ _ α.coe_nonneg, Real.toNNReal_coe]
  obtain ⟨norm, -, of_target⟩ := T.lift_sum_approximation_bound j hj α le (sl3_generators p c) E₁ E₂ (pair_index_to_nat p s) hE
    (by rw [three_point_set_card hc, mul_comm (k : ℝ)]; exact (div_le_iff₀ k₀).1 hα)
  rw [← sum_eval_eq_integral_eval (z := x) fun v => by rw [hx, label]; rfl, three_point_set_card hc] at norm of_target
  refine ⟨fun v => ?_, ?_⟩
  · have equiv_centers : hermitian_norm (x v) ^ 2 = hermitian_norm ((lo η l).toNNReal •
        approximation_step_frobenius_approximation_convergence (matrix_patch (T.G j) (T.G (j + 1)) α) (T.G j) E₁ E₂ (pair_index_to_nat p s)) ^ 2 := by
      rw [hx, label, gauss_valuation_smul, gauss_valuation_smul, mul_pow, mul_pow, pythagorean_norm_identity Z_equiv low.eqv hE, pythagorean_norm_identity Z_equiv low.eqv hE, epsilon_bound_lo]
    have distance_p1X_2L : 0 ≤ 2 * k * lo η l * (hi_embedding η l - lo η l) := by have := sub_nonneg.2 lo_le_hi; positivity
    rw [mul_pow, equiv_centers, norm]
    nlinarith [mul_le_mul_of_nonneg_left hα₁ distance_p1X_2L, pow_le_pow_left₀ h_lo_nonneg lo_le_hi 2]
  · obtain ⟨h_lift_interp, -, -⟩ := T.lift_interpolation_properties j hj (α - (k : ℝ≥0)⁻¹) (tsub_le_self.trans le)
    obtain ⟨h_lift_interpolation, -, above⟩ := T.lift_interpolation_properties j hj (k : ℝ≥0)⁻¹ (inv'.trans le)
    have shift := convolution_shift_compatibility_convolution_shift_and_tower_norm_bounds.trans (T.lift_interpolation_congruence j hj _ (tsub_le_self.trans le)) h_lift_interp.eqv low h_lift_interpolation.eqv above
    rw [shift.eval_add_shift_formula hE] at of_target
    rwa [coe_inv, ← NNReal.coe_sub inv', convex_comb_distance_identity _ _ (NNReal.coe_nonneg _), convex_comb_distance_identity _ _ (NNReal.coe_nonneg _),
      Real.toNNReal_coe, Real.toNNReal_coe]

omit [W.IsDense] in
theorem distance_approximation_bound_convolution_shift_and_tower_norm_bounds (s : ℤ) : dist (morphism_evaluation_at_points p c (fun v => T.q j (linear_form_shift E₁ E₂ (c v)) ⊞₂ epsilon_bound_v2 η l • T.G j E₂) s)
    ((k : ℝ≥0) • (T.q j (linear_form_shift E₁ E₂ s) ⊞₂ epsilon_bound_v2 η l • T.G j E₂)) ≤ 7 * l * √(eval_option_pl_u η) := by
  have label := convolution_shift_compatibility_convolution_shift_and_tower_norm_bounds.eval_add_shift_formula (y := reduction_structure_residue_map_module_structure.mul (lattice_structure η l) (T.G j)) (T.cocycle_action j hj) hE
  have of_target := T.lift_sum_phi_distance_bound j hj (sl3_generators p c) E₁ E₂ (pair_index_to_nat p s) hE ((three_point_set_card hc).symm ▸ hk)
  dsimp only at of_target
  rwa [← sum_eval_eq_integral_eval fun v => label (c v), three_point_set_card hc, label] at of_target

end entropy_decomposition_determinant.probabilistic_independence_bounds.shift_invariant_data
