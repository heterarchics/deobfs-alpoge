module
public import Proofs.lift_construction_approximation
public import Proofs.schanuel_growth_parameters
public import Proofs.rational_approximation_bound
public import Proofs.approximation_lift_bound

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.Lift
variable [bounded_height_framework.schanuel_constants_2.growth_parameters]
open normed_smul_metric_space
section Shadow
variable {q q' : ℕ} (B : Box q q') (h : 2 ≤ q) (h' : 2 ≤ q')
include h h'
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense]
end Shadow
theorem _root_.bounded_height_framework.schanuel_constants_2.sc_bound_by_lambda {s : Sc} (h : 0 ≤ s.lam) : (epsilon_bound_probabilistic_independence_bounds (bounded_height_framework.schanuel_constants_2.inv_sq s) s.lam : ℝ) ≤ 2 * s.lam := by
  have : 0 ≤ (bounded_height_framework.schanuel_constants_2.inv_sq s) := sq_nonneg _
  rw [epsilon_bound_probabilistic_independence_bounds, Real.coe_toNNReal']
  exact max_le (by nlinarith) (by positivity)
variable {A : adelic_structure} {d : entropy_structure A} {C : ℝ} {C₀ : ℕ}
theorem _root_.bounded_height_framework.schanuel_constants_2.approximation_existence_with_distance_control (hA : good_curve_structure d C) (h₀ : 10 ≤ C₀) (c : ℕ)
    [bounded_height_framework.schanuel_constants_2.bounded_by_m (C : ℝ)] (h_shift_bound : 6 * c + 27 ≤ bounded_height_framework.schanuel_constants_2.growth_parameters.be) : ∃ C' : ℕ, C' = 6 * c + 27 ∧ (∀ᶠ s : Sc in bounded_height_framework.schanuel_constants_2.good_filter,
    ∀ (y : Fin 3 → A.M.F) (R D : ℝ) (I : Finset pair_index_type_entropy_decomposition_determinant) (θ : ℝ≥0), (∀ v, IsRat d (y v) R D) → R ≤ s.lam ^ c →
    D ≤ s.J → H (coordinate_projection_probabilistic_independence_bounds I) ≤ (bounded_height_framework.schanuel_constants_2.scale_param s) ^ 2 → θ ≤ 2 * s.lam →
    ∃ w, IsRat d w (3 * R + 2 * s.lam * (bounded_height_framework.schanuel_constants_2.scale_param s) ^ 2 + 16) (3 * D + s.lam ^ C') ∧
      norm_from_origin w ≤ ∑ v, norm_from_origin (y v) + 2 * s.lam * √(H (coordinate_projection_probabilistic_independence_bounds I)) + 8 ∧
      almost_every_def (s.sc_inv_lam_pow_c c) fun p : divisibility_constraints_full C₀ s.J => ∀ yb : Fin 3 → (A.res p.1).M.F,
        dist (A.fiber_map_x p.1 w) (morphism_evaluation_at_points (K := AlgebraicClosure (ZMod p.1)) p.1 (fun v => (degree_triple v : ℤ)) yb 6 ⊞₂
          θ • indexed_module_construction (A.res p.1) I) ≤ ∑ v, dist (A.fiber_map_x p.1 (y v)) (yb v) + 15) := by
  obtain ⟨C₁, normalized_approx, specific_diophantine_tuple_instance⟩ := bounded_height_framework.schanuel_constants_2.lift_rational_approximation_bound hA h₀ (c + 3) (bounded_height_framework.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega))
  obtain ⟨C₂, h_m, neg⟩ := bounded_height_framework.schanuel_constants_2.rational_approx_finset hA (c + 3) (bounded_height_framework.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega))
  obtain ⟨C₃, h_c3, box⟩ := bounded_height_framework.schanuel_constants_2.sum_rational_approximation hA h₀ (c + 3) (bounded_height_framework.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega))
  set m := C₁ + C₂ + C₃ + 1
  refine ⟨m + 1, by omega, ?_⟩
  filter_upwards [specific_diophantine_tuple_instance,
    neg,
    box,
    bounded_height_framework.schanuel_constants_2.eventually_c_le_lam 18 (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num)),
    bounded_height_framework.schanuel_constants_2.lam_dominates_poly_in_t 1 2 (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num)) (bounded_height_framework.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega)),
    bounded_height_framework.schanuel_constants_2.J_dominates_poly_in_lam 2 m (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num)) (bounded_height_framework.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega)),
    bounded_height_framework.schanuel_constants_2.eventually_c_le_J 2 (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num)),
    bounded_height_framework.schanuel_constants_2.c_lam_pow_b_w_succ_le_w 2 1 (c + 1) (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num)),
    bounded_height_framework.schanuel_constants_2.c_lam_pow_b_w_succ_le_w 2 0 c (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num)),
    bounded_height_framework.schanuel_constants_2.seqs_positive_antitone] with s specific_diophantine_tuple_instance neg box hl drop_prefix_x hm left_kernel_of_one_minus_eps mul_decay_bound mul_decay_le ⟨_, _, pos, anti⟩ y R D I θ hy hR hD hI hθ
  clear h_shift_bound normalized_approx h_m h_c3
  have h1 : 1 ≤ s.lam := by linarith
  have power_2 : ∀ {a b : ℕ}, a ≤ b → s.lam ^ a ≤ s.lam ^ b := pow_le_pow_right₀ h1
  have sc_inv_lam_pow_le_one : ∀ a, s.sc_inv_lam_pow_c a ≤ 1 := fun a => by simpa [Sc.sc_inv_lam_pow_c] using anti (Nat.zero_le a)
  have step : ∀ a, 18 * s.lam ^ a ≤ s.lam ^ (a + 1) := fun a => by
    rw [pow_succ, mul_comm]
    gcongr
  have option_product_coproduct_index : 4 * s.J ≤ s.J ^ 3 := by nlinarith [mul_le_mul left_kernel_of_one_minus_eps left_kernel_of_one_minus_eps (by norm_num) (by linarith)]
  obtain ⟨h, rat, h_rat_bound, step_conclusion⟩ := specific_diophantine_tuple_instance y R D hy (hR.trans (power_2 (by omega))) hD
  obtain ⟨n₀, h_n_bound, dist_bound_exact⟩ := neg I hI
  have h_is_rat : IsRat d (θ • n₀) (2 * s.lam * (bounded_height_framework.schanuel_constants_2.scale_param s) ^ 2) (2 * s.lam ^ m) := by
    refine (h_n_bound.smul hA θ).mono (by gcongr) ?_
    calc θ * s.lam ^ C₂ ≤ 2 * s.lam * s.lam ^ C₂ := by gcongr
      _ = 2 * s.lam ^ (C₂ + 1) := by ring
      _ ≤ 2 * s.lam ^ m := by gcongr; omega
  have h_dist_le_one_2 : dist (θ • n₀) (θ • indexed_module_construction A.toadmissible_structure_entropy_decomposition_determinant I) ≤ 1 := by
    rw [normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure]
    rw [pow_one] at mul_decay_bound
    exact le_trans (by gcongr) (mul_decay_bound.trans (sc_inv_lam_pow_le_one _))
  have pm : s.lam ^ C₁ ≤ s.lam ^ m ∧ s.lam ^ C₃ ≤ s.lam ^ m ∧ 0 ≤ s.lam ^ m :=
    ⟨power_2 (by omega), power_2 (by omega), by positivity⟩
  obtain ⟨w, term_uahgio, h_box_bound, h_fourth_component_9⟩ := box h (θ • n₀) _ _ _ _ rat h_is_rat
    (by linarith [step c, power_2 (show c + 1 ≤ c + 3 by omega), one_le_pow₀ (n := c) h1])
    (by nlinarith [step 2, power_2 (show 2 + 1 ≤ c + 3 by omega)]) (by linarith) (by linarith)
  refine ⟨w, term_uahgio.mono (by linarith) (by linarith [step m]), ?_, (step_conclusion.and_2_x h_fourth_component_9).mono ?_ fun p ⟨h₁, h₂⟩ yb => ?_⟩
  · have valuation_neg_valuation_nonarchimedean_properties : norm_from_origin (indexed_module_construction A.toadmissible_structure_entropy_decomposition_determinant I) = √(H (coordinate_projection_probabilistic_independence_bounds I)) := by
      rw [← (finite_set_construction_property_and_height (W := A.toadmissible_structure_entropy_decomposition_determinant) I).2, Real.sqrt_sq (norm_nonneg_normed_cone_structure_2 _)]
    have h_norm_bound_12 : norm_from_origin (θ • indexed_module_construction A.toadmissible_structure_entropy_decomposition_determinant I) ≤ 2 * s.lam * √(H (coordinate_projection_probabilistic_independence_bounds I)) := by
      rw [norm_smul_normed_cone_structure, valuation_neg_valuation_nonarchimedean_properties]
      gcongr
    have := shift_isometry h (θ • n₀) 0 0
    rw [infop_zero_right] at this
    unfold norm_from_origin at h_rat_bound h_norm_bound_12 ⊢
    linarith [dist_triangle w (h ⊞₂ θ • n₀) 0, dist_triangle (θ • n₀) (θ • indexed_module_construction A.toadmissible_structure_entropy_decomposition_determinant I) 0, sc_inv_lam_pow_le_one (c + 3)]
  · rw [pow_zero, mul_one] at mul_decay_le
    linarith [anti (show c + 0 + 1 ≤ c + 3 by omega)]
  · have h₃ := (map_is_lipschitz_one_lattice_configuration_box_element p.1 _ _).trans h_dist_le_one_2
    rw [adelic_structure.proj_smul_x p.1 θ (indexed_module_construction _ I), projection_of_finite_sum_equals_finite_sum_of_restriction] at h₃
    refine (dist_triangle _ _ _).trans ((add_le_add h₂ ((shift_isometry _ _ _ _).trans (add_le_add (h₁ yb) h₃))).trans ?_)
    linarith [sc_inv_lam_pow_le_one (c + 3)]
end entropy_decomposition_determinant.probabilistic_independence_bounds.Lift
