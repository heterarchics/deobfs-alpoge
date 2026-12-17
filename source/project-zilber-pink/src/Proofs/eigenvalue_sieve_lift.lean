module
public import Proofs.lift_construction_height_bound
public import Proofs.schanuel_growth_parameters
public import Proofs.rational_approximation_bound
public import Proofs.lift_approximation

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.Lift
variable [bounded_height_framework.schanuel_constants_2.OpSubgroupStructure]
open normed_smul_metric_space
section Shadow
variable {q q' : ℕ} (B : Box q q') (h : 2 ≤ q) (h' : 2 ≤ q')
include h h'
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense]
end Shadow
theorem _root_.bounded_height_framework.schanuel_constants_2.epsilon_bound_le_two_lam {s : Sc} (h : 0 ≤ s.lam) : (epsilon_bound_probabilistic_independence_bounds (bounded_height_framework.schanuel_constants_2.inv_sq s) s.lam : ℝ) ≤ 2 * s.lam := by
  have : 0 ≤ (bounded_height_framework.schanuel_constants_2.inv_sq s) := sq_nonneg _
  rw [epsilon_bound_probabilistic_independence_bounds, Real.coe_toNNReal']
  exact max_le (by nlinarith) (by positivity)
variable {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {C : ℝ} {C₀ : ℕ}
theorem _root_.bounded_height_framework.schanuel_constants_2.lift_main_approximation_lift_construction_approximation_2_2 (hA : good_curve_structure d C) (h₀ : 10 ≤ C₀) (c : ℕ)
    [bounded_height_framework.schanuel_constants_2.shift_le_out (C : ℝ)] (h_shift_bound_3 : 6 * c + 27 ≤ bounded_height_framework.schanuel_constants_2.OpSubgroupStructure.be) : ∃ C' : ℕ, C' = 6 * c + 27 ∧ (∀ᶠ s : Sc in bounded_height_framework.schanuel_constants_2.good_filter,
    ∀ (y : Fin 3 → A.M.F) (R D : ℝ) (I : Finset pair_index_type_entropy_decomposition_determinant) (θ : ℝ≥0), (∀ v, IsRat d (y v) R D) → R ≤ s.lam ^ c →
    D ≤ s.J → H (coordinate_projection_probabilistic_independence_bounds I) ≤ (bounded_height_framework.schanuel_constants_2.trace_norm_weight s) ^ 2 → θ ≤ 2 * s.lam →
    ∃ w, IsRat d w (3 * R + 2 * s.lam * (bounded_height_framework.schanuel_constants_2.trace_norm_weight s) ^ 2 + 16) (3 * D + s.lam ^ C') ∧
      p_adic_norm_formula w ≤ ∑ v, p_adic_norm_formula (y v) + 2 * s.lam * √(H (coordinate_projection_probabilistic_independence_bounds I)) + 8 ∧
      weight_exception_sum_bound (s.sc_inv_lam_pow_c c) fun p : product_dimension_structure C₀ s.J => ∀ yb : Fin 3 → (A.res p.1).M.F,
        dist (A.field_map p.1 w) (one_point_weighted_sum_probabilistic_independence_bounds (K := AlgebraicClosure (ZMod p.1)) p.1 (fun v => (degree_triple v : ℤ)) yb 6 ⊞₂
          θ • indexed_module_construction (A.res p.1) I) ≤ ∑ v, dist (A.field_map p.1 (y v)) (yb v) + 15) := by
  obtain ⟨C₁, normalized_approx, scaled_matrix_entry_expansion⟩ := bounded_height_framework.schanuel_constants_2.lift_main_approximation_lift_construction_approximation_2_3 hA h₀ (c + 3) (bounded_height_framework.schanuel_constants_2.tower_10_pow_100 (by intro _ _; omega))
  obtain ⟨C₂, h_m, neg⟩ := bounded_height_framework.schanuel_constants_2.eventually_rational_approximation_finite_set hA (c + 3) (bounded_height_framework.schanuel_constants_2.tower_10_pow_100 (by intro _ _; omega))
  obtain ⟨C₃, h_c3, box⟩ := bounded_height_framework.schanuel_constants_2.binary_sum_rational_existence hA h₀ (c + 3) (bounded_height_framework.schanuel_constants_2.tower_10_pow_100 (by intro _ _; omega))
  set m := C₁ + C₂ + C₃ + 1
  refine ⟨m + 1, by omega, ?_⟩
  filter_upwards [scaled_matrix_entry_expansion,
    neg,
    box,
    bounded_height_framework.schanuel_constants_2.eventually_c_le_lam 18 (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num)),
    bounded_height_framework.schanuel_constants_2.aeval_bind1_substitution_eq 1 2 (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num)) (bounded_height_framework.schanuel_constants_2.tower_10_pow_100 (by intro _ _; omega)),
    bounded_height_framework.schanuel_constants_2.lam_pow_a_le_j_eventually 2 m (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num)) (bounded_height_framework.schanuel_constants_2.tower_10_pow_100 (by intro _ _; omega)),
    bounded_height_framework.schanuel_constants_2.eventually_c_le_J 2 (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num)),
    bounded_height_framework.schanuel_constants_2.c_lam_pow_b_w_succ_le_w 2 1 (c + 1) (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num)),
    bounded_height_framework.schanuel_constants_2.c_lam_pow_b_w_succ_le_w 2 0 c (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num)),
    bounded_height_framework.schanuel_constants_2.g_and_w_positive_antitone] with s scaled_matrix_entry_expansion neg box hl drop_prefix_x hm left_kernel_of_one_minus_eps mul_decay_bound mul_decay_le ⟨_, _, pos, anti⟩ y R D I θ hy hR hD hI hθ
  clear h_shift_bound_3 normalized_approx h_m h_c3
  have h1 : 1 ≤ s.lam := by linarith
  have nat_poly_bound_growth_bound_predicates : ∀ {a b : ℕ}, a ≤ b → s.lam ^ a ≤ s.lam ^ b := pow_le_pow_right₀ h1
  have sc_inv_lam_pow_le_one : ∀ a, s.sc_inv_lam_pow_c a ≤ 1 := fun a => by simpa [Sc.sc_inv_lam_pow_c] using anti (Nat.zero_le a)
  have step : ∀ a, 18 * s.lam ^ a ≤ s.lam ^ (a + 1) := fun a => by
    rw [pow_succ, mul_comm]
    gcongr
  have flat_up_to_order : 4 * s.J ≤ s.J ^ 3 := by nlinarith [mul_le_mul left_kernel_of_one_minus_eps left_kernel_of_one_minus_eps (by norm_num) (by linarith)]
  obtain ⟨h, rat, h_rat_bound, step_conclusion_2⟩ := scaled_matrix_entry_expansion y R D hy (hR.trans (nat_poly_bound_growth_bound_predicates (by omega))) hD
  obtain ⟨n₀, h_n_bound, le_distance_bound_with_threshold⟩ := neg I hI
  have h_is_rat : IsRat d (θ • n₀) (2 * s.lam * (bounded_height_framework.schanuel_constants_2.trace_norm_weight s) ^ 2) (2 * s.lam ^ m) := by
    refine (h_n_bound.smul hA θ).mono (by gcongr) ?_
    calc θ * s.lam ^ C₂ ≤ 2 * s.lam * s.lam ^ C₂ := by gcongr
      _ = 2 * s.lam ^ (C₂ + 1) := by ring
      _ ≤ 2 * s.lam ^ m := by gcongr; omega
  have h_dist_le_one_2 : dist (θ • n₀) (θ • indexed_module_construction A.toadmissible_structure_entropy_decomposition_determinant I) ≤ 1 := by
    rw [normed_smul_metric_space.dist_smul_nnreal]
    rw [pow_one] at mul_decay_bound
    exact le_trans (by gcongr) (mul_decay_bound.trans (sc_inv_lam_pow_le_one _))
  have pm : s.lam ^ C₁ ≤ s.lam ^ m ∧ s.lam ^ C₃ ≤ s.lam ^ m ∧ 0 ≤ s.lam ^ m :=
    ⟨nat_poly_bound_growth_bound_predicates (by omega), nat_poly_bound_growth_bound_predicates (by omega), by positivity⟩
  obtain ⟨w, term_cakrhr, h_box_bound, h_fourth_component_12⟩ := box h (θ • n₀) _ _ _ _ rat h_is_rat
    (by linarith [step c, nat_poly_bound_growth_bound_predicates (show c + 1 ≤ c + 3 by omega), one_le_pow₀ (n := c) h1])
    (by nlinarith [step 2, nat_poly_bound_growth_bound_predicates (show 2 + 1 ≤ c + 3 by omega)]) (by linarith) (by linarith)
  refine ⟨w, term_cakrhr.mono (by linarith) (by linarith [step m]), ?_, (step_conclusion_2.tower_le_prod h_fourth_component_12).mono ?_ fun p ⟨h₁, h₂⟩ yb => ?_⟩
  · have valuation_neg_valuation_nonarchimedean_properties : p_adic_norm_formula (indexed_module_construction A.toadmissible_structure_entropy_decomposition_determinant I) = √(H (coordinate_projection_probabilistic_independence_bounds I)) := by
      rw [← (satisfies_with_energy (W := A.toadmissible_structure_entropy_decomposition_determinant) I).2, Real.sqrt_sq (norm_nonneg_normed_cone_structure_3 _)]
    have h_norm_bound_29 : p_adic_norm_formula (θ • indexed_module_construction A.toadmissible_structure_entropy_decomposition_determinant I) ≤ 2 * s.lam * √(H (coordinate_projection_probabilistic_independence_bounds I)) := by
      rw [norm_smul_nnreal, valuation_neg_valuation_nonarchimedean_properties]
      gcongr
    have := shift_preserves_distance_orthogonal_shift_algebra h (θ • n₀) 0 0
    rw [op_zero_right] at this
    unfold p_adic_norm_formula at h_rat_bound h_norm_bound_29 ⊢
    linarith [dist_triangle w (h ⊞₂ θ • n₀) 0, dist_triangle (θ • n₀) (θ • indexed_module_construction A.toadmissible_structure_entropy_decomposition_determinant I) 0, sc_inv_lam_pow_le_one (c + 3)]
  · rw [pow_zero, mul_one] at mul_decay_le
    linarith [anti (show c + 0 + 1 ≤ c + 3 by omega)]
  · have h₃ := (map_is_lipschitz_one_lattice_configuration_box_element p.1 _ _).trans h_dist_le_one_2
    rw [matroid_structure_entropy_decomposition_determinant_3.proj_smul_x p.1 θ (indexed_module_construction _ I), projection_commutes_with_finset_section] at h₃
    refine (dist_triangle _ _ _).trans ((add_le_add h₂ ((shift_preserves_distance_orthogonal_shift_algebra _ _ _ _).trans (add_le_add (h₁ yb) h₃))).trans ?_)
    linarith [sc_inv_lam_pow_le_one (c + 3)]
end entropy_decomposition_determinant.probabilistic_independence_bounds.Lift
