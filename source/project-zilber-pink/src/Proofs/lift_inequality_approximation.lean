module
public import Proofs.rational_approximation_bounds_2
public import Proofs.schanuel_constants_filter
public import Proofs.rational_approximation_bounds_6
public import Proofs.renaming_group_projection

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.Lift
variable [bounded_height_framework.domination_data_structure.OpSubgroupStructure]
open normed_smul_metric_space katet_metric_space
section Cone
variable {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] [MulAction equiv_relabeling_as_monodromy_matrix X] [IsIsometricSMul equiv_relabeling_as_monodromy_matrix X]
  [SMulCommClass equiv_relabeling_as_monodromy_matrix ℝ≥0 X]
end Cone
variable {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {C : ℝ} {C₀ : ℕ}
private theorem lift_inequality_bound_lift_construction_approximation_2 {l R N : ℝ} {c : ℕ} (hl : 3 ≤ l) (h0 : 0 ≤ R) (hR : R ≤ l ^ c)
    (hN : l ^ (5 * c + 1) ≤ N) : 3 * (R ^ 2 / N) / l⁻¹ ^ c ≤ (l⁻¹ ^ c) ^ 2 := by
  have h_last_bound_4 : 0 < l := by linarith
  have valuation_bound_submodule_2 : 0 < N := lt_of_lt_of_le (by positivity) hN
  calc 3 * (R ^ 2 / N) / l⁻¹ ^ c ≤ l * ((l ^ c) ^ 2 / l ^ (5 * c + 1)) / l⁻¹ ^ c := by gcongr
    _ = (l⁻¹ ^ c) ^ 2 := by
      simp only [inv_pow]
      field_simp
      ring
theorem _root_.bounded_height_framework.domination_data_structure.exists_rat_approximation_lift_construction_approximation_2 (hA : good_curve_structure d C) (h₀ : 10 ≤ C₀) (c : ℕ)
    [bounded_height_framework.domination_data_structure.shift_le_out (C : ℝ)] (h_shift_bound_3 : 30 * c + 19 ≤ bounded_height_framework.domination_data_structure.OpSubgroupStructure.be) : ∃ C' : ℕ, C' = 30 * c + 17 ∧ (∀ᶠ s : Sc in bounded_height_framework.domination_data_structure.good_filter, ∀ (S : Subgroup equiv_relabeling_as_monodromy_matrix) [Finite S]
    (v : A.M.F) (R B : ℝ), IsRat d v R B → R ≤ s.lam ^ c → B ≤ 2 * s.J ^ 2 →
    ∃ w, IsRat d w (R + 1) (B + s.lam ^ C') ∧ dist w (proj_fixed_points S v) ≤ 2 * s.sc_inv_lam_pow_c c ∧
      weight_exception_sum_bound (2 * s.sc_inv_lam_pow_c c) fun p : product_dimension_structure C₀ s.J => dist (A.field_map p.1 w) (proj_fixed_points S (A.field_map p.1 v)) ≤ 2 * s.sc_inv_lam_pow_c c) := by
  obtain ⟨C', normalized_approx, hC'⟩ := bounded_height_framework.domination_data_structure.finite_sum_single_rational_existence hA h₀ (5 * c + 2) (bounded_height_framework.domination_data_structure.tower_10_pow_100 (by intro _ _; omega))
  refine ⟨C', by omega, ?_⟩
  filter_upwards [hC',
    bounded_height_framework.domination_data_structure.eventually_c_le_lam 3 (bounded_height_framework.domination_data_structure.bound_by_million (by norm_num)),
    bounded_height_framework.domination_data_structure.g_and_w_positive_antitone] with s mean hl ⟨_, _, pos, anti⟩ S _ v R B boolean_component_weight hR hB
  clear h_shift_bound_3 normalized_approx
  have := Fintype.ofFinite S
  have h1 : 1 ≤ s.lam := by linarith
  set N := ⌈s.lam ^ (5 * c + 1)⌉₊
  have low : s.lam ^ (5 * c + 1) ≤ N := Nat.le_ceil _
  have hN : 0 < N := Nat.ceil_pos.2 (by positivity)
  have up : (N : ℝ) ≤ s.lam ^ (5 * c + 2) := by
    have : (N : ℝ) < s.lam ^ (5 * c + 1) + 1 := Nat.ceil_lt_add_one (by positivity)
    have : 1 ≤ s.lam ^ (5 * c + 1) := one_le_pow₀ h1
    rw [pow_succ s.lam (5 * c + 1)]
    nlinarith
  have cons_le_sum_pairs : p_adic_norm_formula v ≤ R := (boolean_component_weight.range.ball_bounds A.mass).1
  have small := lift_inequality_bound_lift_construction_approximation_2 hl ((norm_nonneg_normed_cone_structure_3 v).trans cons_le_sum_pairs) hR low
  have sc_inv_lam_pow_le_one : s.sc_inv_lam_pow_c c ≤ 1 := by simpa [Sc.sc_inv_lam_pow_c] using anti (Nat.zero_le c)
  have h_pow_c_mono_2 : s.sc_inv_lam_pow_c (5 * c + 2) ≤ s.sc_inv_lam_pow_c c := anti (by omega)
  obtain ⟨θ, hθ, h_ae_choice⟩ := weight_exception_sum_bound.choice (C₀ := C₀) (J := s.J) (ε' := 0)
    (fun θ : Fin N → S => dist (scaled_partial_sum_probabilistic_independence_bounds_3 (random_group_action_step θ v) N) (proj_fixed_points S v) ^ 2)
    (fun θ p => dist (scaled_partial_sum_probabilistic_independence_bounds_3 (random_group_action_step θ (A.field_map p.1 v)) N) (proj_fixed_points S (A.field_map p.1 v)) ^ 2)
    (fun _ => sq_nonneg _) (fun _ _ => sq_nonneg _) (averaged_projection_variance_bound S cons_le_sum_pairs hN) (pos c)
    (weight_exception_sum_bound.ramsey_of_always le_rfl fun p => averaged_projection_variance_bound S ((map_preserves_lattice_configuration_box_element_3 p.1 v).2.trans_le cons_le_sum_pairs) hN)
  have rat : ∀ i < N, IsRat d (random_group_action_step θ v i) R B := fun i hi => by
    rw [random_group_action_step, dite_eq_left hi]
    exact boolean_component_weight.g hA _
  obtain ⟨w, hw, Z_satisfies_relation, mean_bound⟩ := mean _ N R B hN rat up (hR.trans (pow_le_pow_right₀ h1 (by omega))) hB
  refine ⟨w, hw, ?_, (mean_bound.tower_le_prod h_ae_choice).mono (by linarith) fun p ⟨h₁, h₂⟩ => ?_⟩
  · have : dist (scaled_partial_sum_probabilistic_independence_bounds_3 (random_group_action_step θ v) N) (proj_fixed_points S v) ≤ s.sc_inv_lam_pow_c c :=
      (sq_le_sq₀ dist_nonneg (pos c).le).1 (hθ.trans ((le_div_self (by positivity) (pos c) sc_inv_lam_pow_le_one).trans small))
    linarith [dist_triangle w (scaled_partial_sum_probabilistic_independence_bounds_3 (random_group_action_step θ v) N) (proj_fixed_points S v)]
  · simp only [random_action_commutes_with_map] at h₁
    have := (sq_le_sq₀ dist_nonneg (pos c).le).1 (h₂.trans small)
    linarith [dist_triangle (A.field_map p.1 w) (scaled_partial_sum_probabilistic_independence_bounds_3 (random_group_action_step θ (A.field_map p.1 v)) N) (proj_fixed_points S (A.field_map p.1 v))]
end entropy_decomposition_determinant.probabilistic_independence_bounds.Lift
