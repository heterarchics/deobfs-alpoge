module
public import Proofs.cone_mollifier_construction

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.Cone.cone_monotonicity_and_distance_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space

theorem cone_condition_monotone_in_n {n n' : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) (h : n ≤ n') : decreasing_truncated_sequence_prop n' a :=
  ⟨ha.1, ha.2.1, ha.2.2.1, fun m hm => ha.2.2.2 m (h.trans hm)⟩

theorem min_minus_x_squared_identity (x y : ℝ≥0) :
    ((x : ℝ) - ((min x ((x + y) / 2) : ℝ≥0) : ℝ)) ^ 2 = ((x - y : ℝ≥0) : ℝ) ^ 2 / 4 := by
  rw [NNReal.coe_min, NNReal.coe_sub_def]
  simp only [NNReal.coe_div, NNReal.coe_add, NNReal.coe_ofNat]
  rcases le_total (x : ℝ) y with h | h
  · rw [min_eq_left (by linarith), max_eq_right (by linarith)]
    ring
  · rw [min_eq_right (by linarith), max_eq_left (by linarith)]
    ring

theorem max_minus_y_squared_identity (x y : ℝ≥0) :
    ((y : ℝ) - ((max y ((x + y) / 2) : ℝ≥0) : ℝ)) ^ 2 = ((x - y : ℝ≥0) : ℝ) ^ 2 / 4 := by
  rw [NNReal.coe_max, NNReal.coe_sub_def]
  simp only [NNReal.coe_div, NNReal.coe_add, NNReal.coe_ofNat]
  rcases le_total (x : ℝ) y with h | h
  · rw [max_eq_left (by linarith), max_eq_right (by linarith)]
    ring
  · rw [max_eq_right (by linarith), max_eq_left (by linarith)]
    ring

theorem midpoint_from_equal_dist {X : Type*} [MetricSpace X] [katet_metric_space X] {x x' z : X} {g : ℝ} (h₁ : dist x z ^ 2 = g / 2)
    (h₂ : dist x' z ^ 2 = g / 2) (h₃ : 2 * g ≤ dist x x' ^ 2) : mid x x' = z := by
  have derivation_valuation_transfer_from_hypotheses := convex_combination_distance_bound_convex_geometry_busemann_2 x x' z (t := 1 / 2) ⟨by norm_num, by norm_num⟩
  rw [dist_comm z x, dist_comm z x', h₁, h₂] at derivation_valuation_transfer_from_hypotheses
  have hsq : dist z (to_transfer_data x x' (1 / 2)) ^ 2 ≤ 0 := by nlinarith
  have h0 : dist z (to_transfer_data x x' (1 / 2)) = 0 := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm hsq (sq_nonneg _))
  exact (dist_eq_zero.1 h0).symm

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {n : ℕ}

theorem dist_sum_bound_under_cone {a a' c c' : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) (ha' : decreasing_truncated_sequence_prop n a') (hc : decreasing_truncated_sequence_prop n c)
    (hc' : decreasing_truncated_sequence_prop n c') {E₁ E₂ : saturation_set → ZMod (p ^ n)} (hE : proper_analytic_action_data (pair_height_add E₁ E₂)) :
    dist (mollifier_function_construction S n a E₁ ⊞₂ mollifier_function_construction S n c E₂) (mollifier_function_construction S n a' E₁ ⊞₂ mollifier_function_construction S n c' E₂) ^ 2 =
      defect_log p n a a' + defect_log p n c c' := by
  have h₁ : proper_analytic_action_data E₁ := hE.prod_fst_x
  have h₂ : proper_analytic_action_data E₂ := hE.snd
  have f₁ := S.cone_nonempty_and_members_in_E (n := n) h₁
  have f₂ := S.cone_nonempty_and_members_in_E (n := n) h₂
  have m₁ := cone_construction_forms_cone S (E := E₁) ha
  have m₁' := cone_construction_forms_cone S (E := E₁) ha'
  have m₂ := cone_construction_forms_cone S (E := E₂) hc
  have m₂' := cone_construction_forms_cone S (E := E₂) hc'
  obtain ⟨d, -, -⟩ := pythagorean_indep_families (proper_analytic_action_data.indep_2 hE) (f₁.2 _ m₁).1 (f₁.2 _ m₁').1 (f₁.2 _ (f₁.1.box _ m₁ _ m₁')).1
    (f₁.2 _ m₁).2 (f₁.2 _ m₁').2 (f₂.2 _ m₂).2 (f₂.2 _ m₂').2
  rw [d, cone_distance_squared_formula S ha ha' h₁, cone_distance_squared_formula S hc hc' h₂]

end additive_combinatorics_sieve.Cone.cone_monotonicity_and_distance_bounds
