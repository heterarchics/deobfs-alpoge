module
public import Proofs.cone_sum_bounds
public import Proofs.cone_relation_decomposition
public import Proofs.norm_midpoint_interpolation
public import Proofs.group_action_independence
public import Proofs.uniform_random_var_equiv

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.Cone.cone_integral_insert_and_membership
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D)
  {n : ℕ} {a c : ℕ → ℝ → ℝ≥0}

theorem cone_composition_identity (E : product_finite_type → ZMod (p ^ n)) : residual_map p n ∘ E = E := by
  funext ω
  simp [residual_map]

theorem stabilizer_of_coloring.cone_membership_construction {E : product_finite_type → ZMod (p ^ n)} (ha : decreasing_truncated_sequence_prop n a) (hE : uniform_random_variable E) : stabilizer_of_coloring E (mollifier_function_construction S n a E) := by
  have h := (cone_level_compatibility S ha le_rfl hE).1
  rwa [cone_composition_identity] at h

theorem cone_difference_relation (E₁ E₂ : product_finite_type → ZMod (p ^ n)) (v : OnePoint (ZMod p)) :
    measurable_wrt (one_point_linear_combo E₁ E₂ v) (shifted_pair E₁ E₂) := by
  intro ω ω' h
  simp only [shifted_pair, Prod.mk.injEq] at h
  cases v with
  | infty => simp [one_point_linear_combo, h.2]
  | coe s => simp [one_point_linear_combo, h.1, h.2]

theorem cone_alt_difference_relation (E₁ E₂ : product_finite_type → ZMod (p ^ n)) (v : OnePoint (ZMod p)) :
    measurable_wrt (one_point_swap_combo (p := p) E₁ E₂ v) (shifted_pair E₁ E₂) := by
  intro ω ω' h
  simp only [shifted_pair, Prod.mk.injEq] at h
  cases v with
  | infty => simp [one_point_swap_combo, h.1]
  | coe s => simp [one_point_swap_combo, h.2]

theorem stabilizer_of_coloring.cone_combined_membership (ha : decreasing_truncated_sequence_prop n a) (hc : decreasing_truncated_sequence_prop n c) {E₁ E₂ : product_finite_type → ZMod (p ^ n)} (hE : uniform_random_variable (shifted_pair E₁ E₂))
    (v : OnePoint (ZMod p)) : stabilizer_of_coloring (shifted_pair E₁ E₂) (cone_construction_cone_evaluation_decomposition_2 S n a c E₁ E₂ v) := by
  have hl := (single_update_comb_eq (p := p) hE v).1
  exact weighted_triple_approximation.indep_add_mem ((stabilizer_of_coloring.cone_membership_construction S ha hl.fst_2).mono (cone_difference_relation E₁ E₂ v))
    ((stabilizer_of_coloring.cone_membership_construction S hc hl.snd).mono (cone_alt_difference_relation E₁ E₂ v))

end additive_combinatorics_sieve.Cone.cone_integral_insert_and_membership
