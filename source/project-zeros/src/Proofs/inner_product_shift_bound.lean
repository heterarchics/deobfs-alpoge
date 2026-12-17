module

public import Proofs.kernel_equivariance_local
public import Proofs.convex_cone_partial_sums
public import Proofs.mollifier_step_functions
public import Proofs.bracket_norm_bounds
public import Proofs.admissible_density_projection
public import Proofs.inner_product_boxplus_ops

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.jacobian_chart_compatibility_lifting.shift_invariance_bounds

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space

variable (A : matroid_structure_entropy_decomposition_determinant_3) {Γ Δ Θ : Type}

theorem main_inequality_three_families {U : product_finite_type → Γ} {V : product_finite_type → Δ} {Z : product_finite_type → Θ} (hU : Loc U) (hV : Loc V) (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z)
    (hUV : Indep U V) (h_shifted_indep : Indep (shifted_pair Z U) V) {a x : A.M.F} (ha : a.step_mean = 0) (hxm : x.step_mean = 0) (hx : stabilizer_of_coloring Z x)
    {Λ e e' T : ℝ} (hΛ : 1 ≤ Λ) (coroot_commutes_with_other_e : 0 ≤ e') (h_sub_map_le_sub : H U ≤ T) (special_repr_impl : H V ≤ T)
    (hd : dist (a ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant V) (x ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant V) ≤ e) (h_lift_preserves_pair : inner_product_form a (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair U V)) ≤ e')
    (ideal_restriction_norm_bound : 0 ≤ inner_product_form a (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant U) + e') :
    inner_product_form x (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant U) ≤ 2 * Λ * e' + T / (2 * Λ) + e * (1 + Λ) * Real.sqrt T := by
  exact spectral_character_approximation.jacobian_chart_compatibility_lifting.main_inequality_three_families A.toadmissible_structure_entropy_decomposition_determinant hU hV one_point_weighted_sum_probabilistic_independence_bounds hUV h_shifted_indep ha (zero_norm_implies_special_property hxm) hx hΛ coroot_commutes_with_other_e h_sub_map_le_sub special_repr_impl hd h_lift_preserves_pair ideal_restriction_norm_bound

theorem inner_product_bound_via_norm_difference {c : product_finite_type → Δ} {Z : product_finite_type → Θ} (hc : Loc c) (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z) (hZc : Indep Z c)
    {a x' : A.M.F} (ha : a.step_mean = 0) (hx' : x'.step_mean = 0) (hfix : stabilizer_of_coloring Z x') {e e' T : ℝ}
    (h_continuous_on : H c ≤ T) (hna : norm_from_origin a ≤ 2 * Real.sqrt T) (hnx : norm_from_origin x' ≤ 2 * Real.sqrt T)
    (hd : dist (a ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant c) (x' ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant c) ≤ e) (hn : |norm_from_origin a ^ 2 - norm_from_origin x' ^ 2| ≤ e') :
    |inner_product_form a (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant c)| ≤ (e' + e * (6 * Real.sqrt T + e)) / 2 := by
  exact spectral_character_approximation.jacobian_chart_compatibility_lifting.inner_product_bound_via_norm_difference A.toadmissible_structure_entropy_decomposition_determinant hc one_point_weighted_sum_probabilistic_independence_bounds hZc ha hx' (zero_norm_implies_special_property hx') hfix h_continuous_on hna hnx hd hn

theorem scaled_distance_squared_bound {c : product_finite_type → Δ} {Z : product_finite_type → Θ} (hc : Loc c) (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z) (hZc : Indep Z c)
    {a x' : A.M.F} (ha : a.step_mean = 0) (hx' : x'.step_mean = 0) (hfix : stabilizer_of_coloring Z x') {e e' T : ℝ}
    (h_continuous_on : H c ≤ T) (hna : norm_from_origin a ≤ 2 * Real.sqrt T) (hnx : norm_from_origin x' ≤ 2 * Real.sqrt T)
    (hd : dist (a ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant c) (x' ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant c) ≤ e) (hn : |norm_from_origin a ^ 2 - norm_from_origin x' ^ 2| ≤ e')
    {ρ : ℝ≥0} (hρ : 1 ≤ ρ) :
    dist (a ⊞₂ ρ • kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant c) (x' ⊞₂ ρ • kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant c) ^ 2 ≤ e' + 4 * e * Real.sqrt T := by
  exact spectral_character_approximation.jacobian_chart_compatibility_lifting.scaled_distance_squared_bound A.toadmissible_structure_entropy_decomposition_determinant hc one_point_weighted_sum_probabilistic_independence_bounds hZc ha hx' (zero_norm_implies_special_property hx') hfix h_continuous_on hna hnx hd hn hρ

theorem bracket_preserves_distance {X : product_finite_type → Γ} {c : product_finite_type → Δ} (hX : Loc X) (hc : Loc c) (h_analytic_at_2 : Indep X c)
    {x x' : A.M.F} (hxm : x.step_mean = 0) (x_in_maximal_ideal : x'.step_mean = 0) (hx : stabilizer_of_coloring X x) (hx' : stabilizer_of_coloring X x')
    (ρ : ℝ≥0) :
    dist (x ⊞₂ ρ • kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant c) (x' ⊞₂ ρ • kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant c) = dist x x' := by
  exact spectral_character_approximation.jacobian_chart_compatibility_lifting.bracket_preserves_distance A.toadmissible_structure_entropy_decomposition_determinant hX hc h_analytic_at_2 (zero_norm_implies_special_property hxm) (zero_norm_implies_special_property x_in_maximal_ideal)
    (zero_norm_implies_special_property (by rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, hxm, x_in_maximal_ideal, add_zero])) hx hx' ρ

theorem bracket_projection_recovers_original {X : product_finite_type → Γ} {c : product_finite_type → Δ} (hX : Loc X) (hc : Loc c) (h_analytic_at_2 : Indep X c)
    {x : A.M.F} (hxm : x.step_mean = 0) (hx : stabilizer_of_coloring X x) (ρ : ℝ≥0) :
    preserves_truncation X (x ⊞₂ ρ • kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant c) = x := by
  exact spectral_character_approximation.jacobian_chart_compatibility_lifting.bracket_projection_recovers_original A.toadmissible_structure_entropy_decomposition_determinant hX hc h_analytic_at_2 (zero_norm_implies_special_property hxm) hx ρ

end spectral_character_approximation.jacobian_chart_compatibility_lifting.shift_invariance_bounds
