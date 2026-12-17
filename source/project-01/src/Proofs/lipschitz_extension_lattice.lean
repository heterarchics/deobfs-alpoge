module

public import Proofs.valuation_rank_lattice
import Proofs.lipschitz_evaluation_approximation

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace matrix_step_filtration_foundations
variable {K : Type} [Field K] [Infinite K] {Λ : chain_threshold_structure K} {M : finite_strict_complete_distance.{0} K}

namespace iteration_data
theorem exists_lipschitz_extension_complete_lattice_valuation_rank_2 (s : OnePoint K) (z : M.F) : ∃ c : iteration_data Λ M → ℝ,
    (∀ f 𝔟 h, c (gen Λ f 𝔟 h) = 𝔟.normalized_birkhoff_sum Λ f s z) ∧ ∀ x y, c x - c y ≤ hermitian_norm z * √(valued_lattice.discr_abs_ge_one x y) := lipschitz_evaluation_approximation_bounds.lipschitz_evaluation_existence s z
def congruence_bound (s : OnePoint K) (z : M.F) : iteration_data Λ M → ℝ := (exists_lipschitz_extension_complete_lattice_valuation_rank_2 s z).choose
theorem lipschitz_extension_eval (s : OnePoint K) (z : M.F) (f : ℕ) (𝔟 : integral_element_structure M) (h : 𝔟.bdd_above_condition) :
    congruence_bound s z (gen Λ f 𝔟 h) = 𝔟.normalized_birkhoff_sum Λ f s z := (exists_lipschitz_extension_complete_lattice_valuation_rank_2 s z).choose_spec.1 f 𝔟 h
theorem valuation_bound_extended (s : OnePoint K) (z : M.F) (x y : iteration_data Λ M) :
    congruence_bound s z x - congruence_bound s z y ≤ hermitian_norm z * √(valued_lattice.discr_abs_ge_one x y) := (exists_lipschitz_extension_complete_lattice_valuation_rank_2 s z).choose_spec.2 x y
private theorem lipschitz_extension_is_valid (s : OnePoint K) (z : M.F) : lipschitz_evaluation_approximation_bounds.lipschitz_evaluation_property s z (congruence_bound (Λ := Λ) s z) := (exists_lipschitz_extension_complete_lattice_valuation_rank_2 s z).choose_spec
theorem norm_of_generated_bounded (f : ℕ) (𝔟 : integral_element_structure M) (h : 𝔟.bdd_above_condition) : bound_sum_involving_T6 (gen Λ f 𝔟 h) ≤ ENNReal.ofReal (𝔟.bound_sum_involving_T6 / Λ.Q f) :=
  lipschitz_evaluation_approximation_bounds.norm_of_generated_bounded f 𝔟 h
theorem norm_of_trivial_submodule (S : M.Sub Unit) : bound_sum_involving_T6 (const_nat_is_pred Λ S) = 0 := by
  simpa [lipschitz_evaluation_approximation_bounds.sup_gen_decomposition, (integral_element_structure.const_bounded_density_zero S).2] using norm_of_generated_bounded (Λ := Λ) 0 _ (integral_element_structure.const_bounded_density_zero S).1
theorem limit_bound (x : ℕ → iteration_data Λ M) (y : iteration_data Λ M) (c : ℝ≥0∞) (h : Tendsto (fun i => valued_lattice.discr_abs_ge_one (x i) y) atTop (𝓝 0))
    (hc : ∀ i, bound_sum_involving_T6 (x i) ≤ c) : bound_sum_involving_T6 y ≤ c := lipschitz_evaluation_approximation_bounds.limit_bound x y c h hc
theorem approximation_by_integral_element_gaussian_theta_transformations (x : iteration_data Λ M) (h : bound_sum_involving_T6 x ≠ ∞) {ε : ℝ} (hε : 0 < ε) (f₀ : ℕ) :
    ∃ f ≥ f₀, ∃ 𝔟, witt_congruence_pair Λ x.1 f 𝔟 ε ∧ 𝔟.bound_sum_involving_T6 / Λ.Q f ≤ (bound_sum_involving_T6 x).toReal + ε := by
  obtain ⟨f, hf, 𝔟, hb, of_target, deg⟩ := ((eventually_ge_atTop f₀).and (lipschitz_evaluation_approximation_bounds.approximation_by_integral_element_gaussian_theta_transformations x h hε)).exists
  exact ⟨f, hf, 𝔟, (lipschitz_evaluation_approximation_bounds.iff_le_lipschitz_evaluation_approximation_bounds hb).2 of_target, deg⟩
theorem norm_submodular_inequality_complete_lattice_valuation_rank_2 (x y : iteration_data Λ M) : bound_sum_involving_T6 (x ⊔ y) + bound_sum_involving_T6 (x ⊓ y) ≤ bound_sum_involving_T6 x + bound_sum_involving_T6 y := lipschitz_evaluation_approximation_bounds.norm_submodular_inequality_complete_lattice_valuation_rank_2 x y
theorem drop (x y : iteration_data (chain_threshold_structure.one_2 K) M) (T : Finset (OnePoint K)) :
    bound_sum_involving_T6 (x ⊔ y) + bound_sum_involving_T6 (x ⊓ y) + ∑ s ∈ T, ENNReal.ofReal (val (x.1 s ⊓ y.1 s) - val (x ⊓ y)) ≤ bound_sum_involving_T6 x + bound_sum_involving_T6 y :=
  lipschitz_evaluation_approximation_bounds.drop x y T
theorem lipschitz_extension_on_trivial_submodule (s : OnePoint K) (z : M.F) (S : M.Sub Unit) : congruence_bound s z (const_nat_is_pred Λ S) = inner_product_def (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule S) z := (lipschitz_extension_is_valid s z).const_nat_is_pred S
theorem ergodic_avg_zero (s : OnePoint K) (x : iteration_data Λ M) : congruence_bound s (0 : M.F) x = 0 := (lipschitz_extension_is_valid s 0).zero_2 x
theorem ergodic_avg_shift_linear (s : OnePoint K) (z : M.F) (a : ℝ) (x : iteration_data Λ M) :
    congruence_bound s (z.is_unit_translation a) x = congruence_bound s z x + a * val x := (lipschitz_extension_is_valid s z).is_unit_translation (lipschitz_extension_is_valid s _) x
theorem ergodic_avg_difference_monotone (s : OnePoint K) {x y : iteration_data Λ M} (h : y ≤ x) {z z' : M.F} (hz : ∀ a, z.step a ≤ z'.step a) :
    congruence_bound s z x - congruence_bound s z y ≤ congruence_bound s z' x - congruence_bound s z' y := (lipschitz_extension_is_valid s z).valuation_diff_monotone (lipschitz_extension_is_valid s z') h hz
theorem step_top_bot_reduction (s : OnePoint K) {z : M.F} {a : ℝ} (h₀ : z.step a = ⊤) (h₁ : ∀ b > a + 1, z.step b = ⊥)
    (x : iteration_data (chain_threshold_structure.one_2 K) M) : congruence_bound s z x = inner_product_def (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (x.1 s)) z := (lipschitz_extension_is_valid s z).lipschitz_evaluation_step_threshold_formula h₀ h₁ x

end iteration_data
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
