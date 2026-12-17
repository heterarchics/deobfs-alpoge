module

public import Proofs.p_adic_cone_construction
public import Proofs.probabilistic_independence_bounds_5
import Proofs.cone_decomposition_validity
import Proofs.triangular_decomposition

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.truncation_cone_approximation.cone_measure_nonnegativity
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {n : ℕ}
  {σ : Type} [Fintype σ] [DecidableEq σ]

theorem cone_plus_measure_satisfaction (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) {a : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, additive_combinatorics_sieve.decreasing_truncated_sequence_prop n (a α))
    (t : ℝ≥0) {Z : product_finite_type → σ → ZMod (p ^ n)} (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) :
    is_nonpositive_on_special_set (additive_combinatorics_sieve.Cone.cone_module_from_family S n a Z ⊞₂ t • kernel_quotient_path_construction W Z) := by
  have hx : is_nonpositive_on_special_set (additive_combinatorics_sieve.Cone.cone_module_from_family S n a Z) := (additive_combinatorics_sieve.Cone.transform_preserves_validity S ha).2 Z one_point_weighted_sum_probabilistic_independence_bounds
  have hf : stabilizer_of_coloring Z (additive_combinatorics_sieve.Cone.cone_module_from_family S n a Z) := additive_combinatorics_sieve.Cone.transform_output_property S ha one_point_weighted_sum_probabilistic_independence_bounds
  rcases eq_or_ne t 0 with rfl | ht
  · rw [normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3, op_zero_right]
    exact hx
  · have hd := conditional_lift_independence.independent_family_membership (W := W) one_point_weighted_sum_probabilistic_independence_bounds ⟨hx.smul t⁻¹, (fixed_set_of_cocycle_nonempty_closed Z).1.smul t⁻¹ _ hf⟩
    have h := hd.box.smul t
    rwa [smul_dist_add, smul_smul, mul_inv_cancel₀ ht, one_smul] at h

end spectral_character_approximation.truncation_cone_approximation.cone_measure_nonnegativity
