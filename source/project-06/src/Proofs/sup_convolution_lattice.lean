module

public import Proofs.step_function_normed_space
import Proofs.inner_product_integral_identities
import Proofs.clamp_lipschitz_integral
import Proofs.dense_step_approximation

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u

namespace step_function_structure_entropy_decomposition_determinant
variable {L : Type*} [valued_complete_lattice L]
open normed_smul_metric_space
theorem sup_convolution_equals_finset_sum (x y : step_function_structure_entropy_decomposition_determinant L) : x ⊞₂ y = eval_finset_sum_valuation_height_bounds_5 x y := by
  have left : dist x (loc_scale (1 / 2) (eval_finset_sum_valuation_height_bounds_5 x y)) ≤ 1 / 2 * dist x y := (inner_product_integral_identities.dist_midpoint x y).le
  have right : dist (loc_scale (1 / 2) (eval_finset_sum_valuation_height_bounds_5 x y)) y ≤ (1 - 1 / 2) * dist x y := by
    rw [dist_comm, convolution_step_commutative, inner_product_integral_identities.dist_midpoint, dist_comm]; linarith
  rw [box, katet_metric_space.mid, ← katet_metric_space.geodesic_uniqueness (by norm_num) left right, ← admissible_smul_unfold, ← mul_smul]
  norm_num
theorem add_step (x y : step_function_structure_entropy_decomposition_determinant L) (c : ℝ) : (x ⊞₂ y).step c =
    ⨅ c' ∈ Set.Iio c, ⨆ a, x.step a ⊓ y.step (c' - a) := by rw [sup_convolution_equals_finset_sum, sum_decomposition_fintype]
theorem up_n_eq_low_iff (x y : step_function_structure_entropy_decomposition_determinant L) : inner_product_form x y = ∫ p, p.1 * p.2 ∂joint_step_measure x y := by
  rw [inner_product_form, poly_resultant, poly_resultant, ultrametric_quotient_zero_mk, inner_product_integral_identities.dist_zero_sq_eq_inner_self, inner_product_integral_identities.dist_zero_sq_eq_inner_self, inner_product_integral_identities.dist_sq_expansion_inner_product_integral_identities_2, ← cross_integral]
  ring
theorem sup_convolution_vdistribution_formula (x y : step_function_structure_entropy_decomposition_determinant L) : (x ⊞₂ y).C_measure_equals = (joint_step_measure x y).map fun p => p.1 + p.2 := by
  rw [sup_convolution_equals_finset_sum, eq_map_sum]
theorem sup_convolution_degree_inequality (deg : L → ℝ) (h0 : deg ⊥ = 0) (sup : ∀ a b, deg a + deg b ≤ deg (a ⊔ b) + deg (a ⊓ b))
    {x y : step_function_structure_entropy_decomposition_determinant L} (hx : (Set.range x.step).Finite) (hy : (Set.range y.step).Finite) :
    degree_integral_orthogonal_pair_lattice_steps deg x + degree_integral_orthogonal_pair_lattice_steps deg y ≤ degree_integral_orthogonal_pair_lattice_steps deg (x ⊞₂ y) := by
  rw [sup_convolution_equals_finset_sum]
  exact degree_subadditivity_sum deg ⊤ h0 (fun a _ b _ => sup a b) hx hy (fun _ => trivial) fun _ => trivial
theorem clamp_operator_lipschitz (A : ℝ≥0) : LipschitzWith 1 (is_unit_dilation A : step_function_structure_entropy_decomposition_determinant L → step_function_structure_entropy_decomposition_determinant L) := inner_product_integral_identities.clamp_operator_lipschitz A
theorem clamp_operator_dist_sq (A : ℝ≥0) (x : step_function_structure_entropy_decomposition_determinant L) : dist x (x.is_unit_dilation A) ^ 2 = ∫ a, (max (|a| - A) 0) ^ 2 ∂x.C_measure_equals :=
  inner_product_integral_identities.clamp_operator_dist_sq A x
theorem floor_shift_dist_bound {δ θ : ℝ} (hδ : 0 < δ) (x : step_function_structure_entropy_decomposition_determinant L) : dist x (x.is_unit_modulation δ θ hδ) ≤ δ * √(top_val L) :=
  inner_product_integral_identities.floor_shift_dist_bound hδ x
theorem deg_sum_sublattice_bound (deg : L → ℝ) (P : Sublattice L) (h0 : deg ⊥ = 0)
    (sup : ∀ a ∈ P, ∀ b ∈ P, deg a + deg b ≤ deg (a ⊔ b) + deg (a ⊓ b)) {x y : step_function_structure_entropy_decomposition_determinant L}
    (hx : (Set.range x.step).Finite) (hy : (Set.range y.step).Finite) (hx' : ∀ a, x.step a ∈ P)
    (hy' : ∀ a, y.step a ∈ P) :
    degree_integral_orthogonal_pair_lattice_steps deg x + degree_integral_orthogonal_pair_lattice_steps deg y ≤ degree_integral_orthogonal_pair_lattice_steps deg (x ⊞₂ y) ∧ ∀ a, (x ⊞₂ y).step a ∈ P := by
  rw [sup_convolution_equals_finset_sum]
  exact ⟨degree_subadditivity_sum deg P h0 sup hx hy hx' hy', step_in_sublattice hx hx' hy'⟩
theorem join_monotone {x x' y y' : step_function_structure_entropy_decomposition_determinant L} (h : x ≤ x') (h' : y ≤ y') : x ⊞₂ y ≤ x' ⊞₂ y' := by
  rw [sup_convolution_equals_finset_sum, sup_convolution_equals_finset_sum]; exact inner_product_integral_identities.convolution_monotone h h'
theorem indep_pairing_additive (x y : step_function_structure_entropy_decomposition_determinant L) : joint_step_measure x (x ⊞₂ y) = (joint_step_measure x y).map fun p => (p.1, p.1 + p.2) := by
  rw [sup_convolution_equals_finset_sum, map_sum_coordinates]
theorem join_const_eq_shift (x : step_function_structure_entropy_decomposition_determinant L) (c : ℝ) : x ⊞₂ const c = x.is_unit_translation c := by rw [sup_convolution_equals_finset_sum, inner_product_integral_identities.const_step_eq_add]
theorem shift_join_commute (x y : step_function_structure_entropy_decomposition_determinant L) (c : ℝ) : x.is_unit_translation c ⊞₂ y = (x ⊞₂ y).is_unit_translation c := by
  rw [sup_convolution_equals_finset_sum, sup_convolution_equals_finset_sum, inner_product_integral_identities.step_const_eq_shift]
theorem comp_add_distributive_orthogonal_pair_lattice_steps (φ ψ : ℝ → ℝ) (hφ : chain_threshold_structure φ) (hψ : chain_threshold_structure ψ) (h : chain_threshold_structure (φ + ψ)) (x : step_function_structure_entropy_decomposition_determinant L) :
    comp φ hφ x ⊞₂ comp ψ hψ x = comp (φ + ψ) h x := by rw [sup_convolution_equals_finset_sum, inner_product_integral_identities.comp_add_distributive_inner_product_integral_identities]
theorem comp_add_join_right (φ ψ : ℝ → ℝ) (hφ : chain_threshold_structure φ) (hψ : chain_threshold_structure ψ) (h : chain_threshold_structure (φ + ψ)) (V x : step_function_structure_entropy_decomposition_determinant L) :
    comp φ hφ V ⊞₂ (comp ψ hψ V ⊞₂ x) = comp (φ + ψ) h V ⊞₂ x := by
  rw [sup_convolution_equals_finset_sum, sup_convolution_equals_finset_sum, sup_convolution_equals_finset_sum, inner_product_integral_identities.comp_add_shifted]
theorem comp_id_eq_self_orthogonal_pair_lattice_steps (h : chain_threshold_structure id) (x : step_function_structure_entropy_decomposition_determinant L) : comp id h x = x := inner_product_integral_identities.comp_id_eq_self_orthogonal_pair_lattice_steps h x
theorem scalar_mul_eq_comp (t : ℝ≥0) (h : chain_threshold_structure fun a => t * a) (x : step_function_structure_entropy_decomposition_determinant L) : t • x = comp _ h x := inner_product_integral_identities.scale_eq_comp t h x
theorem clamp_eq_comp (A : ℝ≥0) (h : chain_threshold_structure fun a => max (-A) (min A a)) (x : step_function_structure_entropy_decomposition_determinant L) : is_unit_dilation A x = comp _ h x :=
  inner_product_integral_identities.clamp_eq_comp A h x
theorem dist_comp_sq_integral (φ ψ : ℝ → ℝ) (hφ : chain_threshold_structure φ) (hψ : chain_threshold_structure ψ) (x : step_function_structure_entropy_decomposition_determinant L) :
    dist (comp φ hφ x) (comp ψ hψ x) ^ 2 = ∫ a, (φ a - ψ a) ^ 2 ∂x.C_measure_equals := inner_product_integral_identities.dist_comp_sq_integral φ ψ hφ hψ x
theorem comp_lipschitz {φ : ℝ → ℝ} (h : chain_threshold_structure φ) {K : ℝ≥0} (hK : LipschitzWith K φ) :
    LipschitzWith K (comp φ h : step_function_structure_entropy_decomposition_determinant L → step_function_structure_entropy_decomposition_determinant L) := inner_product_integral_identities.comp_lipschitz h hK
theorem truncation_tendsto_self (x : step_function_structure_entropy_decomposition_determinant L) : Tendsto (fun A : ℝ≥0 => is_unit_dilation A x) atTop (𝓝 x) := inner_product_integral_identities.truncation_tendsto_self x
theorem dist_bound_via_shift {x y : step_function_structure_entropy_decomposition_determinant L} {δ : ℝ} (hδ : 0 ≤ δ) (h₁ : x ≤ y.is_unit_translation δ) (h₂ : y ≤ x.is_unit_translation δ) :
    dist x y ≤ δ * √(top_val L) := inner_product_integral_identities.dist_bound_via_shift hδ h₁ h₂
theorem closed_le_relation : IsClosed {p : step_function_structure_entropy_decomposition_determinant L × step_function_structure_entropy_decomposition_determinant L | p.1 ≤ p.2} := inner_product_integral_identities.closed_le_relation
theorem closed_step_preimage {S : Set L} (hS : valued_lattice.epsilon_closure S ⊆ S) : IsClosed {x : step_function_structure_entropy_decomposition_determinant L | ∀ a, x.step a ∈ S} :=
  inner_product_integral_identities.closed_step_preimage hS
end step_function_structure_entropy_decomposition_determinant

end entropy_decomposition_determinant
