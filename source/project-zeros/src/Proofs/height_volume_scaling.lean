module
public import Proofs.step_function_transforms
import Proofs.hasse_deriv_bounds
import Proofs.truncation_filtration_scaling
import Proofs.filtration_scaling_relations

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace matrix_step_filtration_foundations
variable {K : Type} [Field K] [Infinite K] {M : finite_strict_complete_distance.{0} K} {k : ℕ}

theorem dual_norm_bound (D : matrix_step_function_data_structure M k) (hk : 2 ≤ k) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    (hoff : D.twisted_all_steps_in_complement (matrix_to_pair g)) (ξ : ℝ≥0) (hξ : (k : ℝ) - 2 ≤ ξ) (h0 : ξ ≠ 0) (c : step_function_structure_matrix_step_filtration_foundations M) :
    D.mk_step_function_data.cofinite_limit_distance c / ξ ≤ c.lipschitz_extension g (ξ⁻¹ • D.mk_step_function_data.support_pair (matrix_to_pair g)) :=
  pair_valuation_existence.dual_norm_bound (hg := hg) (D := D) (hk := hk) (hoff := hoff) (hξ := hξ) (h0 := h0) c
theorem product_bound_theta_110 (hM : M.top_val = 1) (D : matrix_step_function_data_structure M k) (hk : 2 ≤ k) (g : Matrix (Fin 2) (Fin 2) K) (hg : g.det ≠ 0)
    (hoff : D.twisted_all_steps_in_complement (-g 0 1, g 0 0)) (ξ : ℝ≥0) (hξ : (k : ℝ) - 2 ≤ ξ) (h0 : ξ ≠ 0) (z' : M.F) (R' : ℕ)
    (hz : is_step_function_matrix_step_filtration_foundations z' R') : let x := (D.support_pair (-g 0 1, g 0 0)).is_rat_of
    norm_from_origin x ^ 2 / ξ - dist z'.is_rat_of (ξ⁻¹ • x) * norm_from_origin x ≤
      (D.h hM).local_energy_density g z' R' - z'.step_mean * ∑ v, (D.z v).step_mean := by
  intro x
  have last_component_7 : D.mk_step_function_data.support_pair (matrix_to_pair g) = D.support_pair (-g 0 1, g 0 0) := D.step_id_on_valid hoff
  have h_sieve_weight_2 : (D.mk_step_function_data.support_pair (matrix_to_pair g)).step_mean = ∑ v, (D.z v).step_mean := D.equals_sum hoff.1
  have key := pair_valuation_existence.quadratic_lower_bound_polynomial_basis_filtration_scaling (hg := hg) (D := D) (hk := hk) (hoff := hoff) (hξ := hξ) (h0 := h0) hM z'
  rw [step_function_structure_matrix_step_filtration_foundations.c_trunc_eq_c_finite hg _ hz, h_sieve_weight_2, last_component_7] at key
  change _ ≤ D.mk_step_function_data.local_energy_density g z' R' - _
  linarith
theorem volume_scaling_under_field_homomorphism (Λ : chain_threshold_structure K) (D D' : matrix_step_function_data_structure M k) (hg : ∀ v a, D.g v 0 a = Λ.φ (D'.g v 0 a))
    (hz : ∀ v, D'.z v = (Λ.q : ℝ≥0) • D.z v) (p : K × K) (hp : p ≠ 0) :
    D'.mk_step_function_data.support_pair p = (Λ.q : ℝ≥0) • D.mk_step_function_data.support_pair (Λ.φ p.1, Λ.φ p.2) := by
  simpa only [Λ.phi_factorization] using
    pair_valuation_existence.scaling_relation_no_R (pair_valuation_existence.q_property_holds Λ) D D' (fun v a => (hg v a).trans (Λ.phi_factorization _)) hz hp
theorem up_one_order_equiv (P i : ℕ) [Fact P.Prime] [CharP K P] [PerfectRing K P] (D D' : matrix_step_function_data_structure M k) (p : K × K) (hp : p ≠ 0)
    (hg : ∀ v a, D.g v 0 a = D'.g v 0 a ^ P ^ i) (hz : ∀ v, D'.z v = ((P : ℝ≥0) ^ i) • D.z v) :
    D'.mk_step_function_data.support_pair p = ((P : ℝ≥0) ^ i) • D.mk_step_function_data.support_pair (p.1 ^ P ^ i, p.2 ^ P ^ i) := by
  rw [pair_valuation_existence.scaling_relation_no_R (pair_valuation_existence.prime_power_char_p (K := K) P i) D D' hg
    (fun v => by rw [hz v]; push_cast; rfl) hp]
  push_cast
  rfl
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
