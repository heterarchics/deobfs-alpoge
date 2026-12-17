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
    (hoff : D.bounded_prime_predicate (matrix_to_pair g)) (ξ : ℝ≥0) (hξ : (k : ℝ) - 2 ≤ ξ) (h0 : ξ ≠ 0) (c : step_function_structure_matrix_step_filtration_foundations M) :
    D.prime_power_vanishing.cofinite_limit_distance c / ξ ≤ c.derivation_image g (ξ⁻¹ • D.prime_power_vanishing.box_sum_over_finite_set (matrix_to_pair g)) :=
  growth_bound_structure.dual_norm_bound (hg := hg) (D := D) (hk := hk) (hoff := hoff) (hξ := hξ) (h0 := h0) c
theorem matrix_entry_bound_conjTranspose (hM : M.lift_sum_formula = 1) (D : matrix_step_function_data_structure M k) (hk : 2 ≤ k) (g : Matrix (Fin 2) (Fin 2) K) (hg : g.det ≠ 0)
    (hoff : D.bounded_prime_predicate (-g 0 1, g 0 0)) (ξ : ℝ≥0) (hξ : (k : ℝ) - 2 ≤ ξ) (h0 : ξ ≠ 0) (z' : M.F) (R' : ℕ)
    (hz : is_step_function_matrix_step_filtration_foundations z' R') : let x := (D.box_sum_over_finite_set (-g 0 1, g 0 0)).is_rat_of
    p_adic_norm_formula x ^ 2 / ξ - dist z'.is_rat_of (ξ⁻¹ • x) * p_adic_norm_formula x ≤
      (D.h hM).local_energy_density g z' R' - z'.step_mean * ∑ v, (D.z v).step_mean := by
  intro x
  have last_component_5 : D.prime_power_vanishing.box_sum_over_finite_set (matrix_to_pair g) = D.box_sum_over_finite_set (-g 0 1, g 0 0) := D.step_id_on_valid hoff
  have h_sieve_weight_2 : (D.prime_power_vanishing.box_sum_over_finite_set (matrix_to_pair g)).step_mean = ∑ v, (D.z v).step_mean := D.equals_sum hoff.1
  have key := growth_bound_structure.quadratic_lower_bound_polynomial_basis_filtration_scaling (hg := hg) (D := D) (hk := hk) (hoff := hoff) (hξ := hξ) (h0 := h0) hM z'
  rw [step_function_structure_matrix_step_filtration_foundations.c_trunc_eq_c_finite hg _ hz, h_sieve_weight_2, last_component_5] at key
  change _ ≤ D.prime_power_vanishing.local_energy_density g z' R' - _
  linarith
theorem volume_scaling_under_field_homomorphism (Λ : chain_threshold_structure K) (D D' : matrix_step_function_data_structure M k) (hg : ∀ v a, D.g v 0 a = Λ.φ (D'.g v 0 a))
    (hz : ∀ v, D'.z v = (Λ.q : ℝ≥0) • D.z v) (p : K × K) (hp : p ≠ 0) :
    D'.prime_power_vanishing.box_sum_over_finite_set p = (Λ.q : ℝ≥0) • D.prime_power_vanishing.box_sum_over_finite_set (Λ.φ p.1, Λ.φ p.2) := by
  simpa only [Λ.germ_limit_hom_eq_iff_eventually] using
    growth_bound_structure.scaling_relation_no_R (growth_bound_structure.q_property_holds Λ) D D' (fun v a => (hg v a).trans (Λ.germ_limit_hom_eq_iff_eventually _)) hz hp
theorem main_conclusion_under_induction (P i : ℕ) [Fact P.Prime] [CharP K P] [PerfectRing K P] (D D' : matrix_step_function_data_structure M k) (p : K × K) (hp : p ≠ 0)
    (hg : ∀ v a, D.g v 0 a = D'.g v 0 a ^ P ^ i) (hz : ∀ v, D'.z v = ((P : ℝ≥0) ^ i) • D.z v) :
    D'.prime_power_vanishing.box_sum_over_finite_set p = ((P : ℝ≥0) ^ i) • D.prime_power_vanishing.box_sum_over_finite_set (p.1 ^ P ^ i, p.2 ^ P ^ i) := by
  rw [growth_bound_structure.scaling_relation_no_R (growth_bound_structure.prime_power_char_p (K := K) P i) D D' hg
    (fun v => by rw [hz v]; push_cast; rfl) hp]
  push_cast
  rfl
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
