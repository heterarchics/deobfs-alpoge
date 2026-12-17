module

public import Proofs.step_filtration_morphism
import Proofs.hasse_deriv_submodule_bound
import Proofs.shift_scaling_norm_identities
import Proofs.filtration_qth_power_scaling

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace matrix_step_filtration_foundations
variable {K : Type} [Field K] [Infinite K] {M : finite_strict_complete_distance.{0} K} {k : ℕ}

theorem cocycle_norm_bound_by_scaled_basis (D : matrix_step_function_data_structure M k) (hk : 2 ≤ k) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    (hoff : D.exists_nonvanishing_homogeneous (matrix_to_pair g)) (ξ : ℝ≥0) (hξ : (k : ℝ) - 2 ≤ ξ) (h0 : ξ ≠ 0) (c : step_function_structure_matrix_step_filtration_foundations M) :
    D.horner_eval.cofinite_limit_distance c / ξ ≤ c.congruence_bound g (ξ⁻¹ • D.horner_eval.ef (matrix_to_pair g)) := pair_valuation_existence.cocycle_norm_bound_by_scaled_basis hg D hk hoff hξ h0 c
theorem bound_card_product_function_space (hM : M.top_val = 1) (D : matrix_step_function_data_structure M k) (hk : 2 ≤ k) (g : Matrix (Fin 2) (Fin 2) K) (hg : g.det ≠ 0)
    (hoff : D.exists_nonvanishing_homogeneous (-g 0 1, g 0 0)) (ξ : ℝ≥0) (hξ : (k : ℝ) - 2 ≤ ξ) (h0 : ξ ≠ 0) (z' : M.F) (R' : ℕ)
    (hz : is_step_function_matrix_step_filtration_foundations z' R') : let x := (D.ef (-g 0 1, g 0 0)).shift_by_neg_mean
    hermitian_norm x ^ 2 / ξ - dist z'.shift_by_neg_mean (ξ⁻¹ • x) * hermitian_norm x ≤
      (D.h hM).local_energy_density g z' R' - z'.step_mean * ∑ v, (D.z v).step_mean := by
  have := pair_valuation_existence.quadratic_bound_on_cocycle_norm hg D hk hoff hξ h0 hM z'
  rw [D.horner_eval.ergodic_avg_eq_finite_c hg hz, matrix_to_pair, D.euclidean_sequence_length_sum hoff.1, D.step_identity_on_valid_points hoff] at this
  exact le_sub_iff_add_le.2 this
theorem norm_scalars_under_field_embedding (Λ : chain_threshold_structure K) (D D' : matrix_step_function_data_structure M k) (hg : ∀ v a, D.g v 0 a = Λ.φ (D'.g v 0 a))
    (hz : ∀ v, D'.z v = (Λ.q : ℝ≥0) • D.z v) (p : K × K) (hp : p ≠ 0) :
    D'.horner_eval.ef p = (Λ.q : ℝ≥0) • D.horner_eval.ef (Λ.φ p.1, Λ.φ p.2) := by
  rw [Λ.phi_j_a_eq_iff_eventually, Λ.phi_j_a_eq_iff_eventually]
  exact pair_valuation_existence.step_map_qth_power_scaling_variant (pair_valuation_existence.q_satisfies_condition Λ) D D' (fun v a => (hg v a).trans (Λ.phi_j_a_eq_iff_eventually _)) hz hp
theorem iterated_frobenius (P i : ℕ) [Fact P.Prime] [CharP K P] [PerfectRing K P] (D D' : matrix_step_function_data_structure M k) (p : K × K) (hp : p ≠ 0)
    (hg : ∀ v a, D.g v 0 a = D'.g v 0 a ^ P ^ i) (hz : ∀ v, D'.z v = ((P : ℝ≥0) ^ i) • D.z v) :
    D'.horner_eval.ef p = ((P : ℝ≥0) ^ i) • D.horner_eval.ef (p.1 ^ P ^ i, p.2 ^ P ^ i) := by
  simpa only [Nat.cast_pow] using pair_valuation_existence.step_map_qth_power_scaling_variant (pair_valuation_existence.prime_power_satisfies_condition P i) D D' hg (by simpa only [Nat.cast_pow] using hz) hp
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
