module
public import Proofs.weighted_sum_construction_3
public import Proofs.complexity_bound_proof
public import Proofs.additive_combinatorics_sieve_11
public import Proofs.cone_volume_transfer
public import Proofs.lagrange_truncation_bound
public import Proofs.cone_volume_truncation
public import Proofs.shear_matrix_equidistribution

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.normalization_structure.unit_product_fin_equiv

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter spectral_character_approximation.normalization_structure

def fin_succ_equiv_unit_prod_fin_succ (m : ℕ) (R : Type) : (Fin (m + 1) → R) ≃ (Unit × Fin (m + 1) → R) where
  toFun v x := v x.2
  invFun u i := u ((), i)
  left_inv _ := rfl
  right_inv _ := funext fun _ => rfl

theorem equiv_invariance_under_unit_reindexing {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {P : Nat.Primes} [Fact (P : ℕ).Prime] {n m : ℕ} {δ : ℝ}
    {X Y : (product_finite_type → Fin (m + 1) → ZMod ((P : ℕ) ^ n)) → (w.core P).W'.M.F}
    (h : approx_pair_shift_probabilistic_independence_bounds_2 δ (fun E : product_finite_type → Unit × Fin (m + 1) → ZMod ((P : ℕ) ^ n) => X fun o i => E o ((), i))
      (fun E => Y fun o i => E o ((), i))) : approx_pair_shift_probabilistic_independence_bounds_2 δ X Y := by
  intro E E' hU
  have hU' := matrix_word_data.composition_preserves_property_predicate_height_bounds
    (matrix_word_data.equiv_is_valid ((fin_succ_equiv_unit_prod_fin_succ m (ZMod ((P : ℕ) ^ n))).prodCongr (fin_succ_equiv_unit_prod_fin_succ m (ZMod ((P : ℕ) ^ n))))) _ hU
  have key := h (fun o => fin_succ_equiv_unit_prod_fin_succ m (ZMod ((P : ℕ) ^ n)) (E o)) (fun o => fin_succ_equiv_unit_prod_fin_succ m (ZMod ((P : ℕ) ^ n)) (E' o)) hU'
  exact key

end spectral_character_approximation.normalization_structure.unit_product_fin_equiv

namespace spectral_character_approximation.normalization_structure.sieve_measure_construction
open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter spectral_character_approximation.normalization_structure

theorem equivalence_composition_with_polynomial_maps {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {n : ℕ} {ϖ : ℝ≥0} {g : Parameters} {f : ℕ → ℕ} {r m k i₀ kl uniform_zero_bound : ℕ}
    (main_conjunction_third_group_holds : m + k = r) (hrn : r ≤ n) {P : Nat.Primes} [Fact (P : ℕ).Prime] (h7 : 7 ≤ (P : ℕ)) (h_aeval_in_p_2 : r < (P : ℕ)) (hn : 1 ≤ n)
    (hϖ : 0 < ϖ) (hB : truncation_cone_approximation.bounded_support_function P n ϖ (weighted_sum_over_partition g f)) (h_pow_bound_20 : ∀ i, f i ≠ 0 → i₀ ≤ i ∧ i < i₀ + uniform_zero_bound)
    {δ : ℝ} (hδ : 0 ≤ δ) (h : approx_pair_shift_probabilistic_independence_bounds_2 δ (build_W_prime_M_F_from_E n ϖ m k g f P) (build_cone_element_from (w := w) r m k n g i₀ kl uniform_zero_bound P)) :
    approx_pair_shift_probabilistic_independence_bounds_2 (√(4 * δ * √(cone_pairing_sum P n (truncation_cone_approximation.shifted_threshold_coefficient r m k (weighted_sum_over_partition g f)) (truncation_cone_approximation.shifted_threshold_coefficient r m k (weighted_sum_over_partition g f)))))
      (build_cone_element_from_a (w := w) n (truncation_cone_approximation.index_shift_operator r k (truncation_cone_approximation.shifted_threshold_coefficient r m k (weighted_sum_over_partition g f))) P)
      (fun E => build_W_prime_M_F_from_E n ϖ m k g f P (restrict_fin_range k m E)) := by
  have h' : approx_pair_shift_probabilistic_independence_bounds_2 δ (fun E : product_finite_type → Unit × Fin (m + 1) → ZMod ((P : ℕ) ^ n) =>
      truncation_cone_approximation.weighted_average_moment_function (w.sys P h7) n ϖ m k (weighted_sum_over_partition g f) fun o i => E o ((), i))
      (fun E => additive_combinatorics_sieve.Cone.cone_module_from_family (w.sys P h7) n (make_tuple r m k n g i₀ kl uniform_zero_bound) fun o i => E o ((), i)) := by
    intro E E' hU
    have key := h E E' hU
    simp only [build_W_prime_M_F_from_E, build_cone_element_from, dif_pos h7] at key
    exact key
  have hD := truncated_cone_transfer.cone_volume_transfer_inequality (w := w) main_conjunction_third_group_holds hrn h7 hn hϖ hB h_pow_bound_20 hδ (unit_product_fin_equiv.equiv_invariance_under_unit_reindexing h')
  have hC := truncation_lagrange_interpolation.cone_bound_preserved_under_truncation (w := w) main_conjunction_third_group_holds h7 h_aeval_in_p_2 (truncation_cone_approximation.of_truncation_cone_approximation hB) hD
  simp only [build_W_prime_M_F_from_E, dif_pos h7]
  exact hC

end spectral_character_approximation.normalization_structure.sieve_measure_construction
