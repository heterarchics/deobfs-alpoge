import Proofs.padic_height_step_bounds
import Proofs.log_weighted_prime_sums
import Proofs.flow_level_set_properties
import Proofs.translated_set_distance

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.global_zeta_properties
open entropy_decomposition_determinant entropy_decomposition_determinant.adelic_structure normed_smul_metric_space valued_lattice
open entropy_decomposition_determinant.measure_minkowski_constructions.mirror_pair_structure (support_function_set)

theorem quantity_monotone_in_phi {A : adelic_structure} (ℓ : Nat.Primes) {φ φ' : ℝ} (hφ : 0 ≤ φ) (h : φ ≤ φ')
    (U U' : A.M.Sub Unit) : translated_relation_scaled_measure.rel_translated_distance ℓ φ U U' ≤ translated_relation_scaled_measure.rel_translated_distance ℓ φ' U U' :=
  ENNReal.toReal_mono (translated_relation_scaled_measure.rel_shift_finite (A.approx_dual_basis ℓ U).1.2.1 (hφ.trans h) _)
    ((A.pl ℓ).T.rel_antimono_right _ (flow_shift_convergence.shift_antitone_shifted_submodule_shift_2 h _))

theorem prime_not_in_support {q : Nat.Primes} {m : ℕ} (h : ¬ (q : ℕ) ∣ m) : q ∉ support_function_set m := fun hq =>
  h (Nat.dvd_of_mem_primeFactors (Finset.mem_subtype.1 hq))

theorem log_sum_bound_group_action_invariance {A : adelic_structure} (d : entropy_structure A) (q : Nat.Primes) {U U' : A.M.Sub Unit} (hU : A.sub_module_closure_inductive U)
    (hU' : A.sub_module_closure_inductive U') {s : Finset Nat.Primes} (hs : q ∉ s) :
    ∑ ℓ ∈ s, Real.log ℓ * A.prime_join_defect ℓ U U' ≤ prime_excluded_weighted_sum_group_action_invariance A q U U' := by
  have h : Real.log q * A.prime_join_defect q U U' + ∑ ℓ ∈ s, Real.log ℓ * A.prime_join_defect ℓ U U' ≤
      ∑' ℓ : Nat.Primes, Real.log ℓ * A.prime_join_defect ℓ U U' := by
    have h' := (translated_relation_scaled_measure.prime_log_weighted_summable d hU hU').sum_le_tsum (insert q s) fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
    rw [Finset.sum_insert hs] at h'
    exact h'
  unfold prime_excluded_weighted_sum_group_action_invariance strong_approximation_and_wronskian_axioms_bundle.full_log_weighted_sum
  linarith

theorem log_m_phi_lower_bound_group_action_invariance_2 {A : adelic_structure} (d : entropy_structure A) {m : ℕ} {φ : ℝ} (hφ : 0 ≤ φ) {U U' : A.M.Sub Unit}
    (hU : A.sub_module_closure_inductive U) (hU' : A.sub_module_closure_inductive U') :
    Real.log m * φ * rel U U' - strong_approximation_and_wronskian_axioms_bundle.truncated_log_weighted_sum A m φ U U' ≤ ∑ ℓ ∈ support_function_set m, Real.log ℓ * A.prime_join_defect ℓ U U' := by
  rw [sub_le_iff_le_add', strong_approximation_and_wronskian_axioms_bundle.log_factorization_decomposition.log_factorization_decomposition_rational_projection_lattice_bounds_2]
  simp only [strong_approximation_and_wronskian_axioms_bundle.truncated_log_weighted_sum, ← Finset.sum_add_distrib, ← mul_add]
  exact strong_approximation_and_wronskian_axioms_bundle.log_factorization_decomposition.sum_log_weighted_monotone fun ℓ =>
    translated_relation_scaled_measure.rel_le_dist_plus_overlap ℓ d (strong_approximation_and_wronskian_axioms_bundle.log_factorization_decomposition.factorization_weight_nonneg hφ ℓ) hU hU'

theorem hecke_relation_implies_algebraicity_holds : valuation_power_ratio := by
  intro A d q U U' hU hU'
  refine ⟨fun m φ φ' hφ hle => ?_, fun m φ V hφ hq => ?_, fun ι _ m φ hφ hq hcop => ?_⟩
  · unfold strong_approximation_and_wronskian_axioms_bundle.truncated_log_weighted_sum
    exact strong_approximation_and_wronskian_axioms_bundle.log_factorization_decomposition.sum_log_weighted_monotone fun ℓ => quantity_monotone_in_phi ℓ (strong_approximation_and_wronskian_axioms_bundle.log_factorization_decomposition.factorization_weight_nonneg hφ ℓ)
      (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _)) U U'
  · have hs := log_sum_bound_group_action_invariance d q hU hU' (prime_not_in_support hq)
    have hsup : strong_approximation_and_wronskian_axioms_bundle.truncated_log_weighted_sum A m φ (U ⊔ U') V ≤
        strong_approximation_and_wronskian_axioms_bundle.truncated_log_weighted_sum A m φ U V + strong_approximation_and_wronskian_axioms_bundle.truncated_log_weighted_sum A m φ U' V + ∑ ℓ ∈ support_function_set m, Real.log ℓ * A.prime_join_defect ℓ U U' := by
      simp only [strong_approximation_and_wronskian_axioms_bundle.truncated_log_weighted_sum, ← Finset.sum_add_distrib, ← mul_add]
      exact strong_approximation_and_wronskian_axioms_bundle.log_factorization_decomposition.sum_log_weighted_monotone fun ℓ =>
        translated_relation_scaled_measure.dist_sup_bound ℓ d (strong_approximation_and_wronskian_axioms_bundle.log_factorization_decomposition.factorization_weight_nonneg hφ ℓ) hU hU' V
    have hinf : strong_approximation_and_wronskian_axioms_bundle.truncated_log_weighted_sum A m φ V (U ⊓ U') ≤
        strong_approximation_and_wronskian_axioms_bundle.truncated_log_weighted_sum A m φ V U + strong_approximation_and_wronskian_axioms_bundle.truncated_log_weighted_sum A m φ V U' + ∑ ℓ ∈ support_function_set m, Real.log ℓ * A.prime_join_defect ℓ U U' := by
      simp only [strong_approximation_and_wronskian_axioms_bundle.truncated_log_weighted_sum, ← Finset.sum_add_distrib, ← mul_add]
      exact strong_approximation_and_wronskian_axioms_bundle.log_factorization_decomposition.sum_log_weighted_monotone fun ℓ =>
        translated_relation_scaled_measure.dist_inf_bound_translated_relation_scaled_measure ℓ d (strong_approximation_and_wronskian_axioms_bundle.log_factorization_decomposition.factorization_weight_nonneg hφ ℓ) hU hU' V
    exact ⟨by linarith, by linarith⟩
  · classical
    have disjoint_spans_preserved : Set.PairwiseDisjoint (↑(Finset.univ : Finset ι)) fun f => support_function_set (m f) := fun f _ f' _ ne =>
      Finset.disjoint_left.2 fun ℓ hℓ h_mem_prime_factors => Finset.disjoint_left.1 (hcop ne).disjoint_primeFactors
        (Finset.mem_subtype.1 hℓ) (Finset.mem_subtype.1 h_mem_prime_factors)
    have hq' : q ∉ Finset.univ.biUnion fun f => support_function_set (m f) := by
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists]
      exact fun f => prime_not_in_support (hq f)
    refine (Finset.sum_le_sum fun f _ => log_m_phi_lower_bound_group_action_invariance_2 d (hφ f) hU hU').trans ?_
    rw [← Finset.sum_biUnion disjoint_spans_preserved]
    exact log_sum_bound_group_action_invariance d q hU hU' hq'

end bounded_height_framework.E.global_zeta_properties
