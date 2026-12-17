import Proofs.bilinear_energy_pairing
import Proofs.entropy_determinant_submodule_degree
import Proofs.matrix_det_submodule_weight
import Proofs.flow_level_set_properties
import Proofs.translated_set_distance
import Proofs.relative_measure_inequalities
import Proofs.truncated_log_sum_bounds

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace multivariate_polynomial_homogeneous.bilinear_lipschitz_energy
open entropy_decomposition_determinant entropy_decomposition_determinant.adelic_structure normed_smul_metric_space
open entropy_decomposition_determinant.measure_minkowski_constructions.mirror_pair_structure (support_function_set)

private theorem log_sum_over_primes_upper_bound {A : adelic_structure} (d : entropy_structure A) (q : Nat.Primes)
    {U U' : A.M.Sub Unit} (hU : A.sub_module_closure_inductive U) (hU' : A.sub_module_closure_inductive U') {s : Finset Nat.Primes} (hs : q ∉ s) :
    ∑ ℓ ∈ s, Real.log ℓ * A.prime_join_defect ℓ U U' ≤ pairing_function A q U U' := by
  have h : ∑ ℓ ∈ insert q s, Real.log ℓ * A.prime_join_defect ℓ U U' ≤ gaussian_prime_sum_bounds.full_log_series A U U' :=
    (translated_relation_scaled_measure.prime_log_weighted_summable d hU hU').sum_le_tsum _ fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  rw [Finset.sum_insert hs] at h
  unfold pairing_function
  linarith

private theorem prime_not_in_prime_factors {q : Nat.Primes} {m : ℕ} (h : ¬ (q : ℕ) ∣ m) : q ∉ support_function_set m :=
  fun hq => h (Nat.dvd_of_mem_primeFactors (Finset.mem_subtype.1 hq))

private theorem log_bound_by_prime_factor_sum {A : adelic_structure} (d : entropy_structure A) {m : ℕ} {φ : ℝ} (hφ : 0 ≤ φ)
    {U U' : A.M.Sub Unit} (hU : A.sub_module_closure_inductive U) (hU' : A.sub_module_closure_inductive U') :
    Real.log m * φ * valued_lattice.rel U U' - gaussian_prime_sum_bounds.truncated_log_sum A m φ U U' ≤
      ∑ ℓ ∈ support_function_set m, Real.log ℓ * A.prime_join_defect ℓ U U' := by
  rw [sub_le_iff_le_add', gaussian_prime_sum_bounds.log_m_factorization_identity]
  simp only [gaussian_prime_sum_bounds.truncated_log_sum, ← Finset.sum_add_distrib, ← mul_add]
  exact gaussian_prime_sum_bounds.sum_monotone_in_function fun ℓ =>
    translated_relation_scaled_measure.rel_le_dist_plus_overlap ℓ d (gaussian_prime_sum_bounds.factorization_nonneg_gaussian_prime_sum_bounds hφ ℓ) hU hU'

theorem main_result_modular_inequality_sub_sup : modular_inequality_sub_sup_bilinear_lipschitz_energy := by
  intro A d q n S T hS hT
  refine ⟨by simpa using log_sum_over_primes_upper_bound d q hS hT (Finset.notMem_empty q), ?_⟩
  have total_coeff_degree := d.deg_submodular_inequality hS hT
  have hb := mul_le_mul_of_nonneg_left (adelic_structure.weight_submodular_inequality_submodule_elimination_and_entropy q d hS hT n) (Real.log_natCast_nonneg q)
  simp only [Fintype.card_unit, Nat.cast_one] at total_coeff_degree
  unfold phi_function pairing_function gaussian_prime_sum_bounds.full_log_series
  linarith

theorem main_result_pairwise_coprime_sum_bound : pairwise_coprime_sum_bound := by
  intro A d q U U' hU hU'
  refine ⟨fun m φ φ' hφ hle => ?_, fun m φ V hφ hq => ?_, fun ι _ m φ hφ hq hcop => ?_⟩
  · exact gaussian_prime_sum_bounds.sum_monotone_in_function fun ℓ =>
      have h_z_ne_zero_2 := gaussian_prime_sum_bounds.factorization_nonneg_gaussian_prime_sum_bounds hφ ℓ
      have hle' : φ * _ ≤ φ' * _ := mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _)
      ENNReal.toReal_mono (translated_relation_scaled_measure.rel_shift_finite (A.approx_dual_basis ℓ U).1.2.1 (h_z_ne_zero_2.trans hle') _)
        ((A.pl ℓ).T.rel_antimono_right _ (flow_shift_convergence.shift_antitone_shifted_submodule_shift_2 hle' _))
  · have hs := log_sum_over_primes_upper_bound d q hU hU' (prime_not_in_prime_factors hq)
    have h_z_ne_zero_2 := gaussian_prime_sum_bounds.factorization_nonneg_gaussian_prime_sum_bounds (m := m) hφ
    have hsup : gaussian_prime_sum_bounds.truncated_log_sum A m φ (U ⊔ U') V ≤ gaussian_prime_sum_bounds.truncated_log_sum A m φ U V +
        gaussian_prime_sum_bounds.truncated_log_sum A m φ U' V +
        ∑ ℓ ∈ support_function_set m, Real.log ℓ * A.prime_join_defect ℓ U U' := by
      simp only [gaussian_prime_sum_bounds.truncated_log_sum, ← Finset.sum_add_distrib, ← mul_add]
      exact gaussian_prime_sum_bounds.sum_monotone_in_function
          fun ℓ => translated_relation_scaled_measure.dist_sup_bound ℓ d (h_z_ne_zero_2 ℓ) hU hU' V
    have hinf : gaussian_prime_sum_bounds.truncated_log_sum A m φ V (U ⊓ U') ≤ gaussian_prime_sum_bounds.truncated_log_sum A m φ V U +
        gaussian_prime_sum_bounds.truncated_log_sum A m φ V U' +
        ∑ ℓ ∈ support_function_set m, Real.log ℓ * A.prime_join_defect ℓ U U' := by
      simp only [gaussian_prime_sum_bounds.truncated_log_sum, ← Finset.sum_add_distrib, ← mul_add]
      exact gaussian_prime_sum_bounds.sum_monotone_in_function
          fun ℓ => translated_relation_scaled_measure.dist_inf_bound_translated_relation_scaled_measure ℓ d (h_z_ne_zero_2 ℓ) hU hU' V
    exact ⟨by linarith, by linarith⟩
  · classical
    have disjoint_spans_preserved : Set.PairwiseDisjoint (Finset.univ : Finset ι) fun f => support_function_set (m f) :=
      fun f _ f' _ ne => Finset.disjoint_left.2 fun ℓ hℓ h_mem_prime_factors =>
        Finset.disjoint_left.1 (hcop ne).disjoint_primeFactors (Finset.mem_subtype.1 hℓ)
          (Finset.mem_subtype.1 h_mem_prime_factors)
    have hq' : q ∉ Finset.univ.biUnion fun f => support_function_set (m f) := by
      simpa using fun f => prime_not_in_prime_factors (hq f)
    refine (Finset.sum_le_sum fun f _ => log_bound_by_prime_factor_sum d (hφ f) hU hU').trans ?_
    rw [← Finset.sum_biUnion disjoint_spans_preserved]
    exact log_sum_over_primes_upper_bound d q hU hU' hq'

end multivariate_polynomial_homogeneous.bilinear_lipschitz_energy
