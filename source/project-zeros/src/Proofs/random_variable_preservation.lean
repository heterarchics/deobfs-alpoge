module
public import Proofs.cone_approximation_error
public import Proofs.weighted_sum_construction_3
import Proofs.independent_family_props

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.normalization_structure.weight_property_preservation
open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.normalization_structure

theorem pair_inclusion_preserves_property {m N : ℕ} [NeZero N] {E : product_finite_type → Unit × Fin (m + 1) → ZMod N} (hE : uniform_random_variable E) :
    uniform_random_variable fun o (i : Fin (m + 1)) => E o ((), i) := by
  have h := independent_family_measure.indep_equiv_map hE ((Equiv.uniqueProd (Fin (m + 1)) Unit).arrowCongr (Equiv.refl (ZMod N)))
  convert h using 1
  funext o i
  simp [Equiv.arrowCongr_apply, Equiv.uniqueProd]

theorem snd_projection_preserves_property {m N : ℕ} [NeZero N] {E : product_finite_type → Fin (m + 1) → ZMod N} (hE : uniform_random_variable E) :
    uniform_random_variable fun o (α : Unit × Fin (m + 1)) => E o α.2 := by
  have h := independent_family_measure.indep_equiv_map hE
    ((Equiv.uniqueProd (Fin (m + 1)) Unit).symm.arrowCongr (Equiv.refl (ZMod N)))
  convert h using 1
  funext o α
  simp [Equiv.arrowCongr_apply, Equiv.uniqueProd]

theorem difference_preserves_property_weight_property_preservation {m N : ℕ} [NeZero N] {E E' : product_finite_type → Fin (m + 1) → ZMod N} (hE : uniform_random_variable (shifted_pair E E')) :
    uniform_random_variable (shifted_pair (fun o (α : Unit × Fin (m + 1)) => E o α.2) fun o (α : Unit × Fin (m + 1)) => E' o α.2) := by
  have h := independent_family_measure.indep_equiv_map hE
    (((Equiv.uniqueProd (Fin (m + 1)) Unit).symm.arrowCongr (Equiv.refl (ZMod N))).prodCongr
      ((Equiv.uniqueProd (Fin (m + 1)) Unit).symm.arrowCongr (Equiv.refl (ZMod N))))
  convert h using 1
  funext o
  simp only [shifted_pair, Equiv.prodCongr_apply, Prod.map]
  refine Prod.ext ?_ ?_ <;> funext α <;> simp [Equiv.arrowCongr_apply, Equiv.uniqueProd]

theorem approximation_error_bound_weight_property_preservation {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {n r : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n) {ϖ : ℝ≥0} (hϖ : 0 < ϖ) (g : Parameters)
    (f : ℕ → ℕ) (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) (h_aeval_in_p_2 : r < (P : ℕ)) (h_bdd_support : truncation_cone_approximation.bounded_support_function (P : ℕ) n ϖ (weighted_sum_over_partition g f))
    {δ : ℝ} (h_delta_nonneg_3 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (h_degree_bound_13 : ∀ k ≤ r, approx_pair_shift_probabilistic_independence_bounds_2 δ (build_cone_element_from_a (w := w) n (truncation_cone_approximation.index_shift_operator r k (truncation_cone_approximation.shifted_threshold_coefficient r (r - k) k (weighted_sum_over_partition g f))) P)
      (build_W_prime_M_F_from_E n ϖ r 0 g f P))
    (h0 : ∀ E : product_finite_type → Unit × Fin (r + 1) → ZMod ((P : ℕ) ^ n), uniform_random_variable E → norm_from_origin (proj_onto_set (build_W_prime_M_F_from_E (w := w) n ϖ r 0 g f P E)) ≤ δ)
    {E : product_finite_type → Unit × Fin (r + 1) → ZMod ((P : ℕ) ^ n)} (hE : uniform_random_variable E) :
    dist (build_W_prime_M_F_from_E n ϖ r 0 g f P E) (build_cone_element_from_a (w := w) n (truncation_cone_approximation.taylor_coefficient_matrix r (weighted_sum_over_partition g f)) P E) ≤
      100 * (r + 1) * (δ + √(δ * (r * √((r + 1) * n * Real.log (P : ℕ)) +
        r * √((r + 1) * n * Real.log (P : ℕ)) + r + 1))) := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  set E' : product_finite_type → Fin (r + 1) → ZMod ((P : ℕ) ^ n) := fun o i => E o ((), i) with h_e_def
  have h_k_exists_2 : uniform_random_variable E' := pair_inclusion_preserves_property hE
  have h_pairwise_indep : ∀ k ≤ r, approx_pair_shift_probabilistic_independence_bounds_2 δ (additive_combinatorics_sieve.Cone.cone_module_from_family (w.sys P h7) n (truncation_cone_approximation.index_shift_operator r k (truncation_cone_approximation.shifted_threshold_coefficient r (r - k) k (weighted_sum_over_partition g f))))
      (truncation_cone_approximation.weighted_average_moment_function (w.sys P h7) n ϖ r 0 (weighted_sum_over_partition g f)) := by
    intro k hk E₁ E₂ h12
    have h := h_degree_bound_13 k hk (fun o α => E₁ o α.2) (fun o α => E₂ o α.2) (difference_preserves_property_weight_property_preservation h12)
    simp only [build_cone_element_from_a, build_W_prime_M_F_from_E, dif_pos h7] at h
    exact h
  have k_nonneg : ∀ F : product_finite_type → Fin (r + 1) → ZMod ((P : ℕ) ^ n), uniform_random_variable F →
      norm_from_origin (proj_onto_set (truncation_cone_approximation.weighted_average_moment_function (w.sys P h7) n ϖ r 0 (weighted_sum_over_partition g f) F)) ≤ δ := by
    intro F hF
    have h := h0 (fun o α => F o α.2) (snd_projection_preserves_property hF)
    simp only [build_W_prime_M_F_from_E, dif_pos h7] at h
    exact h
  have hres := spectral_character_approximation.normalization_structure.galois_compositum_lift.cone_approximation_error_bound_polynomial_approximation_core (w.sys P h7) w.rational_linear_map_integrality h7 hr h_aeval_in_p_2 hn hϖ h_bdd_support h_delta_nonneg_3 hδ1 h_pairwise_indep k_nonneg h_k_exists_2
  have hF : norm_from_origin (kernel_quotient_path_construction (w.core P).W' E') ^ 2 = (r + 1) * n * Real.log (P : ℕ) := by
    rw [norm_sq_W_eq_H h_k_exists_2.1, h_k_exists_2.H, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    push_cast
    rw [Real.log_pow, Real.log_pow]
    push_cast
    ring
  have hF' : norm_from_origin (kernel_quotient_path_construction (w.core P).W' E') = √((r + 1) * n * Real.log (P : ℕ)) := by
    rw [← hF, Real.sqrt_sq (norm_nonneg_normed_cone_structure_3 _)]
  simp only [build_W_prime_M_F_from_E, build_cone_element_from_a, dif_pos h7]
  rw [hF'] at hres
  exact hres

end spectral_character_approximation.normalization_structure.weight_property_preservation
