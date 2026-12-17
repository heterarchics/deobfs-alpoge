module

public import Proofs.iterated_sequence_build
public import Proofs.galois_field_decomposition
public import Proofs.weighted_indicator_integral
public import Proofs.weighted_sum_step_decomposition

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable (E : main_structure_spectral_character_approximation L)

theorem weighted_sum_identity_diophantine_approximation_main_10 (σ : (L ≃ₐ[ℚ] L) × ℕ → ℕ → ℝ) {m F : ℕ} (hF : F ≤ m) (h0 : ∀ V j, 0 ≤ σ V j)
    (h1 : ∀ V j, σ V j ≤ E.A) :
    (E.A : ℝ) * automorphism_family_weight m (E.weighted_step_function (E.multi_pair_truncation σ F)) = ∑ V ∈ E.product_of_G, E.eta_times_n1_minus_one * ∑ j ∈ Finset.range F, σ V j := by
  classical
  have hind : ∀ j μ, (E.union_of_sets_for_block j).indicator (1 : ℝ → ℝ) μ =
      ∑ t ∈ E.index_block j, (E.g.pairing_map t).indicator (1 : ℝ → ℝ) μ := by
    intro j μ
    by_cases h : μ ∈ E.union_of_sets_for_block j
    · obtain ⟨t, ht, hμt⟩ : ∃ t ∈ E.index_block j, μ ∈ E.g.pairing_map t := by
        simpa [union_of_sets_for_block] using h
      rw [Set.indicator_of_mem h, Finset.sum_eq_single t (fun t' _ ht' => Set.indicator_of_notMem
        (Set.disjoint_left.1 (Parameters.disjoint_intervals _ ht'.symm) hμt) _) (fun h' => absurd ht h'),
        Set.indicator_of_mem hμt]
    · rw [Set.indicator_of_notMem h]
      refine (Finset.sum_eq_zero fun t ht => Set.indicator_of_notMem (fun hμ => h ?_) _).symm
      simp only [union_of_sets_for_block, Set.mem_iUnion]
      exact ⟨t, ht, hμ⟩
  have hcard : ∀ j, ((E.index_block j).card : ℝ) = (E.N₁ : ℝ) - 1 := by
    intro j
    have h2 := E.h_n1_lower_bound
    have e : (j + 1) * E.N₁ - 1 - j * E.N₁ = E.N₁ - 1 := by rw [Nat.add_mul, one_mul]; omega
    rw [index_block, Nat.card_Ico, e, Nat.cast_sub (by omega), Nat.cast_one]
  have h_eval_zero_4 : ∀ j, IntegrableOn (fun μ : ℝ => (E.union_of_sets_for_block j).indicator (1 : ℝ → ℝ) μ / μ) (Set.Ioi 0) := by
    intro j
    simp_rw [hind, Finset.sum_div]
    exact integrable_finset_sum _ fun t _ => weighted_indicator_integral.indicator_div_integrable_on_positive_reals E.g t
  have h_finite_set_3 : ∀ j, ∫ μ in Set.Ioi (0 : ℝ), (E.union_of_sets_for_block j).indicator (1 : ℝ → ℝ) μ / μ = E.eta_times_n1_minus_one := by
    intro j
    simp_rw [hind, Finset.sum_div]
    rw [integral_finsetSum _ fun t _ => weighted_indicator_integral.indicator_div_integrable_on_positive_reals E.g t]
    simp_rw [weighted_indicator_integral.indicator_integral_equals_eta]
    rw [Finset.sum_const, nsmul_eq_mul, hcard, eta_times_n1_minus_one]
  have smear_eq_sum_elim : ∀ τ k, ∫ μ in Set.Ioi (0 : ℝ), ((E.weighted_step_function (E.multi_pair_truncation σ F) τ k μ : ℝ≥0) : ℝ) / μ =
      ∑ j ∈ Finset.range E.alg_closure_zmod_p_unitary_approximation_setup, (E.multi_pair_truncation σ F τ j k : ℝ) * E.eta_times_n1_minus_one := by
    intro τ k
    have h : (fun μ : ℝ => ((E.weighted_step_function (E.multi_pair_truncation σ F) τ k μ : ℝ≥0) : ℝ) / μ) = fun μ =>
        ∑ j ∈ Finset.range E.alg_closure_zmod_p_unitary_approximation_setup, (E.multi_pair_truncation σ F τ j k : ℝ) * ((E.union_of_sets_for_block j).indicator (1 : ℝ → ℝ) μ / μ) := by
      funext μ
      simp only [weighted_step_function, NNReal.coe_sum, NNReal.coe_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [weighted_indicator_integral.nnreal_indicator_coeq, mul_div_assoc]
    rw [h, integral_finsetSum _ fun j _ => (h_eval_zero_4 j).const_mul _]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, h_finite_set_3]
  have hθ : ∀ τ j k, (E.A : ℝ) * (E.multi_pair_truncation σ F τ j k : ℝ) =
      if j < E.alg_closure_zmod_p_unitary_approximation_setup ∧ E.galois_action_shift (τ, j) = (τ, j) ∧ k < F then σ (τ, j) k else 0 := by
    intro τ j k
    unfold multi_pair_truncation
    split_ifs with h
    · rw [Real.coe_toNNReal _ (div_nonneg (h0 _ _) E.A.coe_nonneg)]
      rcases eq_or_ne (E.A : ℝ) 0 with hA | hA
      · have h_coeff_eq_5 := h1 (τ, j) k
        rw [hA] at h_coeff_eq_5 ⊢
        rw [zero_mul]
        linarith [h0 (τ, j) k]
      · field_simp
    · simp
  have hfix : ∀ x : (L ≃ₐ[ℚ] L) × ℕ, x.2 < E.alg_closure_zmod_p_unitary_approximation_setup →
      E.galois_action_shift (E.galois_action_shift x) = E.galois_action_shift x ∧ (E.galois_action_shift x).2 < E.alg_closure_zmod_p_unitary_approximation_setup := by
    rintro ⟨τ', j'⟩ hj'
    have hm := E.m_one_ge_one
    have h1 := Nat.mod_add_div (E.alg_closure_zmod_p_unitary_approximation_setup - 1 - j') E.m₁
    have h2 := Nat.mod_lt (E.alg_closure_zmod_p_unitary_approximation_setup - 1 - j') (by omega : 0 < E.m₁)
    rw [mul_comm] at h1
    have transition_matrix_existence : (E.alg_closure_zmod_p_unitary_approximation_setup - 1 - (j' + (E.alg_closure_zmod_p_unitary_approximation_setup - 1 - j') / E.m₁ * E.m₁)) / E.m₁ = 0 :=
      Nat.div_eq_of_lt (by simp only at hj'; omega)
    refine ⟨?_, ?_⟩
    · show (E.dual_pair_condition_orthogonal_partial_sums_bilinear_forms⁻¹ ^ ((E.alg_closure_zmod_p_unitary_approximation_setup - 1 - (j' + (E.alg_closure_zmod_p_unitary_approximation_setup - 1 - j') / E.m₁ * E.m₁)) / E.m₁) *
          (E.dual_pair_condition_orthogonal_partial_sums_bilinear_forms⁻¹ ^ ((E.alg_closure_zmod_p_unitary_approximation_setup - 1 - j') / E.m₁) * τ'),
          j' + (E.alg_closure_zmod_p_unitary_approximation_setup - 1 - j') / E.m₁ * E.m₁ + (E.alg_closure_zmod_p_unitary_approximation_setup - 1 - (j' + (E.alg_closure_zmod_p_unitary_approximation_setup - 1 - j') / E.m₁ * E.m₁)) / E.m₁ * E.m₁) =
        (E.dual_pair_condition_orthogonal_partial_sums_bilinear_forms⁻¹ ^ ((E.alg_closure_zmod_p_unitary_approximation_setup - 1 - j') / E.m₁) * τ', j' + (E.alg_closure_zmod_p_unitary_approximation_setup - 1 - j') / E.m₁ * E.m₁)
      rw [transition_matrix_existence, pow_zero, one_mul, zero_mul, add_zero]
    · show j' + (E.alg_closure_zmod_p_unitary_approximation_setup - 1 - j') / E.m₁ * E.m₁ < E.alg_closure_zmod_p_unitary_approximation_setup
      simp only at hj'
      omega
  have h_flat_bound : E.product_of_G = (Finset.univ ×ˢ Finset.range E.alg_closure_zmod_p_unitary_approximation_setup).filter (fun x => E.galois_action_shift x = x) := by
    ext x
    simp only [product_of_G, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
      Finset.mem_range]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨(hfix y hy).2, (hfix y hy).1⟩
    · rintro ⟨hx, hx'⟩
      exact ⟨x, hx, hx'⟩
  unfold automorphism_family_weight single_weight_integral_sum
  simp_rw [smear_eq_sum_elim]
  rw [h_flat_bound, Finset.sum_filter, Finset.sum_product, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  simp_rw [Finset.mul_sum, ← mul_assoc, hθ]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j < E.alg_closure_zmod_p_unitary_approximation_setup := Finset.mem_range.1 hj
  by_cases ht : E.galois_action_shift (τ, j) = (τ, j)
  · simp only [hj', ht, true_and, if_true, ite_mul, zero_mul]
    rw [← Finset.sum_filter]
    have e : (Finset.range m).filter (· < F) = Finset.range F := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [e]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  · simp [ht]

end spectral_character_approximation.main_structure_spectral_character_approximation

end
