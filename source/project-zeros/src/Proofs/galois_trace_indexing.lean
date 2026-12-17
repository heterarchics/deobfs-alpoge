module

public import Proofs.iterated_sequence_build
public import Proofs.galois_field_decomposition

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable (E : main_structure_spectral_character_approximation L)

namespace level_index_construction

open Classical

theorem level_index_bounds {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∈ E.product_of_G) : V.2 < E.alg_closure_zmod_p_unitary_approximation_setup ∧ E.alg_closure_zmod_p_unitary_approximation_setup ≤ V.2 + E.m₁ := by
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hV
  have hx2 : x.2 < E.alg_closure_zmod_p_unitary_approximation_setup := Finset.mem_range.mp (Finset.mem_product.mp hx).2
  have hm := E.m_one_ge_one
  have h1 := Nat.div_add_mod' (E.alg_closure_zmod_p_unitary_approximation_setup - 1 - x.2) E.m₁
  have h2 := Nat.mod_lt (E.alg_closure_zmod_p_unitary_approximation_setup - 1 - x.2) (show E.m₁ > 0 by omega)
  simp only [galois_action_shift]
  omega

theorem level_index_lower_bound {V : (L ≃ₐ[ℚ] L) × ℕ} {k : ℕ} (hk : k < E.step_count V) : k * E.m₁ ≤ V.2 := by
  have h : k ≤ V.2 / E.m₁ := by unfold step_count at hk; omega
  exact (Nat.mul_le_mul h le_rfl).trans (Nat.div_mul_le_self _ _)

theorem level_index_quotient_identity {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∈ E.product_of_G) {k : ℕ} (hk : k < E.step_count V) :
    (E.alg_closure_zmod_p_unitary_approximation_setup - 1 - (V.2 - k * E.m₁)) / E.m₁ = k := by
  obtain ⟨h1, h2⟩ := level_index_bounds E hV
  have h3 := level_index_lower_bound E hk
  have hm := E.m_one_ge_one
  have e : E.alg_closure_zmod_p_unitary_approximation_setup - 1 - (V.2 - k * E.m₁) = (E.alg_closure_zmod_p_unitary_approximation_setup - 1 - V.2) + k * E.m₁ := by omega
  rw [e, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]

theorem inverse_level_construction {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∈ E.product_of_G) {k : ℕ} (hk : k < E.step_count V) :
    E.galois_action_shift (E.iterate_pair V k) = V := by
  have h3 := level_index_lower_bound E hk
  have hq := level_index_quotient_identity E hV hk
  show (E.dual_pair_condition_orthogonal_partial_sums_bilinear_forms⁻¹ ^ ((E.alg_closure_zmod_p_unitary_approximation_setup - 1 - (V.2 - k * E.m₁)) / E.m₁) * (E.dual_pair_condition_orthogonal_partial_sums_bilinear_forms ^ k * V.1),
      V.2 - k * E.m₁ + (E.alg_closure_zmod_p_unitary_approximation_setup - 1 - (V.2 - k * E.m₁)) / E.m₁ * E.m₁) = V
  rw [hq]
  refine Prod.ext ?_ ?_
  · simp only [inv_pow, inv_mul_cancel_left]
  · exact Nat.sub_add_cancel h3

theorem degree_bound_on_construction {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∈ E.product_of_G) (f : quotient_valid_sections L) :
    modular_action_structure.support_function_variation.partial_sum_partial_sum_weighted_bounds (E.eval_iterated f V) (E.step_count V) ≤ E.fiber_sum f V := by
  have hm := E.m_one_ge_one
  have hT := level_index_bounds E hV
  have e1 : modular_action_structure.support_function_variation.partial_sum_partial_sum_weighted_bounds (E.eval_iterated f V) (E.step_count V) =
      ∑ k ∈ Finset.range (E.step_count V), f (E.iterate_pair V k).1 (E.iterate_pair V k).2 := by
    unfold modular_action_structure.support_function_variation.partial_sum_partial_sum_weighted_bounds
    refine Finset.sum_congr rfl fun k hk => ?_
    unfold eval_iterated
    exact if_pos (Finset.mem_range.mp hk)
  have hinj : ∀ a ∈ Finset.range (E.step_count V), ∀ b ∈ Finset.range (E.step_count V),
      E.iterate_pair V a = E.iterate_pair V b → a = b := by
    intro a ha b hb hab
    have ha' := level_index_lower_bound E (Finset.mem_range.mp ha)
    have hb' := level_index_lower_bound E (Finset.mem_range.mp hb)
    have h2 : V.2 - a * E.m₁ = V.2 - b * E.m₁ := congrArg Prod.snd hab
    have h4 : a * E.m₁ = b * E.m₁ := by omega
    exact Nat.eq_of_mul_eq_mul_right (show 0 < E.m₁ by omega) h4
  rw [e1]
  calc ∑ k ∈ Finset.range (E.step_count V), f (E.iterate_pair V k).1 (E.iterate_pair V k).2
      = ∑ x ∈ (Finset.range (E.step_count V)).image (E.iterate_pair V), f x.1 x.2 := (Finset.sum_image (f := fun x => f x.1 x.2) hinj).symm
    _ ≤ E.fiber_sum f V := by
      unfold fiber_sum
      apply Finset.sum_le_sum_of_subset
      intro x hx
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
      have hk' := Finset.mem_range.mp hk
      have h1 := level_index_lower_bound E hk'
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr ?_⟩,
        inverse_level_construction E hV hk'⟩
      show V.2 - k * E.m₁ < E.alg_closure_zmod_p_unitary_approximation_setup
      omega

def filtered_triple_finset : Finset ((L ≃ₐ[ℚ] L) × ℕ × ℕ) :=
  (Finset.univ ×ˢ (Finset.range E.alg_closure_zmod_p_unitary_approximation_setup ×ˢ Finset.Icc 1 E.alg_closure_zmod_p_unitary_approximation_setup)).filter (fun x => x.2.1 + x.2.2 * E.m₁ < E.alg_closure_zmod_p_unitary_approximation_setup)

def summand_term (f : quotient_valid_sections L) (x : (L ≃ₐ[ℚ] L) × ℕ × ℕ) : ℝ :=
  E.exponential_threshold_diophantine_approximation_main_10 x.2.1 * (f (E.dual_pair_condition_orthogonal_partial_sums_bilinear_forms ^ x.2.2 * x.1) x.2.1 : ℝ) * f x.1 (x.2.1 + x.2.2 * E.m₁)

theorem trace_as_sum_over_index_set (f : quotient_valid_sections L) : E.galois_averaged_triple_sum f = E.eta_times_n1_minus_one * ∑ x ∈ filtered_triple_finset E, summand_term E f x := by
  unfold galois_averaged_triple_sum filtered_triple_finset summand_term
  simp only [Finset.sum_filter, Finset.sum_product, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun d _ => ?_
  split_ifs <;> ring

theorem shifted_pair_in_valid_set : ∀ x ∈ filtered_triple_finset E, E.galois_action_shift (x.1, x.2.1 + x.2.2 * E.m₁) ∈ E.product_of_G := by
  intro x hx
  simp only [filtered_triple_finset, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, Finset.mem_range,
    Finset.mem_Icc, true_and] at hx
  exact Finset.mem_image.mpr ⟨(x.1, x.2.1 + x.2.2 * E.m₁),
    Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr hx.2⟩, rfl⟩

theorem fiber_sum_equals_inner_sum {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∈ E.product_of_G) (f : quotient_valid_sections L) :
    ∑ k ∈ Finset.range (E.step_count V),
        (E.eval_iterated f V k : ℝ) * E.normalized_iterated_value f V k * (modular_action_structure.support_function_variation.partial_sum_partial_sum_weighted_bounds (E.eval_iterated f V) k : ℝ) =
      ∑ x ∈ (filtered_triple_finset E).filter (fun x => E.galois_action_shift (x.1, x.2.1 + x.2.2 * E.m₁) = V), summand_term E f x := by
  have hm := E.m_one_ge_one
  have hT := level_index_bounds E hV
  have step : ∀ k ∈ Finset.range (E.step_count V),
      (E.eval_iterated f V k : ℝ) * E.normalized_iterated_value f V k * (modular_action_structure.support_function_variation.partial_sum_partial_sum_weighted_bounds (E.eval_iterated f V) k : ℝ) =
        ∑ k' ∈ Finset.range k, (E.eval_iterated f V k : ℝ) * E.exponential_threshold_diophantine_approximation_main_10 (V.2 - k * E.m₁) * E.eval_iterated f V k' := by
    intro k _
    simp only [modular_action_structure.support_function_variation.partial_sum_partial_sum_weighted_bounds, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k' hk' => ?_
    by_cases hz : E.eval_iterated f V k' = 0
    · simp [hz]
    · have group_action_jet_smoothness : E.normalized_iterated_value f V k = E.exponential_threshold_diophantine_approximation_main_10 (V.2 - k * E.m₁) := by
        unfold normalized_iterated_value
        exact if_neg fun h => hz (h k' (Finset.mem_range.mp hk'))
      rw [group_action_jet_smoothness]
  rw [Finset.sum_congr rfl step, Finset.sum_sigma']
  refine Finset.sum_nbij' (fun p : (_ : ℕ) × ℕ => (E.dual_pair_condition_orthogonal_partial_sums_bilinear_forms ^ p.2 * V.1, V.2 - p.1 * E.m₁, p.1 - p.2))
    (fun x : (L ≃ₐ[ℚ] L) × ℕ × ℕ => (⟨(E.alg_closure_zmod_p_unitary_approximation_setup - 1 - (x.2.1 + x.2.2 * E.m₁)) / E.m₁ + x.2.2,
      (E.alg_closure_zmod_p_unitary_approximation_setup - 1 - (x.2.1 + x.2.2 * E.m₁)) / E.m₁⟩ : (_ : ℕ) × ℕ)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨k, k'⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp
    obtain ⟨hk, hk'⟩ := hp
    have h1 := level_index_lower_bound E hk
    have h2 : k' * E.m₁ ≤ k * E.m₁ := Nat.mul_le_mul hk'.le le_rfl
    have h3 : k * 1 ≤ k * E.m₁ := Nat.mul_le_mul le_rfl hm
    have hs : V.2 - k * E.m₁ + (k - k') * E.m₁ = V.2 - k' * E.m₁ := by rw [Nat.sub_mul]; omega
    have ht := inverse_level_construction E hV (show k' < E.step_count V by omega)
    unfold iterate_pair at ht
    rw [← hs] at ht
    simp only [filtered_triple_finset, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, Finset.mem_range,
      Finset.mem_Icc, true_and]
    exact ⟨⟨⟨by omega, by omega, by omega⟩, by omega⟩, ht⟩
  · rintro ⟨τ, j, d⟩ hx
    simp only [filtered_triple_finset, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, Finset.mem_range,
      Finset.mem_Icc, true_and] at hx
    obtain ⟨⟨⟨hj, moller_column_decomposition, modular_difference_expression_derivative⟩, hc⟩, rfl⟩ := hx
    simp only [Finset.mem_sigma, Finset.mem_range, step_count, galois_action_shift]
    generalize (E.alg_closure_zmod_p_unitary_approximation_setup - 1 - (j + d * E.m₁)) / E.m₁ = q
    have e : j + d * E.m₁ + q * E.m₁ = j + (d + q) * E.m₁ := by ring
    rw [e, Nat.add_mul_div_right _ _ (by omega)]
    generalize j / E.m₁ = r
    omega
  · rintro ⟨k, k'⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp
    obtain ⟨hk, hk'⟩ := hp
    have h1 := level_index_lower_bound E hk
    have h2 : k' * E.m₁ ≤ k * E.m₁ := Nat.mul_le_mul hk'.le le_rfl
    have hs : V.2 - k * E.m₁ + (k - k') * E.m₁ = V.2 - k' * E.m₁ := by rw [Nat.sub_mul]; omega
    have hn := level_index_quotient_identity E hV (show k' < E.step_count V by omega)
    have e : k' + (k - k') = k := by omega
    dsimp only
    rw [hs, hn, e]
  · rintro ⟨τ, j, d⟩ hx
    simp only [filtered_triple_finset, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, Finset.mem_range,
      Finset.mem_Icc, true_and] at hx
    obtain ⟨⟨⟨hj, moller_column_decomposition, modular_difference_expression_derivative⟩, hc⟩, rfl⟩ := hx
    simp only [galois_action_shift]
    generalize (E.alg_closure_zmod_p_unitary_approximation_setup - 1 - (j + d * E.m₁)) / E.m₁ = q
    have e : (q + d) * E.m₁ = q * E.m₁ + d * E.m₁ := add_mul _ _ _
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp only [inv_pow, mul_inv_cancel_left]
    · dsimp only
      rw [e]
      omega
    · dsimp only
      omega
  · rintro ⟨k, k'⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp
    obtain ⟨hk, hk'⟩ := hp
    have h1 := level_index_lower_bound E hk
    have h2 : k' * E.m₁ ≤ k * E.m₁ := Nat.mul_le_mul hk'.le le_rfl
    have hs : V.2 - k * E.m₁ + (k - k') * E.m₁ = V.2 - k' * E.m₁ := by rw [Nat.sub_mul]; omega
    have hF : E.dual_pair_condition_orthogonal_partial_sums_bilinear_forms ^ (k - k') * (E.dual_pair_condition_orthogonal_partial_sums_bilinear_forms ^ k' * V.1) = E.dual_pair_condition_orthogonal_partial_sums_bilinear_forms ^ k * V.1 := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hk'.le]
    have shifted_product_bound : E.eval_iterated f V k = f (E.dual_pair_condition_orthogonal_partial_sums_bilinear_forms ^ k * V.1) (V.2 - k * E.m₁) := by
      unfold eval_iterated
      exact if_pos hk
    have h_eval_iterated_formula : E.eval_iterated f V k' = f (E.dual_pair_condition_orthogonal_partial_sums_bilinear_forms ^ k' * V.1) (V.2 - k' * E.m₁) := by
      unfold eval_iterated
      exact if_pos (by omega)
    simp only [summand_term, hs, hF, shifted_product_bound, h_eval_iterated_formula]
    ring

end level_index_construction

open Classical in
theorem double_sum_equals_trace (f : quotient_valid_sections L) :
    E.eta_times_n1_minus_one * ∑ V ∈ E.product_of_G, ∑ k ∈ Finset.range (E.step_count V),
      (E.eval_iterated f V k : ℝ) * E.normalized_iterated_value f V k * (modular_action_structure.support_function_variation.partial_sum_partial_sum_weighted_bounds (E.eval_iterated f V) k : ℝ) = E.galois_averaged_triple_sum f := by
  rw [level_index_construction.trace_as_sum_over_index_set E f, ← Finset.sum_fiberwise_of_maps_to
    (g := fun x : (L ≃ₐ[ℚ] L) × ℕ × ℕ => E.galois_action_shift (x.1, x.2.1 + x.2.2 * E.m₁)) (level_index_construction.shifted_pair_in_valid_set E)]
  congr 1
  exact Finset.sum_congr rfl fun V hV => level_index_construction.fiber_sum_equals_inner_sum E hV f

theorem trace_inequality_bound_diophantine_approximation_main_10 (f : quotient_valid_sections L) {F : ℕ} (hF : ∀ V, E.fiber_sum f V ≤ F) :
    E.eta_times_n1_minus_one * ∑ V ∈ E.product_of_G, ∑ j ∈ Finset.range F, E.build_sequence_diophantine_approximation_main_10 f V j + E.galois_averaged_triple_sum f -
        E.eta_times_n1_minus_one * (E.g.β / E.sc.T * ∑ V ∈ E.product_of_G, (E.fiber_sum f V : ℝ)) ≤
      E.eta_times_n1_minus_one * ∑ V ∈ E.product_of_G, ∑ k ∈ Finset.range (E.step_count V), ∑ j ∈ Finset.range (E.eval_iterated f V k),
        E.build_scaled_sequence f V k j := by
  have hβ := E.g.beta_pos_x
  have hP : (0 : ℝ) < (E.P : ℝ) := by
    have h5 : 5 ≤ E.P := E.lower_bound_on_M
    exact_mod_cast (show 0 < E.P by omega)
  have ht : 0 < E.g.β / E.sc.T := div_pos hβ (by linarith [E.sc.sc_T_lower_bound])
  have left_kernel_of_one_minus_eps : 0 ≤ E.eta_times_n1_minus_one := by
    unfold eta_times_n1_minus_one
    have h2 : (2 : ℝ) ≤ E.N₁ := by exact_mod_cast E.h_n1_lower_bound
    exact mul_nonneg (by linarith) E.g.h_eta_pos_4.le
  have hμ : ∀ V k, 0 ≤ E.normalized_iterated_value f V k := by
    intro V k
    have hl : 0 < E.exponential_threshold_diophantine_approximation_main_10 (E.iterate_pair V k).2 := mul_pos hβ (Real.exp_pos _)
    unfold normalized_iterated_value
    split_ifs
    · exact div_nonneg hl.le hP.le
    · exact hl.le
  have key : ∀ V ∈ E.product_of_G,
      ∑ j ∈ Finset.range F, E.build_sequence_diophantine_approximation_main_10 f V j +
          ∑ k ∈ Finset.range (E.step_count V),
            (E.eval_iterated f V k : ℝ) * E.normalized_iterated_value f V k * (modular_action_structure.support_function_variation.partial_sum_partial_sum_weighted_bounds (E.eval_iterated f V) k : ℝ) -
          E.g.β / E.sc.T * (E.fiber_sum f V : ℝ) ≤
        ∑ k ∈ Finset.range (E.step_count V), ∑ j ∈ Finset.range (E.eval_iterated f V k), E.build_scaled_sequence f V k j := by
    intro V hV
    simp only [build_sequence_diophantine_approximation_main_10, build_scaled_sequence]
    have h_is_integral_13 : ∀ i < E.step_count V, 0 ≤ E.normalized_iterated_value f V i := fun i _ => hμ V i
    have sieve_nonzero_cond := modular_action_structure.support_function_variation.difference_of_sums_identity (h := E.step_count V) (f := E.eval_iterated f V) (μ := E.normalized_iterated_value f V) h_is_integral_13
    have ideal_restriction_norm_bound : ∀ k ∈ Finset.range (E.step_count V),
        ∑ j ∈ Finset.range (E.eval_iterated f V k),
            modular_action_structure.support_function_variation.clipped_weighted_value (E.step_count V) (E.eval_iterated f V) (E.normalized_iterated_value f V) k j -
          (E.eval_iterated f V k : ℝ) * (E.g.β / E.sc.T) ≤
        ∑ j ∈ Finset.range (E.eval_iterated f V k),
          modular_action_structure.support_function_variation.adjusted_partial_sum (E.step_count V) (E.eval_iterated f V) (E.normalized_iterated_value f V) (E.g.β / E.sc.T) k j :=
      fun k _ => modular_action_structure.support_function_variation.adjusted_sum_lower_bound ht (hμ V k)
    have low_bound_apply := Finset.sum_le_sum ideal_restriction_norm_bound
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul] at low_bound_apply
    have hc : (∑ k ∈ Finset.range (E.step_count V), (E.eval_iterated f V k : ℝ)) =
        (modular_action_structure.support_function_variation.partial_sum_partial_sum_weighted_bounds (E.eval_iterated f V) (E.step_count V) : ℝ) := by
      simp [modular_action_structure.support_function_variation.partial_sum_partial_sum_weighted_bounds]
    rw [hc] at low_bound_apply
    have hcs : (modular_action_structure.support_function_variation.partial_sum_partial_sum_weighted_bounds (E.eval_iterated f V) (E.step_count V) : ℝ) ≤ E.fiber_sum f V := by
      exact_mod_cast level_index_construction.degree_bound_on_construction E hV f
    have hct := mul_le_mul_of_nonneg_left hcs ht.le
    have hσ : ∑ j ∈ Finset.range F, modular_action_structure.support_function_variation.sigma_family (E.step_count V) (E.eval_iterated f V) (E.normalized_iterated_value f V) j ≤
        ∑ j ∈ Finset.range (modular_action_structure.support_function_variation.partial_sum_partial_sum_weighted_bounds (E.eval_iterated f V) (E.step_count V)),
          modular_action_structure.support_function_variation.sigma_family (E.step_count V) (E.eval_iterated f V) (E.normalized_iterated_value f V) j := by
      rcases le_total F (modular_action_structure.support_function_variation.partial_sum_partial_sum_weighted_bounds (E.eval_iterated f V) (E.step_count V)) with hle | hle
      · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hle)
          fun j _ _ => modular_action_structure.support_function_variation.nonneg_partial_sum_weighted_bounds_2 h_is_integral_13 j
      · have e := Finset.sum_range_add_sum_Ico
          (fun j => modular_action_structure.support_function_variation.sigma_family (E.step_count V) (E.eval_iterated f V) (E.normalized_iterated_value f V) j) hle
        have hz : ∑ j ∈ Finset.Ico (modular_action_structure.support_function_variation.partial_sum_partial_sum_weighted_bounds (E.eval_iterated f V) (E.step_count V)) F,
            modular_action_structure.support_function_variation.sigma_family (E.step_count V) (E.eval_iterated f V) (E.normalized_iterated_value f V) j = 0 :=
          Finset.sum_eq_zero fun j hj => modular_action_structure.support_function_variation.zero_beyond_total (Finset.mem_Ico.mp hj).1
        linarith
    linarith
  have hsum := Finset.sum_le_sum key
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  rw [← double_sum_equals_trace E f, ← mul_add, ← mul_sub]
  exact mul_le_mul_of_nonneg_left hsum left_kernel_of_one_minus_eps

end spectral_character_approximation.main_structure_spectral_character_approximation

end
