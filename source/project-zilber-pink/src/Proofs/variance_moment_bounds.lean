module
public import Proofs.expectation_norm_bounds
public import Proofs.reduction_map_fiber_density
public import Proofs.conditional_expectation_bounds
public import Proofs.bilinear_form_variance
public import Proofs.entropy_bilinear_form

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation.field_data
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve.Cone additive_combinatorics_sieve.sequence_construction_and_weighted_identities additive_combinatorics_sieve.measurable_bounded_integrals

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} {automorphic_data_structure_automorphic_equivariance_bounds : zeta_measure_structure D} {n : ℕ}
  {convolution_arg_2 convolution_arg : saturation_set → ZMod (p ^ n)} {t lam e S : ℝ} {k i₀ : ℕ} {om : ℕ → ℝ → ℝ≥0} {I₀ : Finset pair_index_type_entropy_decomposition_determinant}
  {G : Subgroup equiv_relabeling_as_monodromy_matrix} [Fintype G] {N' : Finset (ZMod p)} {Λ Θ J : Type} [Fintype Θ] [Fintype J]
  {ν : Θ → Λ} {a a' : J → Λ} {sl : Λ → ℤ} {Lv : Λ → saturation_set → ℤ} {ε₁ δ' δ M η h_complexity_nn ζ ρ : ℝ}

private theorem variance_upper_bound_distance_bound_and_measure_construction {n : ℕ} {a : ℕ → ℝ → ℝ≥0} {B : ℝ} (hB : 0 ≤ B) (ha : ∀ i μ, (a i μ : ℝ) ≤ B) :
    inner_product_of_Z_up p n a a ≤ n * (B ^ 2 * Real.log p) := by
  unfold inner_product_of_Z_up
  calc ∑ i ∈ Finset.range n, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a i)) (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a i))
      = ∑ i ∈ Finset.range n, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a i * a i)) (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (fun _ => 1)) :=
        Finset.sum_congr rfl fun i _ => entropy_bilinear_form_identities.entropy_congruence fun μ _ => by simp
    _ ≤ ∑ _i ∈ Finset.range n, B ^ 2 * Real.log p :=
        Finset.sum_le_sum fun i _ => entropy_bilinear_form_identities.entropy_bound_by_log (by positivity)
          (fun μ _ => by
            have h1 := ha i μ
            have h2 := (a i μ).2
            simp only [Pi.mul_apply, NNReal.coe_mul]
            nlinarith) (fun μ _ => by simp)
    _ = n * (B ^ 2 * Real.log p) := by simp

private theorem expectation_shift_inequality {ι : Type} [Fintype ι] [Nonempty ι] (P : ι → Prop) [DecidablePred P]
    (a b c : ι → ℝ) (B C X Z : ℝ) (hC : 0 ≤ C)
    (existence_special_eigenvector : ∀ x, P x → b x ≤ a x / 2 + (1 / 2) * (B + c x + C))
    (hR : (𝔼 x, if P x then a x else 0) ≤ (𝔼 x, if P x then b x else 0) + X)
    (hE : (𝔼 x, if P x then c x else 0) ≤ Z) :
    (𝔼 x, if P x then a x - B else 0) ≤ 2 * X + Z + C := by
  have h1 : ∀ x ∈ (Finset.univ : Finset ι), (if P x then a x - B else 0) ≤
      2 * (if P x then a x else 0) - 2 * (if P x then b x else 0) + (if P x then c x else 0) + C := by
    intro x _
    split_ifs with h
    · have := existence_special_eigenvector x h
      linarith
    · linarith
  calc (𝔼 x, if P x then a x - B else 0)
      ≤ 𝔼 x, (2 * (if P x then a x else 0) - 2 * (if P x then b x else 0) + (if P x then c x else 0) + C) :=
        Finset.expect_le_expect h1
    _ = 2 * (𝔼 x, if P x then a x else 0) - 2 * (𝔼 x, if P x then b x else 0) +
          (𝔼 x, if P x then c x else 0) + C := by
        rw [Finset.expect_add_distrib, Finset.expect_add_distrib, Finset.expect_sub_distrib,
          ← Finset.mul_expect, ← Finset.mul_expect, Finset.expect_const Finset.univ_nonempty]
    _ ≤ 2 * X + Z + C := by linarith

private theorem algebraic_polynomial_inequality {k t lam M δ ζ ε₁ ρ L : ℝ} (hk : 3 ≤ k) (ht : 1 ≤ t) (is_homogeneous_2 : lam = k * t)
    (hM : 1 ≤ M) (hδ : 0 ≤ δ) (hζ : 0 ≤ ζ) (hε0 : 0 ≤ ε₁) (hε : ε₁ ≤ δ) (hL : L ≤ M) (hρ : 0 ≤ ρ) :
    2 * (k * (10 ^ 4 * t * lam * M ^ 4 * (δ + ζ) + (8 * t * M ^ 2) ^ 2 + 8 * t * M ^ 2 * (13 * t * M ^ 2))) +
        1 / 2 * L * (t ^ 2 + k ^ 2 + (k ^ 2 + 2) * lam ^ 2 * ρ) + 10 * lam ^ 2 * (32 * M ^ 3) * ε₁ ≤
      10 ^ 5 * lam ^ 2 * M ^ 4 * (δ + ζ + 1 / k + 1 / t + k ^ 3 * ρ) := by
  subst is_homogeneous_2
  have transition_matrix_existence : 0 < k := by linarith
  have height_of_finite_family_nonneg : 0 < t := by linarith
  have omega1_relation : 0 < M := by linarith
  have h_matroid_closure_2 : M ≤ M ^ 4 := le_self_pow₀ hM (by norm_num)
  have h_pow_le_20 : M ^ 3 ≤ M ^ 4 := pow_le_pow_right₀ hM (by norm_num)
  have h_pow_nonneg : 0 ≤ M ^ 4 := by positivity
  have hA : 0 ≤ k ^ 2 * t ^ 2 * M ^ 4 := by positivity
  have hb_cast_k : 0 ≤ k * t ^ 2 * M ^ 4 := by positivity
  have h_c_le_t : 0 ≤ k ^ 2 * t * M ^ 4 := by positivity
  have hD : 0 ≤ k ^ 2 * t ^ 2 * M ^ 4 * k ^ 3 * ρ := by positivity
  have hR : 10 ^ 5 * (k * t) ^ 2 * M ^ 4 * (δ + ζ + 1 / k + 1 / t + k ^ 3 * ρ) =
      10 ^ 5 * (k ^ 2 * t ^ 2 * M ^ 4 * (δ + ζ)) + 10 ^ 5 * (k * t ^ 2 * M ^ 4) + 10 ^ 5 * (k ^ 2 * t * M ^ 4) +
        10 ^ 5 * (k ^ 2 * t ^ 2 * M ^ 4 * k ^ 3 * ρ) := by
    first | (field_simp; ring) | field_simp
  have analytic_approx_3 : 2 * (k * (10 ^ 4 * t * (k * t) * M ^ 4 * (δ + ζ) + (8 * t * M ^ 2) ^ 2 +
      8 * t * M ^ 2 * (13 * t * M ^ 2))) = 2 * 10 ^ 4 * (k ^ 2 * t ^ 2 * M ^ 4 * (δ + ζ)) +
        336 * (k * t ^ 2 * M ^ 4) := by ring
  have h_log_height_nonneg_3 : 0 ≤ t ^ 2 + k ^ 2 + (k ^ 2 + 2) * (k * t) ^ 2 * ρ := by positivity
  have h3a : L * (t ^ 2 + k ^ 2 + (k ^ 2 + 2) * (k * t) ^ 2 * ρ) ≤
      M * (t ^ 2 + k ^ 2 + (k ^ 2 + 2) * (k * t) ^ 2 * ρ) := mul_le_mul_of_nonneg_right hL h_log_height_nonneg_3
  have hX : M * (t ^ 2 + k ^ 2 + (k ^ 2 + 2) * (k * t) ^ 2 * ρ) =
      M * t ^ 2 + M * k ^ 2 + M * ((k ^ 2 + 2) * (k * t) ^ 2 * ρ) := by ring
  have b_norm_bound : M * t ^ 2 ≤ k * t ^ 2 * M ^ 4 := by
    calc M * t ^ 2 ≤ M ^ 4 * t ^ 2 := mul_le_mul_of_nonneg_right h_matroid_closure_2 (sq_nonneg t)
      _ = 1 * (t ^ 2 * M ^ 4) := by ring
      _ ≤ k * (t ^ 2 * M ^ 4) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = k * t ^ 2 * M ^ 4 := by ring
  have norm_bound_4 : M * k ^ 2 ≤ k ^ 2 * t * M ^ 4 := by
    calc M * k ^ 2 ≤ M ^ 4 * k ^ 2 := mul_le_mul_of_nonneg_right h_matroid_closure_2 (sq_nonneg k)
      _ = 1 * (k ^ 2 * M ^ 4) := by ring
      _ ≤ t * (k ^ 2 * M ^ 4) := mul_le_mul_of_nonneg_right ht (by positivity)
      _ = k ^ 2 * t * M ^ 4 := by ring
  have term_ryqoma : M * ((k ^ 2 + 2) * (k * t) ^ 2 * ρ) ≤ k ^ 2 * t ^ 2 * M ^ 4 * k ^ 3 * ρ := by
    have k_at_least_three : k ^ 2 + 2 ≤ k ^ 3 := by nlinarith
    have h1 : M * (k ^ 2 + 2) ≤ M ^ 4 * k ^ 3 :=
      mul_le_mul h_matroid_closure_2 k_at_least_three (by positivity) h_pow_nonneg
    calc M * ((k ^ 2 + 2) * (k * t) ^ 2 * ρ) = M * (k ^ 2 + 2) * ((k * t) ^ 2 * ρ) := by ring
      _ ≤ M ^ 4 * k ^ 3 * ((k * t) ^ 2 * ρ) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = k ^ 2 * t ^ 2 * M ^ 4 * k ^ 3 * ρ := by ring
  have cumulative_implication_4 : 10 * (k * t) ^ 2 * (32 * M ^ 3) * ε₁ ≤ 320 * (k ^ 2 * t ^ 2 * M ^ 4 * δ) := by
    have h1 : M ^ 3 * ε₁ ≤ M ^ 4 * δ := mul_le_mul h_pow_le_20 hε hε0 h_pow_nonneg
    calc 10 * (k * t) ^ 2 * (32 * M ^ 3) * ε₁ = 320 * ((k * t) ^ 2 * (M ^ 3 * ε₁)) := by ring
      _ ≤ 320 * ((k * t) ^ 2 * (M ^ 4 * δ)) := by gcongr
      _ = 320 * (k ^ 2 * t ^ 2 * M ^ 4 * δ) := by ring
  rw [hR, analytic_approx_3]
  have a_delta_bound : 0 ≤ k ^ 2 * t ^ 2 * M ^ 4 * δ := by positivity
  have h_eq_u_p_apply : 0 ≤ k ^ 2 * t ^ 2 * M ^ 4 * (δ + ζ) := by positivity
  have log_l_bound : 1 / 2 * L * (t ^ 2 + k ^ 2 + (k ^ 2 + 2) * (k * t) ^ 2 * ρ) =
      1 / 2 * (L * (t ^ 2 + k ^ 2 + (k ^ 2 + 2) * (k * t) ^ 2 * ρ)) := by ring
  rw [log_l_bound]
  have h_nonneg_product_15 : 0 ≤ k ^ 2 * t ^ 2 * M ^ 4 * ζ := by positivity
  linarith
open Classical in
theorem expected_value_squared_bound (F : main_hypothesis_structure_distance_bound_and_measure_construction automorphic_data_structure_automorphic_equivariance_bounds n convolution_arg_2 convolution_arg t lam e S k i₀ om I₀ G N' ν a a' sl Lv ε₁ δ' δ M η h_complexity_nn ζ ρ) :
    (𝔼 x : Fin k → Θ × G, if injective_classification_in_set (character_evaluation_onepoint p (sl ∘ ν) G) (complement_set_one_point p N') x then
        p_adic_norm_formula (weighted_sum_from_classification p (character_evaluation_onepoint p (sl ∘ ν) G) (combined_measure_element automorphic_data_structure_automorphic_equivariance_bounds n om convolution_arg_2 convolution_arg t e I₀ G (Lv ∘ ν)) x) ^ 2 -
          lam ^ 2 * (inner_product_of_Z_up p n (composition_measurable_bounded_integrals t lam e om) (composition_measurable_bounded_integrals t lam e om) + inner_product_of_Z_up p n (base_error_term e om) (base_error_term e om)) else 0) ≤
      10 ^ 5 * lam ^ 2 * M ^ 4 * (δ + ζ + 1 / k + 1 / t + (k : ℝ) ^ 3 * ρ) := by
  haveI : Nonempty Θ := F.lifts.theta_nonempty
  have hy := F.hyps
  have main_hypothesis_bundle_instance : 1 ≤ t := F.ht
  have hM1 : 1 ≤ M := F.hM
  have k_at_least_three : (3 : ℝ) ≤ k := by exact_mod_cast F.k_at_least_three
  have epsilon1_nonneg : 0 ≤ ε₁ := F.delta_nonneg.trans F.h_delta_prime_bound
  have h_eps_bound_3 : ε₁ ≤ δ ^ 2 := by linarith [F.sieve_error_bound_3, F.hη, F.h_nonneg_22]
  have hδ1 : δ ≤ 1 := by nlinarith [F.hδ1, F.h_delta_nonneg_3]
  have h_eps_le_one : ε₁ ≤ 1 := h_eps_bound_3.trans F.hδ1
  have eps1_le_delta : ε₁ ≤ δ := h_eps_bound_3.trans (by nlinarith [F.h_delta_nonneg_3])
  have h_lam_nonneg : 0 ≤ lam := by rw [hy.log_sum_expansion]; positivity
  have hρ : 0 ≤ ρ := (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans (F.lifts.atom 0)
  have h_nonneg_ratio_3 : ∀ (a : ℕ → ℝ → ℝ≥0), (∀ i μ, (a i μ : ℝ) ≤ S + n + 2) → ∀ i μ, (a i μ : ℝ) ≤ 4 * M := by
    intro a ha i μ
    have := ha i μ
    linarith [F.hSM, F.hn]
  have gram_det_result : ∀ (a : ℕ → ℝ → ℝ≥0), (∀ i μ, (a i μ : ℝ) ≤ S + n + 2) → inner_product_of_Z_up p n a a ≤ 16 * M ^ 3 := by
    intro a ha
    refine (variance_upper_bound_distance_bound_and_measure_construction (by linarith) (h_nonneg_ratio_3 a ha)).trans ?_
    have := F.hnp
    nlinarith [sq_nonneg M]
  have pair_weight_bound : inner_product_of_Z_up p n (pS t lam e om n) (pS t lam e om n) + inner_product_of_Z_up p n (q_sequence t lam e om n) (q_sequence t lam e om n) ≤
      32 * M ^ 3 := by
    have h1 := gram_det_result _ fun i μ => (bound_le_self hy i μ).1
    have h2 := gram_det_result _ fun i μ => (bound_le_self hy i μ).2.1
    linarith
  have cubic_lower_bound_3 : 1 ≤ 32 * M ^ 3 := by nlinarith [one_le_pow₀ (n := 3) hM1]
  have existence_special_eigenvector : ∀ x : Fin k → Θ × G, injective_classification_in_set (character_evaluation_onepoint p (sl ∘ ν) G) (complement_set_one_point p N') x →
      (∑ j, error_term_with_inverse_point automorphic_data_structure_automorphic_equivariance_bounds n convolution_arg_2 convolution_arg t lam e om F.T.β.η (character_evaluation_onepoint p (sl ∘ ν) G (x j))
          (weighted_sum_from_classification p (character_evaluation_onepoint p (sl ∘ ν) G) (combined_measure_element automorphic_data_structure_automorphic_equivariance_bounds n om convolution_arg_2 convolution_arg t e I₀ G (Lv ∘ ν)) x)) -
          (weighted_sum_from_classification p (character_evaluation_onepoint p (sl ∘ ν) G) (combined_measure_element automorphic_data_structure_automorphic_equivariance_bounds n om convolution_arg_2 convolution_arg t e I₀ G (Lv ∘ ν)) x).digit_weighted_with_piecewise_gamma ≤
        p_adic_norm_formula (weighted_sum_from_classification p (character_evaluation_onepoint p (sl ∘ ν) G) (combined_measure_element automorphic_data_structure_automorphic_equivariance_bounds n om convolution_arg_2 convolution_arg t e I₀ G (Lv ∘ ν)) x) ^ 2 / 2 +
          (1 / 2) * (lam ^ 2 * (inner_product_of_Z_up p n (composition_measurable_bounded_integrals t lam e om) (composition_measurable_bounded_integrals t lam e om) + inner_product_of_Z_up p n (base_error_term e om) (base_error_term e om)) +
            squared_difference_integral_sum (reduction_map_finset p (sl ∘ ν) G x) t lam e om n + 10 * lam ^ 2 * (32 * M ^ 3) * ε₁) := by
    intro x hx
    set w := weighted_sum_from_classification p (character_evaluation_onepoint p (sl ∘ ν) G) (combined_measure_element automorphic_data_structure_automorphic_equivariance_bounds n om convolution_arg_2 convolution_arg t e I₀ G (Lv ∘ ν)) x with hw
    let v : Fin k → OnePoint (ZMod p) := fun j => ((((sl ∘ ν) (x j).1 : ℤ) : ZMod p) : OnePoint (ZMod p))
    have aeval_gen_zero : ∀ j, character_evaluation_onepoint p (sl ∘ ν) G (x j) = proportional_entries_from (K := positive_valuation_set p) p (v j) := fun j => rfl
    have v_injective : Function.Injective v := fun i j hij => hx.1 (by simp only [Function.comp_apply, aeval_gen_zero, hij])
    have hsum : ∑ j, error_term_with_inverse_point automorphic_data_structure_automorphic_equivariance_bounds n convolution_arg_2 convolution_arg t lam e om F.T.β.η (character_evaluation_onepoint p (sl ∘ ν) G (x j)) w =
        ∑ u ∈ reduction_map_finset p (sl ∘ ν) G x, (martingale_type_via_monotone_linear_growth.derivation_image (proportional_entries_from (K := positive_valuation_set p) p u)
          (t.toNNReal • cone_construction_cone_evaluation_decomposition_2 automorphic_data_structure_automorphic_equivariance_bounds n (w_sequence t lam e om n) (sequence_x t lam e om n) convolution_arg_2 convolution_arg u) w - t * fin_sum_inclusion F.T.β.η w) := by
      rw [reduction_map_finset, Finset.sum_image (fun i _ j _ h => v_injective h)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [error_term_with_inverse_point, aeval_gen_zero, Function.leftInverse_invFun (proportional_entries_from (K := positive_valuation_set p) p).injective (v j)]
    have hN : (reduction_map_finset p (sl ∘ ν) G x).card = k := by
      rw [reduction_map_finset, Finset.card_image_of_injective _ v_injective]
      simp
    have hNN : Disjoint (reduction_map_finset p (sl ∘ ν) G x) (finset_to_onepoint_image N') := by
      rw [Finset.disjoint_left]
      intro u hu hu'
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hu
      obtain ⟨c, hc, hcb, -⟩ := hx.2 j
      have hvc : v j = (c : OnePoint (ZMod p)) := (proportional_entries_from (K := positive_valuation_set p) p).injective hc
      obtain ⟨c', hc', c_witness_2⟩ := Finset.mem_image.1 hu'
      have : c' = c := OnePoint.coe_injective (c_witness_2.trans hvc)
      exact hcb (this ▸ hc')
    have hinf : (OnePoint.infty : OnePoint (ZMod p)) ∉ reduction_map_finset p (sl ∘ ν) G x := by
      simp [reduction_map_finset]
    have index_map_property : w.martingale_integrable := (limit_satisfies_property p _ _).fin
    have hE := main_variance_bound_additive_combinatorics_sieve_3 automorphic_data_structure_automorphic_equivariance_bounds F.hw hy F.equiv_extension_preserves_injectivity F.T hN hNN hinf cubic_lower_bound_3 pair_weight_bound epsilon1_nonneg h_eps_le_one w index_map_property
    rw [hsum]
    exact hE
  have hR := expected_squared_norm_bound (character_evaluation_onepoint p (sl ∘ ν) G) (combined_measure_element automorphic_data_structure_automorphic_equivariance_bounds n om convolution_arg_2 convolution_arg t e I₀ G (Lv ∘ ν)) (complement_set_one_point p N') k
    (error_term_with_inverse_point automorphic_data_structure_automorphic_equivariance_bounds n convolution_arg_2 convolution_arg t lam e om F.T.β.η) (ℓ := 8 * t * M ^ 2) (mirror_pair_fn := 13 * t * M ^ 2)
    (ε := 10 ^ 4 * t * lam * M ^ 4 * (δ + ζ)) (norm_of_composed_map_bound F) (lipschitz_bound_additive_combinatorics_sieve F) (by positivity)
    (by have := F.h_delta_nonneg_3; have := F.zeta_nonneg; positivity) (fun w hw A' hA' => expectation_difference_bound F w hw A' hA')
  have hE := expected_value_upper_bound F
  have key := expectation_shift_inequality (fun x => injective_classification_in_set (character_evaluation_onepoint p (sl ∘ ν) G) (complement_set_one_point p N') x)
    (fun x => p_adic_norm_formula (weighted_sum_from_classification p (character_evaluation_onepoint p (sl ∘ ν) G) (combined_measure_element automorphic_data_structure_automorphic_equivariance_bounds n om convolution_arg_2 convolution_arg t e I₀ G (Lv ∘ ν)) x) ^ 2)
    (fun x => (∑ j, error_term_with_inverse_point automorphic_data_structure_automorphic_equivariance_bounds n convolution_arg_2 convolution_arg t lam e om F.T.β.η (character_evaluation_onepoint p (sl ∘ ν) G (x j))
          (weighted_sum_from_classification p (character_evaluation_onepoint p (sl ∘ ν) G) (combined_measure_element automorphic_data_structure_automorphic_equivariance_bounds n om convolution_arg_2 convolution_arg t e I₀ G (Lv ∘ ν)) x)) -
          (weighted_sum_from_classification p (character_evaluation_onepoint p (sl ∘ ν) G) (combined_measure_element automorphic_data_structure_automorphic_equivariance_bounds n om convolution_arg_2 convolution_arg t e I₀ G (Lv ∘ ν)) x).digit_weighted_with_piecewise_gamma)
    (fun x => squared_difference_integral_sum (reduction_map_finset p (sl ∘ ν) G x) t lam e om n)
    (lam ^ 2 * (inner_product_of_Z_up p n (composition_measurable_bounded_integrals t lam e om) (composition_measurable_bounded_integrals t lam e om) + inner_product_of_Z_up p n (base_error_term e om) (base_error_term e om)))
    (10 * lam ^ 2 * (32 * M ^ 3) * ε₁) _ _ (by positivity) existence_special_eigenvector hR hE
  refine key.trans ?_
  have := algebraic_polynomial_inequality k_at_least_three main_hypothesis_bundle_instance hy.log_sum_expansion hM1 F.h_delta_nonneg_3 F.zeta_nonneg epsilon1_nonneg eps1_le_delta F.hnp hρ
  calc _ = 2 * (k * (10 ^ 4 * t * lam * M ^ 4 * (δ + ζ) + (8 * t * M ^ 2) ^ 2 +
        8 * t * M ^ 2 * (13 * t * M ^ 2))) + 1 / 2 * (n * Real.log p) * (t ^ 2 + k ^ 2 + (k ^ 2 + 2) * lam ^ 2 * ρ) +
        10 * lam ^ 2 * (32 * M ^ 3) * ε₁ := by ring
    _ ≤ _ := this

end additive_combinatorics_sieve.Field.field_galois_approximation.field_data
