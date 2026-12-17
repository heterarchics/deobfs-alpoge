import Proofs.specialization_height_bounds
import Proofs.height_evaluation_bounds

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller.uniform_filtration_lift_structure
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField Module bounded_height_framework.V bounded_height_framework.height_bound_implications.rational_point_def height_bound_monomial_system bounded_height_framework.V.number_field_p_adic_transfer
open diophantine_approximation_height_bounds (ht)
open bounded_height_framework.V.algebraic_independence_bounding (main_estimates_and_descent height_bound_from_witness)
open Fintype (card)

namespace ideal_scaling_transfer

theorem ideal_membership_preserved_under_scaling {γ F R : Type} [Fintype γ] [Field F] [NumberField F] [CommRing R]
    {I : Ideal (MvPolynomial γ ℤ)} {c : γ → F} (hc : ideal_vanishes_at_point_diophantine_approximation_framework_2_2 I c) (m : 𝓞 F) (y : γ → 𝓞 F)
    (hy : ∀ g, algebraMap (𝓞 F) F (y g) = algebraMap (𝓞 F) F m * c g) (s : 𝓞 F →+* R) (u : R)
    (hu : s m * u = 1) : ideal_vanishes_at_point_diophantine_approximation_framework_2_2 I fun g => u * s (y g) := by
  intro P hP
  have h0 : aeval c P = 0 := hc P hP
  set D := P.totalDegree
  have hF := gl_final_implication.eval_homogeneous_scaling_height_multivariate_poly_evaluation_bounds (Int.castRingHom F) P D le_rfl (algebraMap (𝓞 F) F m) c
  rw [← coe_eval₂Hom, ← algebraMap_int_eq, ← aeval_eq_eval₂Hom, h0, mul_zero] at hF
  set X : 𝓞 F := ∑ a ∈ P.support, Int.castRingHom (𝓞 F) (P.coeff a) * m ^ (D - a.degree) * ∏ i, y i ^ a i
    with hX
  have h_log_height_nonneg_3 : X = 0 := by
    apply IsFractionRing.injective (𝓞 F) F
    rw [hX, map_zero, hF, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [map_mul, map_pow, map_prod, map_intCast, eq_intCast, hy]
  have hR := gl_final_implication.eval_homogeneous_scaling_height_multivariate_poly_evaluation_bounds (Int.castRingHom R) P D le_rfl (s m) fun g => u * s (y g)
  have poly_sum_expr : ∑ a ∈ P.support, Int.castRingHom R (P.coeff a) * s m ^ (D - a.degree) * ∏ i, (s m * (u * s (y i))) ^ a i
      = s X := by
    rw [hX, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [map_mul, map_pow, map_prod, map_intCast, eq_intCast, ← mul_assoc, hu, one_mul]
  rw [poly_sum_expr, h_log_height_nonneg_3, map_zero, ← coe_eval₂Hom, ← algebraMap_int_eq, ← aeval_eq_eval₂Hom] at hR
  have hunit : IsUnit (s m ^ D) := (isUnit_iff_exists_inv.mpr ⟨u, hu⟩).pow D
  exact hunit.mul_right_eq_zero.mp hR

theorem norm_le_sup_norm {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : local_height_weight x ≤ log_house x := by
  have h := ((bounded_height_framework.V.number_field_p_adic_transfer.height_function_axioms_number_field_p_adic_transfer_3 F).2 x 0).2.2.2.2.2.2.1
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold local_height_weight
  rw [div_le_iff₀ hd]
  linarith

end ideal_scaling_transfer

open ideal_scaling_transfer bounded_height_framework.V.algebraic_independence_bounding.matrix_word_data.ideal_scaling_transfer bounded_height_framework.V.number_field_p_adic_transfer.gl_final_implication in
theorem namespace_parametrized_height_bounds_3 : ideal_scaling_transfer := by
  intro scale denominator G G' hGG' polynomial_bound_implies_main merge rho_def input quot γ σ ν ζ φ _ _ _ _ _ 𝒜 I n k e g δ C0 r hW hn
    h_coeff_4 h_bound_95 hsize hcover hδ valuation_compat_2 hr
  classical
  have hG := hGG'.1
  have house := bounded_height_framework.V.number_field_p_adic_transfer.height_function_axioms_number_field_p_adic_transfer_3
  have hg1 : 1 ≤ g := by
    rcases Nat.eq_zero_or_pos g with h | h
    · rw [h, Nat.cast_zero, zero_mul] at hδ; linarith
    · exact h
  have h_g_le_n_2 : (1 : ℝ) ≤ g := by exact_mod_cast hg1
  have h_delta_nonneg_3 : 0 < δ := by
    by_contra h
    have : (g : ℝ) * δ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp h)
    linarith
  have hr0 : 0 < r := by
    by_contra h
    have : (g : ℝ) * r ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp h)
    linarith
  have hcard : card γ + card (σ ⊕ ν) ≤ g := by rw [Fintype.card_sum]; omega
  have hnk : n * k ≤ g * g := Nat.mul_le_mul (by omega) (by omega)
  obtain ⟨den, cof, num, h_denom, h_pres, term_vnbrvs, hpres⟩ := rho_def γ (σ ⊕ ν) ζ φ 𝒜 (n * k) e (g + g * g) hW
    (by omega) (upward_closed_field_jacobian_criterion_main_3 hcover (by omega))
  have hk' := input γ σ ν ζ φ 𝒜 n k e (G (g + g * g) + g) den cof num hn hW hpres (by omega)
    (upward_closed_field_jacobian_criterion_main_3 hcover (by omega)) (height_le_mono h_denom (by omega)) (height_le_mono h_pres (by omega))
    (fun l => height_le_mono (term_vnbrvs l) (by omega))
  obtain ⟨main_hypothesis_structure_hypothesis_chains_and_bounded_existence, h_shifted_threshold⟩ : ∃ main_hypothesis_structure_hypothesis_chains_and_bounded_existence : ℕ, main_hypothesis_structure_hypothesis_chains_and_bounded_existence = height_bound_coefficient_height_bounds_evaluation G g := ⟨_, rfl⟩
  obtain ⟨seminorm_structure, seminorm_bound, mem_adjoin_inverse_eval⟩ := merge ζ φ (n * k) (main_hypothesis_structure_hypothesis_chains_and_bounded_existence + g * g + g) (main_hypothesis_structure_hypothesis_chains_and_bounded_existence : ℝ) (by omega)
    (by exact_mod_cast (show main_hypothesis_structure_hypothesis_chains_and_bounded_existence ≤ main_hypothesis_structure_hypothesis_chains_and_bounded_existence + g * g + g by omega))
  obtain ⟨km, final_assembly_result⟩ : ∃ km : ℕ, km = G (G (g + g * g) + g) + seminorm_structure + (g + 1) ^ 4 := ⟨_, rfl⟩
  have h_card_bound_19 : card (σ ⊕ ν) ≤ g := by omega
  have nonneg_eight_m0 : g * g + 2 * g + 2 ≤ (g + 1) ^ 4 := by
    ring_nf; nlinarith only [Nat.zero_le (g ^ 4), Nat.zero_le (g ^ 3), Nat.zero_le (g ^ 2), hg1]
  have h_card_mul_bound : card (σ ⊕ ν) * g ≤ g * g := Nat.mul_le_mul h_card_bound_19 le_rfl
  have hkk' : G (G (g + g * g) + g) ≤ km := by omega
  have degree_le_x : k + 1 ≤ km := by omega
  have km_pos : 0 < km := by omega
  have transition_bound : (seminorm_structure : ℝ) ≤ km := by exact_mod_cast (show seminorm_structure ≤ km by omega)
  have h_card_bound_15 : (card (σ ⊕ ν) : ℝ) * g + 2 ≤ km := by
    exact_mod_cast (show card (σ ⊕ ν) * g + 2 ≤ km by omega)
  have card_plus_two_le_km : (card γ : ℝ) + 2 ≤ km := by exact_mod_cast (show card γ + 2 ≤ km by omega)
  have h_two_g_le_km : (2 * g : ℝ) ≤ km := by exact_mod_cast (show 2 * g ≤ km by omega)
  have h_km_pos : (0 : ℝ) < km := by exact_mod_cast km_pos
  have h_inv_km_le : 1 / (km : ℝ) ≤ δ / 2 := by
    rw [div_le_div_iff₀ h_km_pos two_pos]
    nlinarith only [mul_le_mul_of_nonneg_right h_two_g_le_km h_delta_nonneg_3.le, hδ]
  obtain ⟨ceil_ratio_k, h_vec_mul_zero_2⟩ : ∃ ceil_ratio_k : ℕ, ceil_ratio_k = km + G (g + g * g) + 8 * (g + 1) ^ 2 := ⟨_, rfl⟩
  have hsq : g ≤ (g + 1) ^ 2 := (Nat.le_succ g).trans (Nat.le_self_pow two_ne_zero _)
  have h_root_unity_map : card φ * card ζ ≤ g * g := Nat.mul_le_mul (by omega) (by omega)
  have poly_ineq : 2 * g * g + 10 * g + 6 ≤ 8 * (g + 1) ^ 2 := by
    ring_nf; nlinarith only [Nat.zero_le (g ^ 2), Nat.zero_le g]
  obtain ⟨h_main_result_11, rho_le_bound, h_polynomial_bound⟩ := polynomial_bound_implies_main (Option γ) (independent_pair_structure (σ ⊕ ν) φ) (non_indep_bounded_is_small ζ φ) (Option σ) den num
    independent_pair_structure.embed_option_sigma (.inr (.inr 0)) n km e ceil_ratio_k r hn km_pos
    (by
      simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
      have h2 : card φ * (2 * card ζ) = 2 * (card φ * card ζ) := by ring
      rw [h2]
      linarith)
    (height_le_mono h_denom (by omega)) (fun l => height_le_mono (term_vnbrvs l) (by omega))
    (by
      have : (g : ℝ) ≤ ceil_ratio_k := by exact_mod_cast (show g ≤ ceil_ratio_k by omega)
      nlinarith only [mul_le_mul_of_nonneg_right this hr0.le, hr])
  have h_pos_4 : 0 < h_main_result_11 := by
    by_contra h
    have : (G ceil_ratio_k : ℝ) * h_main_result_11 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp h)
    linarith only [rho_le_bound, this]
  obtain ⟨T, hT⟩ : ∃ T : ℕ, T = (card γ + 3) * G ceil_ratio_k + (4 * seminorm_structure + 1) * g + 1 := ⟨_, rfl⟩
  have hchain : G ceil_ratio_k ≤ G' g ∧ T ≤ G' g := by
    have p_adic_prime_nonzero : g ≤ G^[0] g := le_rfl
    have l_sq_le_g : G g ≤ G^[1] g := le_rfl
    have l1 : g + 1 ≤ G^[1] g := by have := hG.g_lower_bound_linear g; show g + 1 ≤ G g; omega
    have zeta_dependence : 1 ≤ G^[1] g := by have := hG.g_lower_bound_linear g; show 1 ≤ G g; omega
    have h_growth_bound_8 : 2 ≤ G^[1] g := by have := hG.g_lower_bound_linear g; show 2 ≤ G g; omega
    have h_iterate_bound_19 : 4 ≤ G^[1] g := by
      show 4 ≤ G g
      have h1 : 2 ^ 2 ≤ (g + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have h2 : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      have := hG.2 g
      omega
    have h_eight_le_iterate : 8 ≤ G^[2] g := le_trans (by norm_num) (hG.thousand_le_double_iterate g)
    have h_card_gamma_bound : card γ ≤ G^[0] g := show card γ ≤ g by omega
    have sq := hG.two_pow_q_leq_C l1 h_growth_bound_8
    have four_arg_typed_product := hG.two_pow_q_leq_C l1 h_iterate_bound_19
    have a1 := (iterate_bound_sum_product hG l_sq_le_g sq).2
    have a2 := (iterate_bound_sum_product hG p_adic_prime_nonzero l1).2
    have a3 := (iterate_bound_sum_product hG zeta_dependence a1).1
    have a_le_t_minus_invR_times_J_with_Q := (iterate_bound_sum_product hG a3 a2).1
    have ackermann_bound_by_A := (iterate_bound_sum_product hG l1 a_le_t_minus_invR_times_J_with_Q).2
    have iterate_ack_four_le_ack_six := (le_of_eq h_shifted_threshold).trans (iterate_bound_sum_product hG ackermann_bound_by_A a1).1
    have bound_iterated := (iterate_bound_sum_product hG p_adic_prime_nonzero p_adic_prime_nonzero).2
    have card_le_two_pow_T := (iterate_bound_sum_product hG (iterate_bound_sum_product hG iterate_ack_four_le_ack_six bound_iterated).1 p_adic_prime_nonzero).1
    have nm := seminorm_bound.trans (hG.iterate_bound_apply_g card_le_two_pow_T)
    have c2 := hG.iterate_bound_apply_g (iterate_bound_sum_product hG p_adic_prime_nonzero bound_iterated).1
    have main_result_step_three := hG.iterate_bound_apply_g (iterate_bound_sum_product hG c2 p_adic_prime_nonzero).1
    have iterate_bound_result := (le_of_eq final_assembly_result).trans (iterate_bound_sum_product hG (iterate_bound_sum_product hG main_result_step_three nm).1 four_arg_typed_product).1
    have iterate_bound_result_2 := (le_of_eq h_vec_mul_zero_2).trans (iterate_bound_sum_product hG (iterate_bound_sum_product hG iterate_bound_result c2).1 (iterate_bound_sum_product hG h_eight_le_iterate sq).2).1
    have f1 := hG.iterate_bound_apply_g iterate_bound_result_2
    have sum_bounded_by_next_growth : card γ + 3 ≤ G^[max 0 1 + 1] g := le_trans (by omega) (iterate_bound_sum_product hG h_card_gamma_bound h_iterate_bound_19).1
    have opaque_implication_3 := (iterate_bound_sum_product hG sum_bounded_by_next_growth f1).2
    have roundtrip := (iterate_bound_sum_product hG (iterate_bound_sum_product hG h_iterate_bound_19 nm).2 zeta_dependence).1
    have t10 := (iterate_bound_sum_product hG (iterate_bound_sum_product hG opaque_implication_3 (iterate_bound_sum_product hG roundtrip p_adic_prime_nonzero).2).1 zeta_dependence).1
    exact ⟨hGG'.le f1 (by decide), hGG'.le ((le_of_eq hT).trans t10) (by decide)⟩
  obtain ⟨product_triple_homomorphism, h_delta_bound_3⟩ : ∃ product_triple_homomorphism : ℝ, product_triple_homomorphism = min 1 (min (h_main_result_11 / (card γ + 3)) (δ / (4 * seminorm_structure + 1))) := ⟨_, rfl⟩
  have h_pos_7 : 0 < product_triple_homomorphism := by rw [h_delta_bound_3]; positivity
  have h_product_le_one : product_triple_homomorphism ≤ 1 := by rw [h_delta_bound_3]; exact min_le_left _ _
  have hom_bound : product_triple_homomorphism ≤ h_main_result_11 / (card γ + 3) := by
    rw [h_delta_bound_3]; exact (min_le_right _ _).trans (min_le_left _ _)
  have triple_hom_le_delta : product_triple_homomorphism ≤ δ / (4 * seminorm_structure + 1) := by
    rw [h_delta_bound_3]; exact (min_le_right _ _).trans (min_le_right _ _)
  have h_num_ne_zero : (0 : ℝ) < card γ + 3 := by positivity
  have b_pos_x : (0 : ℝ) < 4 * seminorm_structure + 1 := by positivity
  have h_card_product_bound : ((card γ : ℝ) + 2) * product_triple_homomorphism ≤ h_main_result_11 := by
    have := (le_div_iff₀ h_num_ne_zero).mp hom_bound
    linarith
  have h_delta_le_rho_delta : 4 * (seminorm_structure : ℝ) * product_triple_homomorphism ≤ δ := by
    have := (le_div_iff₀ b_pos_x).mp triple_hom_le_delta
    linarith
  have triple_hom_le : product_triple_homomorphism ≤ h_main_result_11 := by
    have : (0 : ℝ) ≤ card γ + 1 := by positivity
    nlinarith only [h_card_product_bound, this, h_pos_7]
  have rho_lower_bound : 1 ≤ (G' g : ℝ) * product_triple_homomorphism := by
    have hTR : (T : ℝ) = (card γ + 3) * G ceil_ratio_k + (4 * seminorm_structure + 1) * g + 1 := by rw [hT]; push_cast; ring
    have analytic_approx_3 : 1 ≤ (T : ℝ) * product_triple_homomorphism := by
      rw [h_delta_bound_3, mul_min_of_nonneg _ _ (Nat.cast_nonneg T), mul_min_of_nonneg _ _ (Nat.cast_nonneg T)]
      refine le_min ?_ (le_min ?_ ?_)
      · rw [hTR]
        have : (0 : ℝ) ≤ (card γ + 3) * G ceil_ratio_k + (4 * seminorm_structure + 1) * g := by positivity
        linarith only [this]
      · rw [← mul_div_assoc, le_div_iff₀ h_num_ne_zero, one_mul, hTR]
        have h1 := mul_le_mul_of_nonneg_left rho_le_bound h_num_ne_zero.le
        have h2 : (0 : ℝ) ≤ ((4 * seminorm_structure + 1) * g + 1) * h_main_result_11 := by positivity
        nlinarith only [h1, h2]
      · rw [← mul_div_assoc, le_div_iff₀ b_pos_x, one_mul, hTR]
        have h1 := mul_le_mul_of_nonneg_left hδ b_pos_x.le
        have h2 : (0 : ℝ) ≤ ((card γ + 3) * G ceil_ratio_k + 1) * δ := by positivity
        nlinarith only [h1, h2]
    exact analytic_approx_3.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hchain.2) h_pos_7.le)
  have one_le_pow_bound : 1 ≤ G' g := by
    rcases Nat.eq_zero_or_pos (G' g) with h | h
    · rw [h, Nat.cast_zero, zero_mul] at rho_lower_bound; linarith
    · exact h
  refine ⟨product_triple_homomorphism, rho_lower_bound, ?_⟩
  intro F _ _ J c t ϑ a b h_sq_bound_2 hI hc h_norm_sq_nonneg h_threshold_pos hD bounded_integral_power_and_root hβ hfin hinf horder
  have hs1 : 1 ≤ height_bound_threshold (G' g) F := ((scale F).2 (G' g)).1
  have hfE : height_bound_constant_def F ≤ height_bound_threshold (G' g) F := by
    rw [← (scale F).1]; exact ((scale F).2 1).2.2 _ one_le_pow_bound
  have j_squared_eq_neg_one : 0 < J := by
    by_contra h
    have : product_triple_homomorphism * J ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h_pos_7.le (not_lt.mp h)
    linarith only [this, h_sq_bound_2, hs1]
  have h_prod_le_j : product_triple_homomorphism * J ≤ J := mul_le_of_le_one_left j_squared_eq_neg_one.le h_product_le_one
  have hJ1 : 1 ≤ J := by linarith only [h_prod_le_j, h_sq_bound_2, hs1]
  have height_bound_le_product : height_bound_constant_def F ≤ product_triple_homomorphism * J := hfE.trans h_sq_bound_2
  have height_bound_le_j : height_bound_constant_def F ≤ J := height_bound_le_product.trans h_prod_le_j
  have moller_character_formula : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have inj := IsFractionRing.injective (𝓞 F) F
  have gj_nonneg : (0 : ℝ) ≤ g * J := by positivity
  have h_nonneg_prod_2 : C0 * J ≤ g * J := mul_le_mul_of_nonneg_right valuation_compat_2 j_squared_eq_neg_one.le
  have h_mul_le_succ : (g : ℝ) * J ≤ (g + 1) * J := by linarith only [j_squared_eq_neg_one]
  have supported_by_k_3 : ∀ i, ht (c i) ≤ (g + 1) * J := fun i => by linarith only [hc i, h_prod_le_j, gj_nonneg]
  have h_intro_39 : ∀ l, ht (t l) ≤ (g + 1) * J := fun l => (h_norm_sq_nonneg l).trans (h_nonneg_prod_2.trans h_mul_le_succ)
  have ht_bound_3 : ht ϑ ≤ (g + 1) * J := h_threshold_pos.trans (h_nonneg_prod_2.trans h_mul_le_succ)
  have hz : ∀ f i, ht (poly_eval_via_split_hom c t ϑ (𝒜.z f i) / eval_at_derivation c t 𝒜.D) ≤ (main_hypothesis_structure_hypothesis_chains_and_bounded_existence : ℝ) * J := fun f i => by
    rw [h_shifted_threshold]; exact height_polynomial_quotient_bound quot (hcover.2.2.1 f i) hcover.1 hcard hJ1 c t ϑ supported_by_k_3 h_intro_39 ht_bound_3
  have h_bound_41 : ∀ f, poly_eval_via_split_hom c t ϑ (𝒜.β f) / eval_at_derivation c t 𝒜.D ≠ 0 ∧
      ht (poly_eval_via_split_hom c t ϑ (𝒜.β f) / eval_at_derivation c t 𝒜.D) ≤ (main_hypothesis_structure_hypothesis_chains_and_bounded_existence : ℝ) * J := fun f =>
    ⟨div_ne_zero (hβ f) hD, by rw [h_shifted_threshold]; exact height_polynomial_quotient_bound quot (hcover.2.2.2 f) hcover.1 hcard hJ1 c t ϑ supported_by_k_3 h_intro_39 ht_bound_3⟩
  obtain ⟨map_ofReal_formula, point_y_coordinate, h_witness_88, denominator_property, hyc⟩ := denominator F γ Finset.univ c
  obtain ⟨mt, opaque_satisfies_relation_at_tau, h_degree_bound_5, denom_transfer, specialization_transfer_preservation_polynomial_evaluation_and_n⟩ := denominator F (σ ⊕ ν) Finset.univ t
  have hSc : ∑ g ∈ Finset.univ, ht (c g) ≤ card γ * (product_triple_homomorphism * J) :=
    calc ∑ g ∈ Finset.univ, ht (c g) ≤ ∑ _g : γ, product_triple_homomorphism * J := Finset.sum_le_sum fun g _ => hc g
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hSt : ∑ l ∈ Finset.univ, ht (t l) ≤ card (σ ⊕ ν) * ((g : ℝ) * J) :=
    calc ∑ l ∈ Finset.univ, ht (t l) ≤ ∑ _l : σ ⊕ ν, (g : ℝ) * J :=
          Finset.sum_le_sum fun l _ => (h_norm_sq_nonneg l).trans h_nonneg_prod_2
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h_nonvanishing_6 : ∑ g ∈ Finset.univ, ht (c g) + 2 * height_bound_constant_def F ≤ h_main_result_11 * J := by
    have := mul_le_mul_of_nonneg_right h_card_product_bound j_squared_eq_neg_one.le
    nlinarith only [hSc, height_bound_le_product, this]
  have sum_height_bound : ∑ g ∈ Finset.univ, ht (c g) + 2 * height_bound_constant_def F ≤ km * J := by
    have h1 := mul_le_mul_of_nonneg_right card_plus_two_le_km j_squared_eq_neg_one.le
    have h2 : (card γ : ℝ) * (product_triple_homomorphism * J) ≤ card γ * J := mul_le_mul_of_nonneg_left h_prod_le_j (Nat.cast_nonneg _)
    nlinarith only [hSc, height_bound_le_j, h1, h2]
  have h_teichmuller_zero : ∑ l ∈ Finset.univ, ht (t l) + 2 * height_bound_constant_def F ≤ km * J := by
    have := mul_le_mul_of_nonneg_right h_card_bound_15 j_squared_eq_neg_one.le
    nlinarith only [hSt, height_bound_le_j, this]
  obtain ⟨nn, ww, tail_2, gg, U, M, μ, h_main_10, obtain_second_component_2, norm_sq_bound_5, hyg, h_21, fiber_product, h_bound_57, obtain_witness_2, omega1_relation, h_last_14, obtain_component_2, hS0, fiber_product_construction, hnorm⟩ :=
    mem_adjoin_inverse_eval F J (fun f i => poly_eval_via_split_hom c t ϑ (𝒜.z f i) / eval_at_derivation c t 𝒜.D)
      (fun f => poly_eval_via_split_hom c t ϑ (𝒜.β f) / eval_at_derivation c t 𝒜.D) a b height_bound_le_j hz h_bound_41 hfin hinf
  obtain ⟨f_i_nonzero, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS0
  have log_house_nonneg_2 : ∀ x : 𝓞 F, 0 ≤ log_house x := fun x => ((house F).2 x 0).2.2.2.1
  have h_nonneg_5 : 0 ≤ h_main_10 := (log_house_nonneg_2 _).trans (norm_sq_bound_5 f_i_nonzero true).2.1
  let x : independent_pair_structure (σ ⊕ ν) φ → 𝓞 F := Sum.elim (fun o => o.elim mt opaque_satisfies_relation_at_tau)
    (Sum.elim (fun q => if q.2 = 2 then tail_2 q.1 else if q.2 = 3 then gg q.1 else nn q.1 (decide (q.2 = 1)))
      (fun j => if j = 0 then U else M))
  let w' : non_indep_bounded_is_small ζ φ → 𝓞 F := fun o => o.elim μ fun q => ww q.1 q.2.1 q.2.2
  let twist_unit : independent_pair_structure (σ ⊕ ν) φ ⊕ non_indep_bounded_is_small ζ φ → 𝓞 F := Sum.elim x w'
  let c' : Option γ → 𝓞 F := fun o => o.elim map_ofReal_formula point_y_coordinate
  let τ : independent_pair_structure (σ ⊕ ν) φ ⊕ non_indep_bounded_is_small ζ φ → ℝ := Sum.elim
    (Sum.elim (fun _ => (km : ℝ))
      (Sum.elim (fun q => if q.2 = 2 then obtain_second_component_2 / J else if q.2 = 3 then (km : ℝ) else h_main_10 / J)
        (fun j => if j = 0 then (km : ℝ) else log_house M / J)))
    (fun o => o.elim (km : ℝ) fun _ => h_main_10 / J)
  have hxd : ∀ f s, x (independent_pair_structure.mk_n_pair f s) = nn f s := by intro f s; cases s <;> rfl
  have hx2 : ∀ f, x (.inr (.inl (f, 2))) = tail_2 f := fun f => rfl
  have hx3 : ∀ f, x (.inr (.inl (f, 3))) = gg f := fun f => rfl
  have hP := (hpres F (fun o => algebraMap (𝓞 F) F (c' o)) (fun v => algebraMap (𝓞 F) F (x v))).2 c t ϑ
    (fun g => (hyc g (Finset.mem_univ _)).1) (fun l => (specialization_transfer_preservation_polynomial_evaluation_and_n l (Finset.mem_univ _)).1) bounded_integral_power_and_root
  dsimp only at hP
  obtain ⟨h_first_component_4, -, h_p_witness⟩ := hP
  have h_tau_3 := fun j s => bilinear_form_expansion_height_multivariate_poly_evaluation_bounds (n * k) (fun v => algebraMap (𝓞 F) F (x v)) (eval_at_derivation c t 𝒜.D)
    (fun f => poly_eval_via_split_hom c t ϑ (𝒜.β f)) hD hβ j s
  have hS : ∑ f, algebraMap (𝓞 F) F (x (.inr (.inl (f, 2)))) * algebraMap (𝓞 F) F (x (independent_pair_structure.mk_n_pair f true)) ^ (n * k)
      / (poly_eval_via_split_hom c t ϑ (𝒜.β f) / eval_at_derivation c t 𝒜.D) =
      ∑ f, (tail_2 f : F) * nn f true ^ (n * k) / (poly_eval_via_split_hom c t ϑ (𝒜.β f) / eval_at_derivation c t 𝒜.D) := by
    simp only [hx2, hxd]
    try rfl
  have det_diophantine : ∑ f, algebraMap (𝓞 F) F (x (.inr (.inl (f, 3)))) * algebraMap (𝓞 F) F (x (independent_pair_structure.mk_n_pair f false)) ^ (n * k)
      / (poly_eval_via_split_hom c t ϑ (𝒜.β f) / eval_at_derivation c t 𝒜.D) =
      ∑ f, (gg f : F) * nn f false ^ (n * k) / (poly_eval_via_split_hom c t ϑ (𝒜.β f) / eval_at_derivation c t 𝒜.D) := by
    simp only [hx3, hxd]
    try rfl
  have H_product_rule : ∏ f, poly_eval_via_split_hom c t ϑ (𝒜.β f) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun f _ => hβ f
  have kernel_nonzero : ∀ {u : 𝓞 F}, u ≠ 0 → algebraMap (𝓞 F) F u ≠ 0 := fun hu h => hu (inj (by rw [h, map_zero]))
  have hunit : IsUnit (eval_at_derivation (fun o => algebraMap (𝓞 F) F (c' o)) (fun v => algebraMap (𝓞 F) F (x v)) den) := by
    refine h_first_component_4.mpr ⟨?_, ?_, isUnit_iff_ne_zero.mpr hD, fun f => isUnit_iff_ne_zero.mpr (hβ f), ?_, ?_, ?_⟩
    · exact isUnit_iff_ne_zero.mpr (kernel_nonzero h_witness_88)
    · exact isUnit_iff_ne_zero.mpr (kernel_nonzero h_degree_bound_5)
    · intro f s
      rw [hxd]
      exact isUnit_iff_ne_zero.mpr (kernel_nonzero (norm_sq_bound_5 f s).1)
    · intro j
      fin_cases j
      · exact isUnit_iff_ne_zero.mpr (kernel_nonzero h_bound_57)
      · exact isUnit_iff_ne_zero.mpr (kernel_nonzero omega1_relation)
    · rw [h_tau_3, hS]
      exact isUnit_iff_ne_zero.mpr (mul_ne_zero H_product_rule hS0)
  have hden : algebraMap (𝓞 F) F (eval_at_derivation c' x den) =
      eval_at_derivation (fun o => algebraMap (𝓞 F) F (c' o)) (fun v => algebraMap (𝓞 F) F (x v)) den := split_eval_commutes_algebra_map _ _ _
  have hrel := (h_p_witness hunit (fun l => algebraMap (𝓞 F) F (w' l))).mpr ⟨fun f s i => by
      show eval_at_derivation c t 𝒜.D * algebraMap (𝓞 F) F (ww f s i) = _
      have hw : algebraMap (𝓞 F) F (ww f s i) = algebraMap (𝓞 F) F (nn f s) *
          (poly_eval_via_split_hom c t ϑ (𝒜.z f i) / eval_at_derivation c t 𝒜.D) := ((norm_sq_bound_5 f s).2.2 i).1
      rw [hxd, hw]
      field_simp, by
      rw [h_tau_3, h_tau_3, hS, det_diophantine]
      show algebraMap (𝓞 F) F M * _ = algebraMap (𝓞 F) F U * (_ + algebraMap (𝓞 F) F μ * _)
      linear_combination (∏ f, poly_eval_via_split_hom c t ϑ (𝒜.β f)) * fiber_product_construction⟩
  have h_seminorm_le : (seminorm_structure : ℝ) * J ≤ km * J := mul_le_mul_of_nonneg_right transition_bound j_squared_eq_neg_one.le
  have existence_special_eigenvector : solution_size_constraints den num km (G ceil_ratio_k) h_main_result_11 J c' twist_unit τ map_ofReal_formula := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hmono := ((scale F).2 (G ceil_ratio_k)).2.2 (G' g) hchain.1
      have := mul_le_mul_of_nonneg_right triple_hom_le j_squared_eq_neg_one.le
      linarith only [hmono, h_sq_bound_2, this]
    · intro o
      cases o with
      | none => exact denominator_property.trans h_nonvanishing_6
      | some g => exact (hyc g (Finset.mem_univ _)).2.trans h_nonvanishing_6
    · rintro ((o | ⟨f, j⟩ | j) | o)
      · cases o with
        | none => exact ⟨denom_transfer.trans h_teichmuller_zero, le_rfl⟩
        | some l => exact ⟨(specialization_transfer_preservation_polynomial_evaluation_and_n l (Finset.mem_univ _)).2.trans h_teichmuller_zero, le_rfl⟩
      · fin_cases j
        · refine ⟨?_, ?_⟩
          · show log_house (nn f false) ≤ h_main_10 / J * J
            rw [div_mul_cancel₀ _ j_squared_eq_neg_one.ne']; exact (norm_sq_bound_5 f false).2.1
          · show h_main_10 / J ≤ km
            rw [div_le_iff₀ j_squared_eq_neg_one]; exact h_21.trans h_seminorm_le
        · refine ⟨?_, ?_⟩
          · show log_house (nn f true) ≤ h_main_10 / J * J
            rw [div_mul_cancel₀ _ j_squared_eq_neg_one.ne']; exact (norm_sq_bound_5 f true).2.1
          · show h_main_10 / J ≤ km
            rw [div_le_iff₀ j_squared_eq_neg_one]; exact h_21.trans h_seminorm_le
        · refine ⟨?_, ?_⟩
          · show log_house (tail_2 f) ≤ obtain_second_component_2 / J * J
            rw [div_mul_cancel₀ _ j_squared_eq_neg_one.ne']; exact (hyg f).1
          · show obtain_second_component_2 / J ≤ km
            rw [div_le_iff₀ j_squared_eq_neg_one]; exact fiber_product.trans h_seminorm_le
        · refine ⟨?_, le_rfl⟩
          show log_house (gg f) ≤ km * J
          exact (hyg f).2.trans h_seminorm_le
      · fin_cases j
        · refine ⟨?_, le_rfl⟩
          show log_house U ≤ km * J
          exact obtain_witness_2.trans h_seminorm_le
        · refine ⟨?_, ?_⟩
          · show log_house M ≤ log_house M / J * J
            rw [div_mul_cancel₀ _ j_squared_eq_neg_one.ne']
          · show log_house M / J ≤ km
            rw [div_le_iff₀ j_squared_eq_neg_one]
            exact (h_last_14.trans (mul_le_mul_of_nonneg_left height_bound_le_j (Nat.cast_nonneg seminorm_structure))).trans h_seminorm_le
      · cases o with
        | none =>
          refine ⟨?_, le_rfl⟩
          show log_house μ ≤ km * J
          exact obtain_component_2.trans h_seminorm_le
        | some q =>
          obtain ⟨f, s, i⟩ := q
          refine ⟨?_, ?_⟩
          · show log_house (ww f s i) ≤ h_main_10 / J * J
            rw [div_mul_cancel₀ _ j_squared_eq_neg_one.ne']; exact ((norm_sq_bound_5 f s).2.2 i).2
          · show h_main_10 / J ≤ km
            rw [div_le_iff₀ j_squared_eq_neg_one]; exact h_21.trans h_seminorm_le
    · intro h0
      have k_nonneg : eval_at_derivation c' x den = 0 := h0
      exact hunit.ne_zero (by rw [← hden, k_nonneg, map_zero])
    · intro l
      show eval_at_derivation c' x den * w' l = eval_at_derivation c' x (num l)
      apply inj
      rw [map_mul, hden, split_eval_commutes_algebra_map]
      exact hrel l
    · exact ⟨h_witness_88, (norm_le_sup_norm map_ofReal_formula).trans (denominator_property.trans sum_height_bound)⟩
  have log_sum_bound_2 : 0 ≤ log_house M / J + obtain_second_component_2 / J + ((n * k : ℕ) : ℝ) * (h_main_10 / J) := by
    have := log_house_nonneg_2 M
    have := (log_house_nonneg_2 _).trans (hyg f_i_nonzero).1
    positivity
  have h_log_bound_29 : (log_house M / J + obtain_second_component_2 / J + ((n * k : ℕ) : ℝ) * (h_main_10 / J) + 1 / km) * J ≤
      local_height_weight (twist_unit (.inl (.inr (.inr 0)))) := by
    show _ ≤ local_height_weight U
    have expand : (log_house M / J + obtain_second_component_2 / J + ((n * k : ℕ) : ℝ) * (h_main_10 / J) + 1 / km) * J =
        log_house M + (obtain_second_component_2 + ((n * k : ℕ) : ℝ) * h_main_10) + 1 / km * J := by
      field_simp
      ring
    rw [expand]
    have specialized_chart_implication : δ * J ≤ logarithmic_height_sum_diophantine_approximation_framework_2 (fun f => poly_eval_via_split_hom c t ϑ (𝒜.β f) / eval_at_derivation c t 𝒜.D) a b / finrank ℚ F := by
      rw [le_div_iff₀ moller_character_formula]; linarith only [horder]
    have h_a : (seminorm_structure : ℝ) * height_bound_constant_def F ≤ seminorm_structure * (product_triple_homomorphism * J) := mul_le_mul_of_nonneg_left height_bound_le_product (Nat.cast_nonneg seminorm_structure)
    have h_c : 4 * (seminorm_structure : ℝ) * product_triple_homomorphism * J ≤ δ * J := mul_le_mul_of_nonneg_right h_delta_le_rho_delta j_squared_eq_neg_one.le
    have h_e : 1 / (km : ℝ) * J ≤ δ / 2 * J := mul_le_mul_of_nonneg_right h_inv_km_le j_squared_eq_neg_one.le
    nlinarith only [hnorm, specialized_chart_implication, h_last_14, h_a, h_c, h_e]
  have weighted_monomial_function : ∀ (p : ℕ) [Fact p.Prime] (s : 𝓞 F →+* witt_vector_over_Zp p), km < p → IsUnit (s map_ofReal_formula) →
      decomposition_data_divisor_weight_renamings p _ n (specialize (s ∘ c') den) (fun l => specialize (s ∘ c') (num l)) independent_pair_structure.embed_option_sigma (.inr (.inr 0)) τ
        (log_house M / J + obtain_second_component_2 / J + ((n * k : ℕ) : ℝ) * (h_main_10 / J)) e km := by
    intro p _ s hp hsN
    have hu : s map_ofReal_formula * ↑hsN.unit⁻¹ = 1 := hsN.mul_val_inv
    have h_t_mem_invariant := ideal_membership_preserved_under_scaling hI map_ofReal_formula point_y_coordinate (fun g => (hyc g (Finset.mem_univ _)).1) s _ hu
    obtain ⟨m, Q, A, R, h, height_bound_with_discriminant_height_and_lattice_definitions, h_middle, h_extra_52, hQ⟩ := h_bound_95 p (by omega) _ h_t_mem_invariant
    have s_comp_c_eq : ∀ g, (s ∘ c') (some g) = (s ∘ c') none * (↑hsN.unit⁻¹ * s (point_y_coordinate g)) := fun g => by
      show s (point_y_coordinate g) = s map_ofReal_formula * (↑hsN.unit⁻¹ * s (point_y_coordinate g))
      rw [← mul_assoc, hu, one_mul]
    have hτ : ∀ f, τ (.inl (independent_pair_structure.mk_n_pair f true)) ≤ h_main_10 / J ∧ τ (.inl (.inr (.inl (f, 2)))) ≤ obtain_second_component_2 / J ∧
        ∀ i, τ (.inr (some (f, true, i))) ≤ h_main_10 / J := fun f => ⟨le_of_eq rfl, le_of_eq rfl, fun i => le_of_eq rfl⟩
    exact hk' p (s ∘ c') _ s_comp_c_eq m Q A R h height_bound_with_discriminant_height_and_lattice_definitions h_middle h_extra_52 hQ τ (h_main_10 / J) (obtain_second_component_2 / J) (div_nonneg h_nonneg_5 j_squared_eq_neg_one.le) hτ km hkk'
  have group_convolution_form := h_polynomial_bound F J _ c' twist_unit τ map_ofReal_formula existence_special_eigenvector log_sum_bound_2 h_log_bound_29 weighted_monomial_function
  exact diophantine_approximation_transfer_height_multivariate_poly_evaluation_bounds house _ mt h_degree_bound_5 (fun l => opaque_satisfies_relation_at_tau (.inl l)) (fun l => t (.inl l)) rfl (fun l => rfl)
    (fun l => (specialization_transfer_preservation_polynomial_evaluation_and_n (.inl l) (Finset.mem_univ _)).1) group_convolution_form

end bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller.uniform_filtration_lift_structure
