module

public import Proofs.pigeonhole_mod_lift
public import Proofs.predicate_height_bounds
public import Proofs.crt_and_log_bounds
public import Proofs.rational_approximation_tow
public import Proofs.height_increment_crt
public import Proofs.cone_divergence_independence
public import Proofs.equidistribution_relabeling
public import Proofs.finset_sum_pairing_identities
public import Proofs.probabilistic_independence_bounds_4

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.product_sum_tower_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

theorem log_lower_bound_1e9 {S₁ : ℝ} (h : 10 ^ 9 ≤ S₁) : 3 ≤ Real.log S₁ := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
  have he : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  have : Real.exp 1 ^ 3 ≤ 3 ^ 3 := pow_le_pow_left₀ (Real.exp_pos 1).le he 3
  rw [h3]; linarith

theorem log_upper_bound_admissible_function_sieve : Real.log 31622 ≤ 10.4 := by
  have h1 : Real.log 31622 ≤ Real.log (2 ^ 15) := Real.log_le_log (by norm_num) (by norm_num)
  rw [Real.log_pow] at h1
  push_cast at h1; linarith [Real.log_two_lt_d9]

theorem log_sqrt_upper_bound {c z S₁ radius_val θ : ℝ} (hcz : 1 ≤ c * z) (h_bound_89 : c * z ≤ S₁)
    (hS₁ : 10 ^ 9 ≤ S₁) (hδ : 1 / S₁ ≤ radius_val) (h_siegel_exists : 0 ≤ θ) (hθ : θ ≤ 1) :
    100 * (θ + 2) * √(2 * (c * z)) * (1 + Real.log (√(2 * (c * z)) / radius_val)) + 10 ≤
        1000 * √(c * z) * Real.log S₁ ∧
      100 * (θ + 2) * √(2 * (c * z)) * (1 + Real.log (√(2 * (c * z)) / radius_val)) + 10 ≤ S₁ / 2 := by
  have hS0 : 0 < S₁ := by linarith
  have h_delta_nonneg_3 : 0 < radius_val := lt_of_lt_of_le (by positivity) hδ
  have pade_approx_main : 3 ≤ Real.log S₁ := log_lower_bound_1e9 hS₁
  set L := Real.log S₁ with hL
  set t := √(c * z) with ht
  have height_eq_one_when_in_ring : 1 ≤ t := by
    rw [ht, ← Real.sqrt_one]; exact Real.sqrt_le_sqrt hcz
  have height_of_finite_family_nonneg : 0 < t := by linarith
  have hs0 : √(2 * (c * z)) = √2 * t := by rw [ht, Real.sqrt_mul (by norm_num)]
  have h_norm_sq_bound_9 : √2 ≤ 1.5 := by
    calc √2 ≤ √(1.5 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
      _ = 1.5 := Real.sqrt_sq (by norm_num)
  have h_sqrt_ineq : 0 < √2 := by positivity
  have h_log_two_nonneg : Real.log √2 ≤ 0.35 := by
    rw [Real.log_sqrt (by norm_num)]; have := Real.log_two_lt_d9; linarith
  have hu : √S₁ ^ 2 = S₁ := Real.sq_sqrt hS0.le
  have htu : t ≤ √S₁ := Real.sqrt_le_sqrt h_bound_89
  have w_log_t : Real.log t ≤ L / 2 := by
    calc Real.log t ≤ Real.log √S₁ := Real.log_le_log height_of_finite_family_nonneg htu
      _ = L / 2 := by rw [Real.log_sqrt hS0.le]
  have hinv : 1 / radius_val ≤ S₁ := by
    rw [div_le_iff₀ h_delta_nonneg_3]; rw [div_le_iff₀ hS0] at hδ; linarith
  have hB : 1 + Real.log (√(2 * (c * z)) / radius_val) ≤ 1.35 + 1.5 * L := by
    have h1 : √(2 * (c * z)) / radius_val ≤ √2 * t * S₁ := by
      rw [hs0, div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hinv (by positivity)
    have h2 : Real.log (√(2 * (c * z)) / radius_val) ≤ Real.log (√2 * t * S₁) :=
      Real.log_le_log (by rw [hs0]; positivity) h1
    rw [Real.log_mul (by positivity) hS0.ne', Real.log_mul h_sqrt_ineq.ne' height_of_finite_family_nonneg.ne'] at h2
    linarith
  have hK : 100 * (θ + 2) * √(2 * (c * z)) ≤ 450 * t := by
    rw [hs0]
    have : (θ + 2) * √2 ≤ 3 * 1.5 := mul_le_mul (by linarith) h_norm_sq_bound_9 h_sqrt_ineq.le (by norm_num)
    nlinarith
  have hK0 : 0 ≤ 100 * (θ + 2) * √(2 * (c * z)) := by positivity
  have log_bound_8 : 100 * (θ + 2) * √(2 * (c * z)) * (1 + Real.log (√(2 * (c * z)) / radius_val)) + 10 ≤
      617.5 * t + 675 * t * L := by
    have e1 := mul_le_mul_of_nonneg_left hB hK0
    have e2 := mul_le_mul_of_nonneg_right hK (by linarith : (0 : ℝ) ≤ 1.35 + 1.5 * L)
    nlinarith
  refine ⟨?_, ?_⟩
  · have : 0 ≤ t * (L - 3) := mul_nonneg height_of_finite_family_nonneg.le (by linarith)
    nlinarith
  · set u := √S₁ with hu'
    have hu0 : 31622 ≤ u := by
      rw [hu']
      calc (31622 : ℝ) = √(31622 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ √S₁ := Real.sqrt_le_sqrt (by linarith)
    have h_lo : L = 2 * Real.log u := by
      rw [hL, hu', Real.log_sqrt hS0.le]; ring
    have log_u_bound : Real.log u ≤ 9.4 + u / 31622 := by
      have h1 : Real.log u = Real.log 31622 + Real.log (u / 31622) := by
        rw [← Real.log_mul (by norm_num) (by positivity)]; congr 1; field_simp
      have h2 := Real.log_le_sub_one_of_pos (by positivity : 0 < u / 31622)
      have h3 := log_upper_bound_admissible_function_sieve
      linarith
    have l_pos : 0 ≤ L := by linarith
    have e1 : 617.5 * t + 675 * t * L ≤ 617.5 * u + 675 * u * L := by
      have := mul_le_mul_of_nonneg_right htu l_pos
      nlinarith
    have e2 : 675 * u * L ≤ 1350 * u * (9.4 + u / 31622) := by
      rw [h_lo]; have := mul_le_mul_of_nonneg_left log_u_bound (by linarith : (0 : ℝ) ≤ 1350 * u); nlinarith
    have eval_rename_sum_inr_eq_aeval_map : 0 ≤ u * (0.4573 * u - 13307.5) := mul_nonneg (by linarith) (by linarith)
    have bounded_rational_projection_from_linear_map : S₁ = u ^ 2 := hu.symm
    nlinarith


variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {σ : Type} [Fintype σ] [DecidableEq σ] {q q' : σ → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

theorem sieving_step_bound {S S₁ δ : ℝ} (hr : parameter_constraints_predicate_height_bounds S S₁ δ) (θ : ℝ≥0) (h_theta_le_bound_2 : (θ : ℝ) ≤ 1) {s : ℝ} (hs : 1 ≤ s)
    (hs₁ : s ≤ S₁) (hH : Real.log ((∏ α, (q α : ℝ)) * ∏ α, (q' α : ℝ)) ≤ s ^ 2) {y : approximation_data_field_sieve_construction w (∀ α, ZMod (q α))}
    {R D o : ℝ} (hR : R ≤ S₁) (hR' : R + 200 * s * (1 + Real.log (s / δ)) + 10 ≤ S₁)
    (hD : D ≤ S / 10 ^ 9) (h : shift_invariance_bounds y R D o) :
    shift_invariance_bounds (zmod_equidistribution_main.lift_to_product_zmod θ q' y) (R + 200 * s * (1 + Real.log (s / δ)) + 10)
      (D + 20 * S₁ ^ 6 * Real.log S) (o + 30 * δ) := by
  have hθ : (θ : ℝ) ≤ S₁ := by linarith [hr.h_height_lower_bound_2]
  have hro : height_increment_crt.main_hypothesis_bundle_main_sieve_estimate S S₁ δ := ⟨hr.h_height_lower_bound_2, hr.s1_pow_eight_le_s,
    le_trans (one_div_le_one_div_of_le (by linarith [hr.h_height_lower_bound_2]) (by linarith [hr.h_height_lower_bound_2])) hr.delta_lower_bound, hr.delta_le_one_3, hr.leaf_x⟩
  intro V hV
  obtain ⟨h1, h_eight_mul, hS, h_delta_nonneg_3, hinv, l_ne_one, -⟩ := hro.basic_open_set
  have hδ := hr.delta_lower_bound
  have hδ1 := hr.delta_le_one_3
  have nonvanishing_log_representation := hro.log_le_sqrt_bound
  have h4 := hro.log_bound_polynomial_dominates
  have hS₁ := hr.h_height_lower_bound_2
  have h_approx_cond_14 := composition_preserves_property_predicate_height_bounds (height_increment_crt.chinese_remainder_crt (q := q) q') V hV
  have hV1 : uniform_random_variable fun o => (V o).1 := composition_preserves_property_predicate_height_bounds prod_fst_is_valid V hV
  have hV2 : uniform_random_variable fun o => (V o).2 := composition_preserves_property_predicate_height_bounds prod_snd_is_valid V hV
  have integral_valued_implies_bounded_denominator := height_increment_crt.prod_zmod_moduli_at_least_one q
  have h_deriv_ne_zero := height_increment_crt.prod_zmod_moduli_at_least_one q'
  have hlq : Real.log ((∏ α, (q α : ℝ)) * ∏ α, (q' α : ℝ)) =
      Real.log (∏ α, (q α : ℝ)) + Real.log (∏ α, (q' α : ℝ)) := Real.log_mul (by positivity) (by positivity)
  have h_l_ne_one : 0 ≤ Real.log (∏ α, (q α : ℝ)) := Real.log_nonneg integral_valued_implies_bounded_denominator
  have h_log_two_2 : 0 ≤ Real.log (∏ α, (q' α : ℝ)) := Real.log_nonneg h_deriv_ne_zero
  have jac_det_field : Loc fun o => (V o).1 := hV.1.comp Prod.fst
  have hZ2 : Loc fun o => (V o).2 := hV.1.comp Prod.snd
  have h_continuous_on_3 : H (fun o => (V o).1) ≤ s ^ 2 := by
    rw [uniform_random_variable.H hV1, height_increment_crt.card_pi_zmod_eq_prod]
    linarith
  have h_sub_map_le_sub : H (fun o => (V o).2) ≤ s ^ 2 := by
    rw [uniform_random_variable.H hV2, height_increment_crt.card_pi_zmod_eq_prod]
    linarith
  have special_repr_impl : Real.log (Fintype.card ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)))) ≤ s ^ 2 := by
    rw [Fintype.card_prod, Nat.cast_mul, height_increment_crt.card_pi_zmod_eq_prod, height_increment_crt.card_pi_zmod_eq_prod]
    exact hH
  have h_main_agr_result : 0 ≤ Real.log (s / δ) := Real.log_nonneg (by rw [le_div_iff₀ h_delta_nonneg_3]; linarith)
  have h_siegel_exists : (0 : ℝ) ≤ θ := NNReal.coe_nonneg θ
  have h_theta_bound_14 : 0 ≤ (θ : ℝ) * s := mul_nonneg h_siegel_exists (by linarith)
  have h_theta_sigma_nonneg : 0 ≤ (θ : ℝ) * s * Real.log (s / δ) := mul_nonneg h_theta_bound_14 h_main_agr_result
  have h_sigma_fix : 0 ≤ s * Real.log (s / δ) := mul_nonneg (by linarith) h_main_agr_result
  have h_delta_in_prime : 0 ≤ (θ : ℝ) * δ := mul_nonneg h_siegel_exists h_delta_nonneg_3.le
  have theta_s_le_s : (θ : ℝ) * s ≤ s := by nlinarith
  have h_theta_mul_le : (θ : ℝ) * s * Real.log (s / δ) ≤ s * Real.log (s / δ) := mul_le_mul_of_nonneg_right theta_s_le_s h_main_agr_result
  have h_theta_delta : (θ : ℝ) * δ ≤ δ := by nlinarith
  have h2 : ((2 : ℝ≥0) : ℝ) = 2 := by norm_num
  have hη : 1 / (8 * S₁) ≤ δ / 8 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have := hδ
    rw [div_le_iff₀ (by positivity)] at this
    linarith
  have eta_le_one : δ / 8 ≤ 1 := by linarith
  have h_eta_in_set : 1 / S ≤ δ / 8 := le_trans (one_div_le_one_div_of_le (by positivity) h_eight_mul) hη
  have reduction_coordinate_height_dichotomy : 0 ≤ S₁ ^ 6 * Real.log S := by positivity
  have h_iter_le : ((2 : ℝ≥0) : ℝ) ≤ S₁ := by rw [h2]; linarith
  have hA1 := height_increment_crt.height_increment_step hro (h _ h_approx_cond_14) hR (by linarith) θ hθ hZ2 hs hs₁ h_sub_map_le_sub h_eta_in_set eta_le_one
  have hA2 := height_increment_crt.height_increment_step hro hA1 (by linarith) (by linarith) 2 h_iter_le jac_det_field hs hs₁ h_continuous_on_3 h_eta_in_set eta_le_one
  rw [h2] at hA2
  have coeff_map_2 := height_increment_crt.height_increment_step hro hA2 (by linarith) (by linarith) 2 h_iter_le hZ2 hs hs₁ h_sub_map_le_sub h_eta_in_set eta_le_one
  rw [h2] at coeff_map_2
  have hfix := (perturbed_element_construction 2 Prod.snd (perturbed_element_construction 2 Prod.fst (product_structure_q_qprime θ q' y))).fix V hV
  have homogeneous_ideal_mem := height_increment_crt.tow_bound hro hη eta_le_one hV hfix 2 h_iter_le hs hs₁ special_repr_impl coeff_map_2 (by rw [h2]; linarith) (by linarith)
  rw [h2] at homogeneous_ideal_mem
  have ideal_to_etale := height_increment_crt.height_increment_step hro homogeneous_ideal_mem (by linarith) (by linarith) θ hθ jac_det_field hs hs₁ h_continuous_on_3 h_eta_in_set eta_le_one
  have perturbed_fix := (perturbed_element_construction θ Prod.fst (single_step 2 Prod.fst Prod.snd (product_structure_q_qprime θ q' y))).fix V hV
  have h_a_pow_bound := height_increment_crt.tow_bound hro hη eta_le_one hV perturbed_fix θ hθ hs hs₁ special_repr_impl ideal_to_etale (by linarith) (by linarith)
  exact main_construction_data_additive_combinatorics_sieve.approximation_sequence.mono _ h_a_pow_bound (by linarith) (by linarith) (by linarith)

theorem swap_pi_index {κ : Type} [Fintype κ] [DecidableEq κ] {m : κ → ℕ} [∀ k, NeZero (m k)]
    {X : product_finite_type → ∀ k, ZMod (m k)} (hX : uniform_random_variable X) : mutually_independent fun k o => X o k := by
  refine ⟨fun k => (additive_combinatorics_sieve.independent_projection_additive_combinatorics_sieve (X := fun k o => X o k) hX k).1, fun c => ?_⟩
  have h1 : probability_x (fun ω => ∀ k, X ω k = c k) = 1 / Fintype.card (∀ k, ZMod (m k)) := by
    rw [← hX.2 c]
    congr 1
    funext ω
    exact propext funext_iff.symm
  have h2 : ∀ k, probability_x (fun ω => X ω k = c k) = 1 / (m k : ℝ) := by
    intro k
    rw [(additive_combinatorics_sieve.independent_projection_additive_combinatorics_sieve (X := fun k o => X o k) hX k).2 (c k), ZMod.card]
  rw [h1, Finset.prod_congr rfl fun k _ => h2 k, Fintype.card_pi]
  simp [ZMod.card]

theorem sum_pi_equiv_prod_pi_zero (A : ∀ α, approximation_data_field_sieve_construction w (ZMod (q α))) (B : ∀ α, approximation_data_field_sieve_construction w (ZMod (q' α))) :
    corner_distance_structure (preimage_2 (Equiv.sumPiEquivProdPi fun s => ZMod (Sum.elim q q' s)) (probabilistic_independence_bounds.equiv_is_valid _)
        (approximation_data_field_sieve_construction.box (approximation_data_field_sieve_construction.iInf_mem_x A) (approximation_data_field_sieve_construction.iInf_mem_x B)))
      (approximation_data_field_sieve_construction.iInf_mem_x fun s => Sum.rec (motive := fun s => approximation_data_field_sieve_construction w (ZMod (Sum.elim q q' s))) A B s) 0 := by
  intro X hX
  have four_k_eq : ∀ s, uniform_random_variable fun o => X o s := fun s => additive_combinatorics_sieve.independent_projection_additive_combinatorics_sieve (X := fun s o => X o s) hX s
  obtain ⟨𝒦, cone_indep_bounds, hmem, -⟩ := exists_normed_set_containing_family (W := w.A.toadmissible_structure_entropy_decomposition_determinant) (swap_pi_index hX)
    (x := fun s => (Sum.rec (motive := fun s => approximation_data_field_sieve_construction w (ZMod (Sum.elim q q' s))) A B s).Y fun o => X o s)
    (fun s => ⟨zero_norm_implies_special_property ((Sum.rec (motive := fun s => approximation_data_field_sieve_construction w (ZMod (Sum.elim q q' s))) A B s).mean _ (four_k_eq s)),
      (Sum.rec (motive := fun s => approximation_data_field_sieve_construction w (ZMod (Sum.elim q q' s))) A B s).fix _ (four_k_eq s)⟩)
  have huniv : (Finset.univ : Finset (σ ⊕ σ)) =
      Finset.univ.map Function.Embedding.inl ∪ Finset.univ.map Function.Embedding.inr := by
    ext x
    cases x <;> simp
  have key : (approximation_data_field_sieve_construction.iInf_mem_x fun s => Sum.rec (motive := fun s => approximation_data_field_sieve_construction w (ZMod (Sum.elim q q' s))) A B s).Y X =
      (preimage_2 (Equiv.sumPiEquivProdPi fun s => ZMod (Sum.elim q q' s)) (probabilistic_independence_bounds.equiv_is_valid _)
        (approximation_data_field_sieve_construction.box (approximation_data_field_sieve_construction.iInf_mem_x A) (approximation_data_field_sieve_construction.iInf_mem_x B))).Y X := by
    change span_of_finset_pairwise Finset.univ (fun s => (Sum.rec (motive := fun s => approximation_data_field_sieve_construction w (ZMod (Sum.elim q q' s))) A B s).Y
        fun o => X o s) =
      span_of_finset_pairwise Finset.univ (fun α => (A α).Y fun o => X o (Sum.inl α)) ⊞₂
        span_of_finset_pairwise Finset.univ (fun α => (B α).Y fun o => X o (Sum.inr α))
    rw [huniv, normed_smul_metric_space.convex_hull_like_set.sum_disjoint_union_cone_finite_sum cone_indep_bounds (Finset.disjoint_map_inl_map_inr _ _) (fun i _ => hmem i),
      normed_smul_metric_space.convex_hull_like_set.sum_embedding_map cone_indep_bounds _ (fun i _ => hmem (Function.Embedding.inl i)),
      normed_smul_metric_space.convex_hull_like_set.sum_embedding_map cone_indep_bounds _ (fun i _ => hmem (Function.Embedding.inr i))]
    rfl
  rw [← key, dist_self]

end spectral_character_approximation.product_sum_tower_bounds
