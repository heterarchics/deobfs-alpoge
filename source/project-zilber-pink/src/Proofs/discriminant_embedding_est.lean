module
public import Proofs.galois_approximation_3
import Proofs.finset_sum_pair_ops
import Proofs.covering_contraction_bounds
import Proofs.combined_jacobian_sieve
import Proofs.density_parameter_bound
import Proofs.cone_module_rational_approx
import Proofs.galois_valuation_product
import Proofs.mollifier_convolution

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation.discriminant_embedding_estimates
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem discriminant_bound_discriminant_embedding_estimates (sc : sieve_parameter_context) {X : ℝ} (h_log_height_nonneg_3 : 0 ≤ X) (hX : X ≤ 1728 * sc.G ^ 6) :
    X / (sc.e / 6) ^ 3 ≤ sc.ω.Λ := by
  have hT := sc.sc_T_lower_bound
  have h_ideal_gen_prop := sc.t_upper_bound
  have hep := sc.chain_edge_lengths_positive
  have he1 : sc.e ≤ 1 := sc.degree_bound_under_map_over_morphism.trans (by
    rw [div_le_iff₀ (by linarith)]; linarith)
  have hG : (100 : ℝ) ≤ sc.G := hT.trans h_ideal_gen_prop
  have hΛ := sc.scale_bound
  rw [div_pow] at hΛ
  refine le_trans ?_ hΛ
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h_pow_le_one_3 : sc.e ^ 17 ≤ 1 := pow_le_one₀ hep.le he1
  have gamma_fourteen_nonneg : (1728 * 216 : ℝ) ≤ sc.G ^ 14 :=
    calc (1728 * 216 : ℝ) ≤ 100 ^ 14 := by norm_num
      _ ≤ sc.G ^ 14 := pow_le_pow_left₀ (by norm_num) hG 14
  have h1 : X * sc.e ^ 17 ≤ 1728 * sc.G ^ 6 := (mul_le_of_le_one_right h_log_height_nonneg_3 h_pow_le_one_3).trans hX
  have gram_det_to_integrality : 0 ≤ sc.G ^ 6 := by positivity
  have h2 : X * sc.e ^ 17 * 216 ≤ sc.G ^ 6 * sc.G ^ 14 := by nlinarith
  have h_ratio_bound_4 : 0 ≤ sc.e ^ 3 / 216 := by positivity
  calc X * sc.e ^ 20 = (X * sc.e ^ 17 * 216) * (sc.e ^ 3 / 216) := by ring
    _ ≤ (sc.G ^ 6 * sc.G ^ 14) * (sc.e ^ 3 / 216) := mul_le_mul_of_nonneg_right h2 h_ratio_bound_4
    _ = sc.G ^ 20 * (sc.e / 6) ^ 3 := by ring

set_option maxHeartbeats 800000 in
theorem sum_of_embeddings_estimate (w : main_construction_data_additive_combinatorics_sieve L) {sc : sieve_parameter_context} {ν : Type} [Fintype ν] [DecidableEq ν] {ι₁ ι₂ : Type}
    (s₁ : Finset ι₁) (s₂ : Finset ι₂) {N : ℕ} (hs : s₁.card + s₂.card ≤ N) (hN : 1 ≤ N)
    (e₁ : ι₁ → ν × (L ≃ₐ[ℚ] L)) (e₂ : ι₂ → ν × (L ≃ₐ[ℚ] L))
    (he₁ : ∀ i ∈ s₁, ∀ j ∈ s₁, e₁ i = e₁ j → i = j) (he₂ : ∀ i ∈ s₂, ∀ j ∈ s₂, e₂ i = e₂ j → i = j)
    (h_neq_embed : ∀ i ∈ s₁, ∀ j ∈ s₂, e₁ i ≠ e₂ j) (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0)
    (ha0 : ∀ α, (∀ i ∈ s₁, e₁ i ≠ α) → (∀ j ∈ s₂, e₂ j ≠ α) → a α = 0) (ha : ∀ α, decreasing_truncated_sequence_prop sc.n (a α))
    {q₁ : ι₁ → ℕ} [∀ i, NeZero (q₁ i)] {q₂ : ι₂ → ℕ} [∀ i, NeZero (q₂ i)] {G₀ e₀ ε₀ : ℝ}
    (J₁ : ∀ i, w.approximation_structure_field_sieve_construction sc.ω (e₁ i).2 (q₁ i) sc.n (a (e₁ i)) G₀ G₀ e₀ sc.τ ε₀)
    (J₂ : ∀ j, w.approximation_structure_field_sieve_construction sc.ω (e₂ j).2 (q₂ j) sc.n (a (e₂ j)) G₀ G₀ e₀ sc.τ ε₀) (hω : w.monotone_predicate_le sc.ω)
    (hε₀ : 0 ≤ ε₀) (Z₁ : ∀ i, saturation_set → uniform_ball w.D (q₁ i)) (finite_reindex_prop : ∀ i ∈ s₁, proper_analytic_action_data (Z₁ i))
    (Z₂ : ∀ j, saturation_set → uniform_ball w.D (q₂ j)) (h_decay : ∀ j ∈ s₂, proper_analytic_action_data (Z₂ j)) (V : ν → saturation_set → 𝓞 L)
    (hV₁ : ∀ i ∈ s₁, V (e₁ i).1 = w.twisted_module_map 1 (Z₁ i)) (hV₂ : ∀ j ∈ s₂, V (e₂ j).1 = w.twisted_module_map 1 (Z₂ j))
    (he₀ : 0 < e₀) (hε : N * ε₀ + sc.e / 2 ≤ 1 / 10) (coroot_commutes_with_other_e : 3600 * N * e₀ ≤ sc.e) (hG₀ : 1 ≤ G₀)
    (log_ratio_bound_2 : Real.log (G₀ / e₀) ≤ sc.T) (hN' : (N : ℝ) ≤ Real.exp sc.T)
    (hG : (50 * w.supported_by_K_only * ((N : ℝ) + 2) ^ 2 * sc.T) ^ 2 * G₀ ≤ sc.G) :
    w.good_reduction_element sc a V ((span_of_finset_pairwise s₁ fun i => (J₁ i).Y (Z₁ i)) ⊞₂ span_of_finset_pairwise s₂ fun j => (J₂ j).Y (Z₂ j)) := by
  rename_i h_frobenius_defect_eq _ _
  clear h_frobenius_defect_eq
  classical
  have hT := sc.sc_T_lower_bound
  have h_ideal_gen_prop := sc.t_upper_bound
  have hep := sc.chain_edge_lengths_positive
  have he1 : sc.e ≤ 1 / 100 := sc.degree_bound_under_map_over_morphism.trans (by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
  have hdc : (Fintype.card w.D : ℝ) ≤ w.supported_by_K_only := w.card_D_le_bound
  have moller_column_decomposition : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_D_ge_one
  have hc1 : (1 : ℝ) ≤ w.supported_by_K_only := moller_column_decomposition.trans hdc
  have hc0 : 0 ≤ w.supported_by_K_only := by linarith
  have term_hjesdr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h_pos_n : (0 : ℝ) < N := by linarith
  have h_g0_pos : (0 : ℝ) < G₀ := by linarith
  have hs₁ : s₁.card ≤ N := le_trans (Nat.le_add_right _ _) hs
  have hs₂ : s₂.card ≤ N := le_trans (Nat.le_add_left _ _) hs
  obtain ⟨K, h_k_def_2⟩ : ∃ K : ℝ, K = w.supported_by_K_only * (N : ℝ) ^ 2 * sc.T * G₀ := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [h_k_def_2]; positivity
  have h_meet_step : (1 : ℝ) ≤ N * sc.T := one_le_mul_of_one_le_of_one_le term_hjesdr (by linarith)
  have noetherian_factorization : (N : ℝ) * G₀ ≤ K := by
    have h1 : (N : ℝ) ≤ N ^ 2 * sc.T :=
      calc (N : ℝ) = N * 1 := (mul_one _).symm
        _ ≤ N * (N * sc.T) := mul_le_mul_of_nonneg_left h_meet_step h_pos_n.le
        _ = N ^ 2 * sc.T := by ring
    have h2 : (N : ℝ) ^ 2 * sc.T ≤ w.supported_by_K_only * (N ^ 2 * sc.T) := le_mul_of_one_le_left (by positivity) hc1
    calc (N : ℝ) * G₀ ≤ (N ^ 2 * sc.T) * G₀ := mul_le_mul_of_nonneg_right h1 h_g0_pos.le
      _ ≤ (w.supported_by_K_only * (N ^ 2 * sc.T)) * G₀ := mul_le_mul_of_nonneg_right h2 h_g0_pos.le
      _ = K := by rw [h_k_def_2]; ring
  have h_det_norm_lower_bound : 100 * K ≤ sc.G := by
    obtain ⟨Y, h_y_def_4⟩ : ∃ Y : ℝ, Y = w.supported_by_K_only * ((N : ℝ) + 2) ^ 2 * sc.T := ⟨_, rfl⟩
    have h_r_bound_le_qy : 1 ≤ Y := by
      rw [h_y_def_4]
      have h1 : (1 : ℝ) ≤ ((N : ℝ) + 2) ^ 2 := one_le_pow₀ (by linarith)
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hc1 h1) (by linarith)
    have h_canonical_choice : K ≤ Y * G₀ := by
      rw [h_k_def_2, h_y_def_4]
      have h1 : (N : ℝ) ^ 2 ≤ ((N : ℝ) + 2) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
      have h2 : w.supported_by_K_only * (N : ℝ) ^ 2 * sc.T ≤ w.supported_by_K_only * ((N : ℝ) + 2) ^ 2 * sc.T := by gcongr
      exact mul_le_mul_of_nonneg_right h2 h_g0_pos.le
    have e2 : (50 * w.supported_by_K_only * ((N : ℝ) + 2) ^ 2 * sc.T) ^ 2 * G₀ = 2500 * Y ^ 2 * G₀ := by rw [h_y_def_4]; ring
    rw [e2] at hG
    have h_le_y_prime : Y ≤ Y ^ 2 := by rw [sq]; exact le_mul_of_one_le_right (by linarith) h_r_bound_le_qy
    have h3 := mul_le_mul_of_nonneg_right h_le_y_prime h_g0_pos.le
    have h4 : 0 ≤ Y * G₀ := by positivity
    linarith
  have h_order_monotone : 50 * w.supported_by_K_only * (N : ℝ) ^ 2 * sc.T * G₀ ≤ sc.G := by
    have e : 50 * w.supported_by_K_only * (N : ℝ) ^ 2 * sc.T * G₀ = 50 * K := by rw [h_k_def_2]; ring
    rw [e]; linarith
  have hNe : (0 : ℝ) ≤ N * e₀ := by positivity
  have e_le_n_e : e₀ ≤ N * e₀ := le_mul_of_one_le_left he₀.le term_hjesdr
  have h_one_le_half_div : e₀ ≤ 1 := by linarith
  obtain ⟨S, h_s_def_3⟩ : ∃ S : ℝ, S = N * (G₀ + 2) := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by rw [h_s_def_3]; positivity
  have det_diophantine : S ≤ 3 * N * G₀ := by
    have h := mul_le_mul_of_nonneg_left hG₀ (by positivity : (0 : ℝ) ≤ 2 * N)
    rw [h_s_def_3]
    linarith
  have hS1 : 3 ≤ S := by
    have h := mul_le_mul term_hjesdr (by linarith : (3 : ℝ) ≤ G₀ + 2) (by norm_num) h_pos_n.le
    rw [h_s_def_3]; linarith
  have h_iter_le : 2 * S / e₀ ≤ 6 * N * (G₀ / e₀) := by
    rw [show 6 * (N : ℝ) * (G₀ / e₀) = 6 * N * G₀ / e₀ by ring]
    exact div_le_div_of_nonneg_right (by linarith) he₀.le
  have hpos : 0 < 2 * S / e₀ := by positivity
  have l_pos : 0 ≤ Real.log (2 * S / e₀) := Real.log_nonneg (by rw [le_div_iff₀ he₀]; linarith)
  have hL : Real.log (2 * S / e₀) ≤ 3 * sc.T := by
    have h_mem_cast : Real.log N ≤ sc.T := by
      calc Real.log N ≤ Real.log (Real.exp sc.T) := Real.log_le_log h_pos_n hN'
        _ = sc.T := Real.log_exp _
    have reduction_coordinate_height_dichotomy : Real.log 6 ≤ 5 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 6); linarith
    calc Real.log (2 * S / e₀) ≤ Real.log (6 * N * (G₀ / e₀)) := Real.log_le_log hpos h_iter_le
      _ = Real.log 6 + Real.log N + Real.log (G₀ / e₀) := by
          rw [Real.log_mul (mul_pos (by norm_num) h_pos_n).ne' (div_pos h_g0_pos he₀).ne',
            Real.log_mul (by norm_num) h_pos_n.ne']
      _ ≤ 3 * sc.T := by linarith
  obtain ⟨auxiliary_structure_hypotheses_transcendence_flatness_framework, hessian_def⟩ : ∃ auxiliary_structure_hypotheses_transcendence_flatness_framework : ℝ, auxiliary_structure_hypotheses_transcendence_flatness_framework = Real.log (2 * S / e₀) := ⟨_, rfl⟩
  rw [← hessian_def] at l_pos hL
  obtain ⟨rational_bounded_by, height_axiom⟩ : ∃ rational_bounded_by : ℝ, rational_bounded_by = N * G₀ + w.supported_by_K_only * N * S * auxiliary_structure_hypotheses_transcendence_flatness_framework := ⟨_, rfl⟩
  have sl_condition : S * auxiliary_structure_hypotheses_transcendence_flatness_framework ≤ (3 * N * G₀) * (3 * sc.T) := mul_le_mul det_diophantine hL l_pos (by positivity)
  have nonneg_product_5 : 0 ≤ w.supported_by_K_only * N * (S * auxiliary_structure_hypotheses_transcendence_flatness_framework) := mul_nonneg (by positivity) (mul_nonneg hS0 l_pos)
  have height_nonneg_2 : 0 ≤ rational_bounded_by := by
    rw [height_axiom]
    have h1 : 0 ≤ (N : ℝ) * G₀ := by positivity
    have e : w.supported_by_K_only * N * S * auxiliary_structure_hypotheses_transcendence_flatness_framework = w.supported_by_K_only * N * (S * auxiliary_structure_hypotheses_transcendence_flatness_framework) := by ring
    linarith
  have h_height_bound_39 : rational_bounded_by ≤ 10 * K := by
    have h1 : w.supported_by_K_only * (N : ℝ) * (S * auxiliary_structure_hypotheses_transcendence_flatness_framework) ≤ w.supported_by_K_only * N * ((3 * N * G₀) * (3 * sc.T)) :=
      mul_le_mul_of_nonneg_left sl_condition (by positivity)
    have h5 : w.supported_by_K_only * N * ((3 * N * G₀) * (3 * sc.T)) = 9 * K := by rw [h_k_def_2]; ring
    have reduction_coordinate_height_dichotomy : w.supported_by_K_only * N * S * auxiliary_structure_hypotheses_transcendence_flatness_framework = w.supported_by_K_only * N * (S * auxiliary_structure_hypotheses_transcendence_flatness_framework) := by ring
    rw [height_axiom, reduction_coordinate_height_dichotomy]
    linarith
  have norm_pos_2 : 0 ≤ sc.G := by linarith
  have height_le_sc : rational_bounded_by ≤ sc.G := by linarith
  have h_s_upper_bound : S ≤ sc.G := by linarith
  have three_n_le_gn : (N : ℝ) ≤ sc.G := by
    have h := le_mul_of_one_le_right h_pos_n.le hG₀
    linarith
  have h_alg_map_in_e : w.supported_by_K_only ≤ K := by
    have h1 : (1 : ℝ) ≤ N ^ 2 * sc.T * G₀ :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ term_hjesdr) (by linarith)) hG₀
    have e : K = w.supported_by_K_only * (N ^ 2 * sc.T * G₀) := by rw [h_k_def_2]; ring
    rw [e]; exact le_mul_of_one_le_right hc0 h1
  have d_hyp : (Fintype.card w.D : ℝ) ≤ sc.G := by linarith
  have h_lambda1 : (Fintype.card w.D : ℝ) * (8 * S * N ^ 3 * (N * G₀ + w.supported_by_K_only * N * S * Real.log (2 * S / e₀))) /
      (sc.e / 6) ^ 3 ≤ sc.ω.Λ := by
    rw [← hessian_def, ← height_axiom]
    refine discriminant_bound_discriminant_embedding_estimates sc (by positivity) ?_
    have h_scaled_bound_9 : (N : ℝ) ^ 3 ≤ sc.G ^ 3 := pow_le_pow_left₀ (by positivity) three_n_le_gn 3
    have h_mul_le_2 : S * N ^ 3 ≤ sc.G * sc.G ^ 3 := mul_le_mul h_s_upper_bound h_scaled_bound_9 (by positivity) norm_pos_2
    have h_height_bound_7 : S * N ^ 3 * rational_bounded_by ≤ sc.G * sc.G ^ 3 * sc.G := mul_le_mul h_mul_le_2 height_le_sc height_nonneg_2 (by positivity)
    have hX : (Fintype.card w.D : ℝ) * (S * N ^ 3 * rational_bounded_by) ≤ sc.G * (sc.G * sc.G ^ 3 * sc.G) :=
      mul_le_mul d_hyp h_height_bound_7 (by positivity) norm_pos_2
    have gram_det_to_integrality : 0 ≤ sc.G ^ 6 := by positivity
    have e1 : (Fintype.card w.D : ℝ) * (8 * S * N ^ 3 * rational_bounded_by) = 8 * ((Fintype.card w.D : ℝ) * (S * N ^ 3 * rational_bounded_by)) := by
      ring
    have e2 : sc.G * (sc.G * sc.G ^ 3 * sc.G) = sc.G ^ 6 := by ring
    rw [e1]; rw [e2] at hX
    linarith
  obtain ⟨h_approx_bound_10, approx_comb_bound⟩ := w.approximate_linear_combination_bound s₁ hs₁ hN (fun i => (J₁ i).Y (Z₁ i)) (fun _ => 1) sc.ω hω
    (fun i hi => ((J₁ i).valid_implies_well_formed _ (finite_reindex_prop i hi)).step_mean) (fun i hi => (J₁ i).approx _ (finite_reindex_prop i hi)) (fun _ _ => le_rfl)
    hG₀ (by linarith) he₀ h_one_le_half_div (by positivity) h_s_def_3 h_lambda1
  obtain ⟨approx_bound_result, h_approx_bound_16⟩ := w.approximate_linear_combination_bound s₂ hs₂ hN (fun j => (J₂ j).Y (Z₂ j)) (fun _ => 1) sc.ω hω
    (fun j hj => ((J₂ j).valid_implies_well_formed _ (h_decay j hj)).step_mean) (fun j hj => (J₂ j).approx _ (h_decay j hj)) (fun _ _ => le_rfl)
    hG₀ (by linarith) he₀ h_one_le_half_div (by positivity) h_s_def_3 h_lambda1
  simp only [one_smul] at h_approx_bound_10 approx_comb_bound approx_bound_result h_approx_bound_16
  rw [← hessian_def, ← height_axiom] at h_approx_bound_10 approx_bound_result
  have hm₁ := w.sum_vanishes s₁ _ fun i hi => ((J₁ i).valid_implies_well_formed _ (finite_reindex_prop i hi)).step_mean
  have hm₂ := w.sum_vanishes s₂ _ fun j hj => ((J₂ j).valid_implies_well_formed _ (h_decay j hj)).step_mean
  set x₁ := span_of_finset_pairwise s₁ fun i => (J₁ i).Y (Z₁ i) with hx₁
  set x₂ := span_of_finset_pairwise s₂ fun j => (J₂ j).Y (Z₂ j) with hx₂
  have h_pow_le_pow_30 : 20 * (N : ℝ) * e₀ ≤ 1 := by linarith
  have h_pos_product_7 : 0 < 20 * (N : ℝ) * e₀ := by positivity
  obtain ⟨extended_structure_polynomial_ring_hom_triangulation, finsupp_set_property⟩ : ∃ extended_structure_polynomial_ring_hom_triangulation : ℝ, extended_structure_polynomial_ring_hom_triangulation = 2 * (2 * S + 2) := ⟨_, rfl⟩
  have h_one_le_mul_2 : (1 : ℝ) ≤ N * G₀ := one_le_mul_of_one_le_of_one_le term_hjesdr hG₀
  have poly_ring_hom_triangulation_bound : extended_structure_polynomial_ring_hom_triangulation ≤ 16 * (N * G₀) := by rw [finsupp_set_property]; linarith
  have h_poly_pos : 0 < extended_structure_polynomial_ring_hom_triangulation := by rw [finsupp_set_property]; linarith
  obtain ⟨h_log_value, h_log_value_2⟩ : ∃ h_log_value : ℝ, h_log_value = Real.log (2 * extended_structure_polynomial_ring_hom_triangulation / (20 * N * e₀)) := ⟨_, rfl⟩
  have nonneg_bound : 0 ≤ h_log_value := by
    rw [h_log_value_2]
    exact Real.log_nonneg (by rw [le_div_iff₀ h_pos_product_7]; linarith)
  have h_le_two_t : h_log_value ≤ 2 * sc.T := by
    have pair_fst_arg : 2 * extended_structure_polynomial_ring_hom_triangulation / (20 * N * e₀) ≤ 2 * (G₀ / e₀) := by
      rw [div_le_iff₀ h_pos_product_7]
      have e : 2 * (G₀ / e₀) * (20 * N * e₀) = 40 * (N * G₀) := by field_simp; ring
      rw [e]; linarith
    have h2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
    have hl : Real.log (2 * extended_structure_polynomial_ring_hom_triangulation / (20 * N * e₀)) ≤ Real.log (2 * (G₀ / e₀)) :=
      Real.log_le_log (by positivity) pair_fst_arg
    rw [Real.log_mul (by norm_num) (div_pos h_g0_pos he₀).ne'] at hl
    rw [h_log_value_2]; linarith
  obtain ⟨etale_lifting, etale_lifting_value⟩ : ∃ etale_lifting : ℝ, etale_lifting = 2 * rational_bounded_by + w.supported_by_K_only * 2 * extended_structure_polynomial_ring_hom_triangulation * h_log_value := ⟨_, rfl⟩
  have h_cn_le_t_div_69 : w.supported_by_K_only * N * sc.T * G₀ ≤ K := by
    have h1 : (N : ℝ) ≤ N ^ 2 := by rw [sq]; exact le_mul_of_one_le_right h_pos_n.le term_hjesdr
    rw [h_k_def_2]
    have h2 : w.supported_by_K_only * N * sc.T * G₀ = (N : ℝ) * (w.supported_by_K_only * sc.T * G₀) := by ring
    have h3 : w.supported_by_K_only * (N : ℝ) ^ 2 * sc.T * G₀ = (N : ℝ) ^ 2 * (w.supported_by_K_only * sc.T * G₀) := by ring
    rw [h2, h3]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have term_jhwygc : 0 ≤ etale_lifting := by rw [etale_lifting_value]; positivity
  have h_etale_le_g : etale_lifting ≤ sc.G := by
    have h1 : w.supported_by_K_only * 2 * extended_structure_polynomial_ring_hom_triangulation * h_log_value ≤ w.supported_by_K_only * 2 * (16 * (N * G₀)) * (2 * sc.T) := by
      have norm_inv_two_complex_le_one : 0 ≤ w.supported_by_K_only * 2 := by positivity
      exact mul_le_mul (mul_le_mul_of_nonneg_left poly_ring_hom_triangulation_bound norm_inv_two_complex_le_one) h_le_two_t nonneg_bound (by positivity)
    have e : w.supported_by_K_only * 2 * (16 * (N * G₀)) * (2 * sc.T) = 64 * (w.supported_by_K_only * N * sc.T * G₀) := by ring
    rw [etale_lifting_value]; linarith
  have h_degree_bound_25 : 2 * extended_structure_polynomial_ring_hom_triangulation ≤ sc.G := by linarith
  have def_x : (Fintype.card w.D : ℝ) * (8 * extended_structure_polynomial_ring_hom_triangulation * ((2 : ℕ) : ℝ) ^ 3 * (((2 : ℕ) : ℝ) * rational_bounded_by +
      w.supported_by_K_only * ((2 : ℕ) : ℝ) * extended_structure_polynomial_ring_hom_triangulation * Real.log (2 * extended_structure_polynomial_ring_hom_triangulation / (20 * N * e₀)))) / (sc.e / 6) ^ 3 ≤ sc.ω.Λ := by
    push_cast
    rw [← h_log_value_2, ← etale_lifting_value]
    refine discriminant_bound_discriminant_embedding_estimates sc (by positivity) ?_
    have hSB : extended_structure_polynomial_ring_hom_triangulation * etale_lifting ≤ sc.G * sc.G := mul_le_mul (by linarith) h_etale_le_g term_jhwygc norm_pos_2
    have hX : (Fintype.card w.D : ℝ) * (extended_structure_polynomial_ring_hom_triangulation * etale_lifting) ≤ sc.G * (sc.G * sc.G) :=
      mul_le_mul d_hyp hSB (by positivity) norm_pos_2
    have field_descent_to_valuation : sc.G * (sc.G * sc.G) ≤ sc.G ^ 6 := by
      have h1 : (1 : ℝ) ≤ sc.G ^ 3 := one_le_pow₀ (by linarith)
      have e : sc.G ^ 6 = sc.G ^ 3 * sc.G ^ 3 := by ring
      rw [e, show sc.G * (sc.G * sc.G) = sc.G ^ 3 by ring]
      exact le_mul_of_one_le_right (by positivity) h1
    have e1 : (Fintype.card w.D : ℝ) * (8 * extended_structure_polynomial_ring_hom_triangulation * 2 ^ 3 * etale_lifting) = 64 * ((Fintype.card w.D : ℝ) * (extended_structure_polynomial_ring_hom_triangulation * etale_lifting)) := by ring
    rw [e1]
    have gram_det_to_integrality : 0 ≤ sc.G ^ 6 := by positivity
    linarith
  have kernel_nonzero_result : extended_structure_polynomial_ring_hom_triangulation = ((2 : ℕ) : ℝ) * (2 * S + 2) := by rw [finsupp_set_property]; norm_num
  obtain ⟨lt_max_right, finite_prod_swap⟩ := w.approximate_linear_combination_bound (Finset.univ : Finset (Fin 2)) (N := 2) (by simp) (by norm_num)
    ![x₁, x₂] (fun _ => 1) sc.ω hω (R₀ := 2 * S) (B₀ := rational_bounded_by) (e₀ := 20 * N * e₀) (e₁ := sc.e / 6)
    (fun k _ => by fin_cases k; exacts [hm₁, hm₂]) (fun k _ => by fin_cases k; exacts [h_approx_bound_10, approx_bound_result])
    (fun _ _ => le_rfl) (by linarith) height_nonneg_2 h_pos_product_7 h_pow_le_pow_30 (by positivity) kernel_nonzero_result def_x
  simp only [one_smul] at lt_max_right finite_prod_swap
  have height_product_bound_height_invariance_and_dependence : (span_of_finset_pairwise Finset.univ fun k : Fin 2 => ![x₁, x₂] k) = x₁ ⊞₂ x₂ := by
    rw [modular_pair_constructions.fin2_sum_eq_binary_op]; rfl
  rw [height_product_bound_height_invariance_and_dependence] at lt_max_right
  refine ⟨?_, main_construction_data_additive_combinatorics_sieve.approximation_sequence.mono w lt_max_right h_degree_bound_25 (by push_cast; rw [← h_log_value_2]; linarith) (by push_cast; linarith), ?_⟩
  · have h := w.sum_vanishes (Finset.univ : Finset (Fin 2)) ![x₁, x₂]
      (fun k _ => by fin_cases k; exacts [hm₁, hm₂])
    rwa [height_product_bound_height_invariance_and_dependence] at h
  have h_weight_sum_3 := prime_weight_structure.weight_condition_finset_sum (ω := sc.ω) s₁ (fun _ => ε₀)
    (fun i P => ∀ E : saturation_set → ZMod ((P : ℕ) ^ sc.n), w.good_reduction_condition_field_sieve_construction P sc.n sc.τ E (fun o => inv_apply_2 (w.ext_galois_basis (e₁ i).2) (Z₁ i o)) →
      dist (w.truncated_composition_in_kernel P ((J₁ i).Y (Z₁ i))) (w.omega_is_good.span_membership_set P sc.n (a (e₁ i)) E) ≤ e₀)
    fun i hi => (J₁ i).names (Z₁ i) (finite_reindex_prop i hi)
  have h_weight_sum_2 := prime_weight_structure.weight_condition_finset_sum (ω := sc.ω) s₂ (fun _ => ε₀)
    (fun j P => ∀ E : saturation_set → ZMod ((P : ℕ) ^ sc.n), w.good_reduction_condition_field_sieve_construction P sc.n sc.τ E (fun o => inv_apply_2 (w.ext_galois_basis (e₂ j).2) (Z₂ j o)) →
      dist (w.truncated_composition_in_kernel P ((J₂ j).Y (Z₂ j))) (w.omega_is_good.span_membership_set P sc.n (a (e₂ j)) E) ≤ e₀)
    fun j hj => (J₂ j).names (Z₂ j) (h_decay j hj)
  simp only [Finset.sum_const, nsmul_eq_mul] at h_weight_sum_3 h_weight_sum_2
  have hc₁ : (s₁.card : ℝ) * ε₀ + (s₂.card : ℝ) * ε₀ ≤ N * ε₀ := by
    rw [← add_mul]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) hε₀
  have h_log_cubed_eq_3 : ((s₁.card : ℝ) * ε₀ + s₂.card * ε₀) + ((sc.e / 6 + sc.e / 6) + sc.e / 6) ≤ 1 / 10 := by
    linarith only [hc₁, hε]
  refine prime_weight_structure.weight_exception_sum_bound.mono (ω := sc.ω) (prime_weight_structure.weight_exception_sum_bound.tower_le_prod (ω := sc.ω) (prime_weight_structure.weight_exception_sum_bound.tower_le_prod (ω := sc.ω) h_weight_sum_3 h_weight_sum_2)
    (prime_weight_structure.weight_exception_sum_bound.tower_le_prod (ω := sc.ω) (prime_weight_structure.weight_exception_sum_bound.tower_le_prod (ω := sc.ω) approx_comb_bound h_approx_bound_16) finite_prod_swap)) h_log_cubed_eq_3 ?_
  rintro P _ ⟨⟨hn₁, hn₂⟩, ⟨hp₁, hp₂⟩, hp⟩ E hE
  have fiberwise_indep : ∀ i, proper_analytic_action_data (E i) := fun i => additive_combinatorics_sieve.fiberwise_independent hE.1 i
  have prob_bound_reindex : ∀ i ∈ s₁, probability_x (fun o => E (e₁ i) o ≠ w.gamma_existence_2 P sc.n (inv_apply_2 (w.ext_galois_basis (e₁ i).2) (Z₁ i o))) ≤ sc.τ := by
    intro i hi
    have h1 := hE.2 (e₁ i).1 (e₁ i).2
    rw [hV₁ i hi] at h1
    convert h1 using 4 with o
    exact congrArg (w.gamma_existence_2 P sc.n) (w.galois_action_equivariance (e₁ i).2 (Z₁ i) o)
  have prob_bad_reindex : ∀ j ∈ s₂, probability_x (fun o => E (e₂ j) o ≠ w.gamma_existence_2 P sc.n (inv_apply_2 (w.ext_galois_basis (e₂ j).2) (Z₂ j o))) ≤ sc.τ := by
    intro j hj
    have h1 := hE.2 (e₂ j).1 (e₂ j).2
    rw [hV₂ j hj] at h1
    convert h1 using 4 with o
    exact congrArg (w.gamma_existence_2 P sc.n) (w.galois_action_equivariance (e₂ j).2 (Z₂ j) o)
  let a₁ : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0 := fun α => if ∃ i ∈ s₁, e₁ i = α then a α else 0
  let a₂ : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0 := fun α => if ∃ j ∈ s₂, e₂ j = α then a α else 0
  have ha₁ : ∀ α, decreasing_truncated_sequence_prop sc.n (a₁ α) := fun α => by
    by_cases h : ∃ i ∈ s₁, e₁ i = α
    · rw [show a₁ α = a α from if_pos h]; exact ha α
    · rw [show a₁ α = 0 from if_neg h]; exact additive_combinatorics_sieve.Cone.cone_shift_subtraction_properties.base_case_base_case_and_polynomial_bound sc.n
  have ha₂ : ∀ α, decreasing_truncated_sequence_prop sc.n (a₂ α) := fun α => by
    by_cases h : ∃ j ∈ s₂, e₂ j = α
    · rw [show a₂ α = a α from if_pos h]; exact ha α
    · rw [show a₂ α = 0 from if_neg h]; exact additive_combinatorics_sieve.Cone.cone_shift_subtraction_properties.base_case_base_case_and_polynomial_bound sc.n
  have hsplit : a = a₁ + a₂ := by
    funext α
    rw [Pi.add_apply]
    by_cases h1 : ∃ i ∈ s₁, e₁ i = α
    · have h2 : ¬ ∃ j ∈ s₂, e₂ j = α := by
        rintro ⟨j, hj, hj'⟩
        obtain ⟨i, hi, hi'⟩ := h1
        exact h_neq_embed i hi j hj (hi'.trans hj'.symm)
      rw [show a₁ α = a α from if_pos h1, show a₂ α = 0 from if_neg h2, add_zero]
    · rw [show a₁ α = 0 from if_neg h1, zero_add]
      by_cases h2 : ∃ j ∈ s₂, e₂ j = α
      · rw [show a₂ α = a α from if_pos h2]
      · rw [show a₂ α = 0 from if_neg h2]
        exact ha0 α (fun i hi h => h1 ⟨i, hi, h⟩) (fun j hj h => h2 ⟨j, hj, h⟩)
  have h_t_decompose : (span_of_finset_pairwise Finset.univ fun i => w.omega_is_good.span_membership_set P sc.n (a i) (E i)) =
      (span_of_finset_pairwise Finset.univ fun i => w.omega_is_good.span_membership_set P sc.n (a₁ i) (E i)) ⊞₂
        span_of_finset_pairwise Finset.univ fun i => w.omega_is_good.span_membership_set P sc.n (a₂ i) (E i) := by
    by_cases h7 : 7 ≤ (P : ℕ)
    · have h := additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.additive_homomorphism_cone_pairing_decomposition w.omega_is_good P h7 ha₁ ha₂ hE.1
      rw [hsplit]; exact h
    · have hz : ∀ b : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0,
          (span_of_finset_pairwise Finset.univ fun i => w.omega_is_good.span_membership_set P sc.n (b i) (E i)) = 0 := fun b =>
        modular_pair_constructions.finset_sum_zero fun i _ => by simp [additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.span_membership_set, h7]
      rw [hz, hz, hz, op_zero_right]
  have hT₁ : (span_of_finset_pairwise s₁ fun i => w.omega_is_good.span_membership_set P sc.n (a (e₁ i)) (E (e₁ i))) =
      span_of_finset_pairwise Finset.univ fun i => w.omega_is_good.span_membership_set P sc.n (a₁ i) (E i) :=
    (modular_pair_constructions.finite_sum_congruence_scaled_grid_lattice_3 fun i hi => by rw [show a₁ (e₁ i) = a (e₁ i) from if_pos ⟨i, hi, rfl⟩]).trans
      (w.sum_extension_by_zero_padding P sc.n a₁ ha₁ E hE.1 s₁ e₁ he₁ fun α hα =>
        if_neg (by rintro ⟨i, hi, h⟩; exact hα i hi h))
  have hT₂ : (span_of_finset_pairwise s₂ fun j => w.omega_is_good.span_membership_set P sc.n (a (e₂ j)) (E (e₂ j))) =
      span_of_finset_pairwise Finset.univ fun i => w.omega_is_good.span_membership_set P sc.n (a₂ i) (E i) :=
    (modular_pair_constructions.finite_sum_congruence_scaled_grid_lattice_3 fun j hj => by rw [show a₂ (e₂ j) = a (e₂ j) from if_pos ⟨j, hj, rfl⟩]).trans
      (w.sum_extension_by_zero_padding P sc.n a₂ ha₂ E hE.1 s₂ e₂ he₂ fun α hα =>
        if_neg (by rintro ⟨j, hj, h⟩; exact hα j hj h))
  set T₁ := span_of_finset_pairwise s₁ fun i => w.omega_is_good.span_membership_set P sc.n (a (e₁ i)) (E (e₁ i)) with h_t_def
  set T₂ := span_of_finset_pairwise s₂ fun j => w.omega_is_good.span_membership_set P sc.n (a (e₂ j)) (E (e₂ j)) with t2_eq_mapped
  have hfin : (span_of_finset_pairwise Finset.univ fun i => w.omega_is_good.span_membership_set P sc.n (a i) (E i)) = T₁ ⊞₂ T₂ := by
    rw [h_t_decompose, ← hT₁, ← hT₂]
  have hd₁ : dist (w.truncated_composition_in_kernel P x₁) T₁ ≤ 20 * N * e₀ + sc.e / 6 + s₁.card * e₀ := by
    calc dist (w.truncated_composition_in_kernel P x₁) T₁ ≤ dist (w.truncated_composition_in_kernel P x₁) (span_of_finset_pairwise s₁ fun i => w.truncated_composition_in_kernel P ((J₁ i).Y (Z₁ i))) +
          dist (span_of_finset_pairwise s₁ fun i => w.truncated_composition_in_kernel P ((J₁ i).Y (Z₁ i))) T₁ := dist_triangle _ _ _
      _ ≤ (20 * N * e₀ + sc.e / 6) +
          ∑ i ∈ s₁, dist (w.truncated_composition_in_kernel P ((J₁ i).Y (Z₁ i))) (w.omega_is_good.span_membership_set P sc.n (a (e₁ i)) (E (e₁ i))) :=
        add_le_add hp₁ (dist_weighted_avg_le_sum_dist _ _ _)
      _ ≤ (20 * N * e₀ + sc.e / 6) + ∑ i ∈ s₁, e₀ := by
        gcongr with i hi
        exact hn₁ i hi (E (e₁ i)) ⟨fiberwise_indep (e₁ i), prob_bound_reindex i hi⟩
      _ = 20 * N * e₀ + sc.e / 6 + s₁.card * e₀ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hd₂ : dist (w.truncated_composition_in_kernel P x₂) T₂ ≤ 20 * N * e₀ + sc.e / 6 + s₂.card * e₀ := by
    calc dist (w.truncated_composition_in_kernel P x₂) T₂ ≤ dist (w.truncated_composition_in_kernel P x₂) (span_of_finset_pairwise s₂ fun j => w.truncated_composition_in_kernel P ((J₂ j).Y (Z₂ j))) +
          dist (span_of_finset_pairwise s₂ fun j => w.truncated_composition_in_kernel P ((J₂ j).Y (Z₂ j))) T₂ := dist_triangle _ _ _
      _ ≤ (20 * N * e₀ + sc.e / 6) +
          ∑ j ∈ s₂, dist (w.truncated_composition_in_kernel P ((J₂ j).Y (Z₂ j))) (w.omega_is_good.span_membership_set P sc.n (a (e₂ j)) (E (e₂ j))) :=
        add_le_add hp₂ (dist_weighted_avg_le_sum_dist _ _ _)
      _ ≤ (20 * N * e₀ + sc.e / 6) + ∑ j ∈ s₂, e₀ := by
        gcongr with j hj
        exact hn₂ j hj (E (e₂ j)) ⟨fiberwise_indep (e₂ j), prob_bad_reindex j hj⟩
      _ = 20 * N * e₀ + sc.e / 6 + s₂.card * e₀ := by rw [Finset.sum_const, nsmul_eq_mul]
  have h_lift_preserves_pair : dist (w.truncated_composition_in_kernel P (x₁ ⊞₂ x₂)) (w.truncated_composition_in_kernel P x₁ ⊞₂ w.truncated_composition_in_kernel P x₂) ≤ 20 * 2 * (20 * N * e₀) + sc.e / 6 := by
    have h := hp
    rw [height_product_bound_height_invariance_and_dependence, modular_pair_constructions.fin2_sum_eq_binary_op] at h
    push_cast at h
    exact h
  have hcard : (s₁.card : ℝ) * e₀ + s₂.card * e₀ ≤ N * e₀ := by
    rw [← add_mul]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) he₀.le
  have h3 := shift_preserves_distance_orthogonal_shift_algebra (w.truncated_composition_in_kernel P x₁) (w.truncated_composition_in_kernel P x₂) T₁ T₂
  have h4 := dist_triangle (w.truncated_composition_in_kernel P (x₁ ⊞₂ x₂)) (w.truncated_composition_in_kernel P x₁ ⊞₂ w.truncated_composition_in_kernel P x₂) (T₁ ⊞₂ T₂)
  have h5 : dist (w.truncated_composition_in_kernel P (x₁ ⊞₂ x₂)) (T₁ ⊞₂ T₂) ≤ sc.e := by
    linarith only [h_lift_preserves_pair, hd₁, hd₂, h3, h4, hcard, coroot_commutes_with_other_e, hNe]
  calc _ = dist (w.truncated_composition_in_kernel P (x₁ ⊞₂ x₂)) (T₁ ⊞₂ T₂) := congrArg (dist (w.truncated_composition_in_kernel P (x₁ ⊞₂ x₂))) hfin
    _ ≤ sc.e := h5

end additive_combinatorics_sieve.Field.field_galois_approximation.discriminant_embedding_estimates
