module
public import Proofs.height_increment_crt
import Proofs.rational_approximation_bounds_5
import Proofs.rational_approx_sum
import Proofs.rational_approximation_bounds_3
import Proofs.rational_approximation_projection
import Proofs.projection_norm_lipschitz
import Proofs.convolution_measurable_entropy
import Proofs.kernel_equivariance_local
import Proofs.independent_rename_partition
import Proofs.coordinate_dependence_reindex

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.matrix_word_data.height_increment_crt

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

theorem add_smul_bound {S S₁ δ : ℝ} (hr : main_hypothesis_bundle_main_sieve_estimate S S₁ δ) {x : w.A.M.F} {R D o : ℝ} (h : w.approximation_sequence x R D o)
    (hR : R ≤ S₁) (hD : D ≤ S / 4) (ρ : ℝ≥0) (hρ : (ρ : ℝ) ≤ S₁) {v s : w.A.M.F} {σ : ℝ}
    (hσ : 1 ≤ σ) (h_growth_2 : σ ≤ S₁) (hs : IsRat w.d s (20 * σ * (1 + Real.log (σ / δ))) (2000 * (σ + 1)))
    (theorem_aux : dist s v ≤ δ) {η : ℝ} (hη : 1 / S ≤ η) (eta_le_one : η ≤ 1) :
    w.approximation_sequence (x ⊞₂ ρ • v) (R + 20 * ρ * σ * (1 + Real.log (σ / δ)) + η)
      (D + 2 * 10 ^ 6 * S₁ ^ 4 * Real.log S) (o + ρ * δ + η) := by
  obtain ⟨r, hr', hd⟩ := h
  obtain ⟨ω, hΛ⟩ := hr.leaf_x
  obtain ⟨h1, h_scaled_bound_7, hS, h_delta_nonneg_3, hinv, l_ne_one, h_basic_open⟩ := hr.basic_open_set
  have hS₁ := hr.h_height_lower_bound_2
  have h5 := hr.S1_pow_five_le_S
  have hδ1 := hr.delta_le_one_3
  have h_delta_bound_3 : (0 : ℝ) ≤ ρ := NNReal.coe_nonneg ρ
  have h_sigma_decomposition : σ / δ ≤ 4 * S₁ ^ 2 := by
    rw [div_le_iff₀ h_delta_nonneg_3]
    nlinarith
  have hln : Real.log (σ / δ) ≤ 4 * S₁ ^ 2 :=
    (Real.log_le_sub_one_of_pos (div_pos (by linarith) h_delta_nonneg_3)).trans (by linarith)
  have log_nonneg_6 : 0 ≤ Real.log (σ / δ) := Real.log_nonneg (by rw [le_div_iff₀ h_delta_nonneg_3]; linarith)
  set upper_bound_nnreal := 20 * σ * (1 + Real.log (σ / δ)) with hRs
  have h_pos_product_3 : 0 ≤ upper_bound_nnreal := by positivity
  have lattice_bound : upper_bound_nnreal ≤ 100 * S₁ ^ 3 := by
    have : upper_bound_nnreal ≤ 20 * S₁ * (1 + 4 * S₁ ^ 2) := by
      rw [hRs]
      exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    nlinarith
  have h_rho_lattice_bound : ρ * upper_bound_nnreal ≤ 100 * S₁ ^ 4 := by
    calc ρ * upper_bound_nnreal ≤ S₁ * (100 * S₁ ^ 3) := mul_le_mul hρ lattice_bound h_pos_product_3 (by linarith)
      _ = 100 * S₁ ^ 4 := by ring
  have rho_le_iterate : ρ * (2000 * (σ + 1)) ≤ 4000 * S₁ ^ 2 := by
    calc ρ * (2000 * (σ + 1)) ≤ S₁ * (2000 * (S₁ + 1)) :=
          mul_le_mul hρ (by linarith) (by positivity) (by linarith)
      _ ≤ 4000 * S₁ ^ 2 := by nlinarith
  have alg_dep_matroid_closure : 100 * S₁ ^ 4 ≤ S := by
    have : 100 * S₁ ^ 4 ≤ S₁ ^ 5 := by
      have := mul_le_mul_of_nonneg_right (show (100 : ℝ) ≤ S₁ by linarith) (pow_nonneg (show (0 : ℝ) ≤ S₁ by linarith) 4)
      calc 100 * S₁ ^ 4 ≤ S₁ * S₁ ^ 4 := this
        _ = S₁ ^ 5 := by ring
    linarith
  have hS2 : 4000 * S₁ ^ 2 ≤ S := by
    have : S₁ ^ 2 ≤ S₁ ^ 4 := pow_le_pow_right₀ h1 (by norm_num)
    nlinarith
  have h_lambda_nonneg_2 : S ^ 10 ≤ ω.Λ := le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) hΛ
  obtain ⟨u, hu, hud, -⟩ := rational_approximation_sum_existence w.f_prime_additive ω hS hη eta_le_one (by linarith) (by linarith) (by linarith)
    (by linarith) h_lambda_nonneg_2 hr' (IsRat.smul w.f_prime_additive hs ρ)
  refine ⟨u, hu.mono ?_ ?_, ?_⟩
  · have : (ρ : ℝ) * upper_bound_nnreal = 20 * ρ * σ * (1 + Real.log (σ / δ)) := by rw [hRs]; ring
    linarith
  · have l_pos : 0 ≤ Real.log S := by linarith
    have one_minus_s_sq : 1 ≤ S₁ ^ 4 := one_le_pow₀ h1
    have h_sq_le_pow4 : S₁ ^ 2 ≤ S₁ ^ 4 := pow_le_pow_right₀ h1 (by norm_num)
    have hR1 : R + ρ * upper_bound_nnreal + 1 ≤ 102 * S₁ ^ 4 := by
      have : S₁ ≤ S₁ ^ 4 := by
        calc S₁ = S₁ ^ 1 := (pow_one     S₁).symm
          _ ≤ S₁ ^ 4 := pow_le_pow_right₀ h1 (by norm_num)
      linarith
    have hA : ρ * (2000 * (σ + 1)) ≤     4000 * S₁ ^ 4 * Real.log S := by
      have : 4000 * S₁ ^ 2 ≤ 4000 * S₁   ^ 4 * Real.log S := by
        have := mul_le_mul h_sq_le_pow4 l_ne_one (by norm_num) (by positivity)
        nlinarith
      linarith
    have hB : 10 ^ 4 * (R + ρ * upper_bound_nnreal + 1) * Real.log S ≤ 10 ^ 4 * (102 * S₁ ^ 4) * Real.log S :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR1 (by norm_num)) l_pos
    nlinarith
  · show dist u (x ⊞₂ ρ • v) ≤ o + ρ * δ + η
    have e1 := normed_smul_metric_space.op_lipschitz r (ρ • s) x (ρ • v)
    rw [normed_smul_metric_space.dist_smul_nnreal] at e1
    have e2 := mul_le_mul_of_nonneg_left theorem_aux h_delta_bound_3
    have eval_rename_sum_inr_eq_aeval_map := dist_triangle u (r ⊞₂ ρ • s) (x ⊞₂ ρ • v)
    nlinarith


theorem tow_bound {S S₁ δ : ℝ} (hr : main_hypothesis_bundle_main_sieve_estimate S S₁ δ) {η : ℝ} (hη : 1 / (8 * S₁) ≤ η) (eta_le_one : η ≤ 1)
    {Γ : Type} [Fintype Γ] {X : product_finite_type → Γ} (hX : uniform_random_variable X) {x : w.A.M.F} (hx : stabilizer_of_coloring X x) (θ : ℝ≥0)
    (hθ : (θ : ℝ) ≤ S₁) {σ : ℝ} (hσ : 1 ≤ σ) (h_growth_2 : σ ≤ S₁) (hH : Real.log (Fintype.card Γ) ≤ σ ^ 2)
    {R D o : ℝ} (h : w.approximation_sequence x R D o) (hR' : R + 20 * θ * σ * (1 + Real.log (σ / δ)) + 2 * η ≤ S₁)
    (hD : D ≤ S / 4) :
    w.approximation_sequence (step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant θ x) (R + 20 * θ * σ * (1 + Real.log (σ / δ)) + 2 * η)
      (D + S₁ ^ 6 * Real.log S) (o + θ * δ + 3 * η) := by
  obtain ⟨h1, h_scaled_bound_7, hS, h_delta_nonneg_3, hinv, l_ne_one, h_basic_open⟩ := hr.basic_open_set
  have hS₁ := hr.h_height_lower_bound_2
  have h5 := hr.S1_pow_five_le_S
  have hδ1 := hr.delta_le_one_3
  have h_log_le_7 := hr.log_le_sqrt_bound
  have hind : probabilistic_independence_bounds.Indep X (fun _ : product_finite_type => ()) := by
    refine ⟨hX.1, ⟨∅, fun _ _ _ => rfl⟩, fun c z => ?_⟩
    rw [independent_family_measure.probability_of_true_event (A := fun ω => (fun _ : product_finite_type => ()) ω = z) (fun _ => Subsingleton.elim _ _), mul_one]
    exact independent_family_measure.probability_congr (fun ω => ⟨fun h => h.1, fun h => ⟨h, Subsingleton.elim _ _⟩⟩)
  obtain ⟨B, hB, -⟩ := uniform_random_variable.indep_implies_exists_basis hX hind
  have h_k_g_snd : step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant θ x = preserves_truncation X (x ⊞₂ θ • B.tag_negate w.A.toadmissible_structure_entropy_decomposition_determinant) := eq_G_minus hB hx θ
  have log_lead_exists : norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X) ≤ σ := by
    have h2 : norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X) ^ 2 ≤ σ ^ 2 := by rw [norm_sq_W_eq_H hX.1, uniform_random_variable.H hX]; exact hH
    nlinarith [norm_nonneg_normed_cone_structure_3 (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X)]
  have hnN : norm_from_origin (B.tag_negate w.A.toadmissible_structure_entropy_decomposition_determinant) = norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X) := by
    have ho : B.top w.A.toadmissible_structure_entropy_decomposition_determinant ⊞₂ B.tag_negate w.A.toadmissible_structure_entropy_decomposition_determinant = 0 := partition_block.top_relation (W := w.A.toadmissible_structure_entropy_decomposition_determinant) B
    have e := dist_op_right (B.top w.A.toadmissible_structure_entropy_decomposition_determinant) (B.tag_negate w.A.toadmissible_structure_entropy_decomposition_determinant)
    rw [ho] at e
    have e2 := dist_op_right (0 : w.A.M.F) (B.top w.A.toadmissible_structure_entropy_decomposition_determinant)
    rw [midpoint_zero_left] at e2
    rw [← e, dist_comm, e2, partition_block.Is.top hB]
  have det_function_exists : ((path_x.transcendence_degree ⊤ B.I).move B.g.1).is_admissible_path_admissible_path_inner_product := (top_level_finset_satisfies_property B.I).move B.g.2
  have hneg : B.tag_negate w.A.toadmissible_structure_entropy_decomposition_determinant = w.A.toadmissible_structure_entropy_decomposition_determinant.F ((path_x.transcendence_degree ⊤ B.I).move B.g.1) := by
    rw [partition_block.tag_negate, indexed_module_construction]
    exact smul_F_eq_F_move B.g (top_level_finset_satisfies_property B.I)
  obtain ⟨s, hs, theorem_aux, -⟩ := rational_approximation_of_point w.f_prime_additive det_function_exists hσ h_delta_nonneg_3 hδ1 (by
    show norm_from_origin (w.A.toadmissible_structure_entropy_decomposition_determinant.F _) ≤ σ
    rw [← hneg, hnN]; exact log_lead_exists)
  rw [← hneg] at theorem_aux
  have h_cc_nonzero : 0 < η := lt_of_lt_of_le (by positivity) hη
  have h_eta_in_set : 1 / S ≤ η := le_trans (one_div_le_one_div_of_le (by positivity) h_scaled_bound_7) hη
  have log_nonneg_6 : 0 ≤ Real.log (σ / δ) := Real.log_nonneg (by rw [le_div_iff₀ h_delta_nonneg_3]; linarith)
  have h_pos_product_3 : 0 ≤ 20 * (θ : ℝ) * σ * (1 + Real.log (σ / δ)) := by positivity
  have hA1 := add_smul_bound hr h (by linarith) hD θ hθ hσ h_growth_2 hs theorem_aux h_eta_in_set eta_le_one
  have l_pos : 0 ≤ Real.log S := by linarith
  have sixteen_le_s : 2 * 10 ^ 6 * S₁ ^ 4 * Real.log S ≤ S₁ ^ 6 * Real.log S := by
    have : 2 * 10 ^ 6 * S₁ ^ 4 ≤ S₁ ^ 6 := by
      have hsq : (2 * 10 ^ 6 : ℝ) ≤ S₁ ^ 2 := by nlinarith
      have h_bound_86 : 0 ≤ S₁ ^ 4 := by positivity
      calc 2 * 10 ^ 6 * S₁ ^ 4 ≤ S₁ ^ 2 * S₁ ^ 4 := mul_le_mul_of_nonneg_right hsq h_bound_86
        _ = S₁ ^ 6 := by ring
    exact mul_le_mul_of_nonneg_right this l_pos
  have hA2 := height_increment_variant hr hA1 (by linarith) (by nlinarith) hX.1 hη eta_le_one
  rw [h_k_g_snd]
  obtain ⟨u, hu, hud⟩ := hA2
  refine ⟨u, hu.mono ?_ ?_, ?_⟩
  · linarith
  · have : 2 * 10 ^ 6 * S₁ ^ 4 + 2 * 10 ^ 8 * S₁ ^ 5 ≤ S₁ ^ 6 := by
      have h_rank_bound : 2 * 10 ^ 8 * S₁ ^ 5 + 2 * 10 ^ 6 * S₁ ^ 4 ≤ S₁ * S₁ ^ 5 := by
        have h_iterate_product_bound : S₁ ^ 4 ≤ S₁ ^ 5 := pow_le_pow_right₀ h1 (by norm_num)
        have scaled_lambda_le : 0 ≤ S₁ ^ 5 := by positivity
        nlinarith
      calc _ ≤ S₁ * S₁ ^ 5 := by linarith
        _ = S₁ ^ 6 := by ring
    nlinarith
  · linarith

end spectral_character_approximation.matrix_word_data.height_increment_crt
