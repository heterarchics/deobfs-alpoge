module
public import Proofs.step_count_height_bounds

@[expose] public section

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.pairwise_approximation

theorem bound_from_scaled_inequality {ρ W D E a b S : ℝ} (hρ : 1 ≤ ρ) (hW : 0 ≤ W) (hDE : D ≤ E) (hE : 0 ≤ E) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hS : 0 ≤ S)
    (h : (ρ + 1) * (W + 1 + 1) * (W + 4) * E + (ρ + 1) * (W + 1 + 1) * (W + 4) * (a * b) ≤ S / 10 ^ 9) :
    (W + 1) * D + (W + 1) * a * b ≤ S ∧ (W + 1) * E + (W + 1) * a * b ≤ S / 10 ^ 9 ∧
      ρ * ((W + 1) * E + (W + 1) * a * b) + a * b + (W + 2) * a * b ≤ S / 10 ^ 9 := by
  have hab : 0 ≤ a * b := mul_nonneg ha hb
  have t1 : W + 1 + 1 ≤ (ρ + 1) * (W + 1 + 1) := le_mul_of_one_le_left (by linarith) (by linarith)
  have t2 : (ρ + 1) * (W + 1 + 1) ≤ (ρ + 1) * (W + 1 + 1) * (W + 4) :=
    le_mul_of_one_le_right (by positivity) (by linarith)
  have bound_on_bind_one_pow_lie_lattice_entry_bounds : (ρ + 1) * (W + 1 + 1) = ρ * (W + 1) + ρ + W + 2 := by ring
  have hP1 : W + 1 ≤ (ρ + 1) * (W + 1 + 1) * (W + 4) := by linarith
  have hP2 : ρ * (W + 1) + W + 3 ≤ (ρ + 1) * (W + 1 + 1) * (W + 4) := by linarith
  have e1 : (W + 1) * E ≤ (ρ + 1) * (W + 1 + 1) * (W + 4) * E := mul_le_mul_of_nonneg_right hP1 hE
  have e2 : (W + 1) * (a * b) ≤ (ρ + 1) * (W + 1 + 1) * (W + 4) * (a * b) := mul_le_mul_of_nonneg_right hP1 hab
  have eval_rename_sum_inr_eq_aeval_map : ρ * (W + 1) * E ≤ (ρ + 1) * (W + 1 + 1) * (W + 4) * E :=
    mul_le_mul_of_nonneg_right (by linarith) hE
  have bounded_rational_projection_from_linear_map : (ρ * (W + 1) + W + 3) * (a * b) ≤ (ρ + 1) * (W + 1 + 1) * (W + 4) * (a * b) :=
    mul_le_mul_of_nonneg_right hP2 hab
  have bounded_height_and_index_main_implication : (W + 1) * D ≤ (W + 1) * E := mul_le_mul_of_nonneg_left hDE (by linarith)
  have h_inv_bound : S / 10 ^ 9 ≤ S := div_le_self hS (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · have : (W + 1) * a * b = (W + 1) * (a * b) := by ring
    rw [this]; linarith
  · have : (W + 1) * a * b = (W + 1) * (a * b) := by ring
    rw [this]; linarith
  · have : ρ * ((W + 1) * E + (W + 1) * a * b) + a * b + (W + 2) * a * b =
        ρ * (W + 1) * E + (ρ * (W + 1) + W + 3) * (a * b) := by ring
    rw [this]; linarith

theorem component_bounds_from_combined {ρ W rr R δ σ ℓ S₂ : ℝ} (hρ : ρ = W + 2 * rr) (hr : 1 ≤ rr) (hW : 0 ≤ W) (hR : 0 ≤ R)
    (hδ1 : δ ≤ 1) (hσ : 1 ≤ σ) (hℓ : 0 ≤ ℓ)
    (hA : ρ * ((W + 1) * (R + 1)) + 1 + 20 * (ρ + 1) * σ * (1 + ℓ) + W + 2 + ρ + σ ≤ S₂) :
    (W + 1) * (R + 1) ≤ S₂ ∧ (W + 1) * (R + δ) ≤ S₂ ∧ ρ ≤ S₂ ∧ W + 2 * rr ≤ S₂ ∧ σ ≤ S₂ ∧
      ρ * ((W + 1) * (R + δ)) + δ + 20 * (W + 2 * rr + 1) * σ * (1 + ℓ) + W + 2 ≤ S₂ ∧ ρ⁻¹ ≤ S₂ := by
  have rho_cont_diff : 1 ≤ ρ := by rw [hρ]; linarith
  have h0 : 0 ≤ 20 * (ρ + 1) * σ * (1 + ℓ) := by positivity
  have hN : 0 ≤ (W + 1) * (R + 1) := by positivity
  have h1 : (W + 1) * (R + 1) ≤ ρ * ((W + 1) * (R + 1)) := le_mul_of_one_le_left hN rho_cont_diff
  have h2 : (W + 1) * (R + δ) ≤ (W + 1) * (R + 1) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h3 : ρ * ((W + 1) * (R + δ)) ≤ ρ * ((W + 1) * (R + 1)) := mul_le_mul_of_nonneg_left h2 (by linarith)
  have h4 : ρ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ rho_cont_diff
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, ?_, by linarith⟩
  rw [← hρ]; linarith

theorem inverse_rho_bound {W rr R δ σ ℓ s L C_valuation_submodule_constructions_2 : ℝ} (hW : 0 ≤ W) (hr : 1 ≤ rr) (hR : 0 ≤ R)
    (hδ1 : δ ≤ 1) (hσ1 : 1 ≤ σ) (hσ : σ ≤ s * (W + 1)) (nonneg_l : 0 ≤ ℓ) (hℓ : ℓ ≤ 2 * L) (hL : 1 ≤ L)
    (hs : 0 ≤ s) (h_size_bound_5 : 200 * (R + 1 + s * L) * (W + 1) ≤ C_valuation_submodule_constructions_2) :
    (W + 2 * rr)⁻¹ * ((W + 2 * rr) * ((W + 1) * (R + δ)) + δ + 20 * (W + 2 * rr + 1) * σ * (1 + ℓ) + W + 2)
      + δ ≤ C_valuation_submodule_constructions_2 := by
  have hρ : 0 < W + 2 * rr := by linarith
  have rho_cont_diff : 1 ≤ W + 2 * rr := by linarith
  have key : (W + 2 * rr) * ((W + 1) * (R + δ)) + δ + 20 * (W + 2 * rr + 1) * σ * (1 + ℓ) + W + 2 ≤
      (W + 2 * rr) * (C_valuation_submodule_constructions_2 - δ) := by
    have a1 : (W + 1) * (R + δ) ≤ (W + 1) * (R + 1) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have a2 : σ * (1 + ℓ) ≤ (s * (W + 1)) * (3 * L) :=
      mul_le_mul hσ (by linarith) (by linarith) (by positivity)
    have a3 : 20 * (W + 2 * rr + 1) * σ * (1 + ℓ) ≤ 40 * (W + 2 * rr) * ((s * (W + 1)) * (3 * L)) := by
      have : 20 * (W + 2 * rr + 1) * σ * (1 + ℓ) = 20 * (W + 2 * rr + 1) * (σ * (1 + ℓ)) := by ring
      rw [this]
      have hpos : 0 ≤ σ * (1 + ℓ) := by positivity
      calc 20 * (W + 2 * rr + 1) * (σ * (1 + ℓ)) ≤ 40 * (W + 2 * rr) * (σ * (1 + ℓ)) :=
            mul_le_mul_of_nonneg_right (by linarith) hpos
        _ ≤ 40 * (W + 2 * rr) * ((s * (W + 1)) * (3 * L)) :=
            mul_le_mul_of_nonneg_left a2 (by linarith)
    have a_le_t_minus_invR_times_J_with_Q : (W + 2 * rr) * ((W + 1) * (R + δ)) ≤ (W + 2 * rr) * ((W + 1) * (R + 1)) :=
      mul_le_mul_of_nonneg_left a1 hρ.le
    have ackermann_bound_by_A : (W + 2 * rr) * (200 * (R + 1 + s * L) * (W + 1) - δ) ≤ (W + 2 * rr) * (C_valuation_submodule_constructions_2 - δ) :=
      mul_le_mul_of_nonneg_left (by linarith) hρ.le
    have iterate_ack_four_le_ack_six : 1 ≤ (W + 1) * (R + 1) := by nlinarith
    have a7 : (W + 2 * rr) * 1 ≤ (W + 2 * rr) * ((W + 1) * (R + 1)) := mul_le_mul_of_nonneg_left iterate_ack_four_le_ack_six hρ.le
    have iterated_ackermann_bound_galois_descent_iterated_bounds : (W + 2 * rr) * δ ≤ (W + 2 * rr) * 1 := mul_le_mul_of_nonneg_left hδ1 hρ.le
    have a_9_le_g_r : 0 ≤ (W + 2 * rr) * (s * (W + 1) * L) := by positivity
    linarith
  have : (W + 2 * rr)⁻¹ * ((W + 2 * rr) * ((W + 1) * (R + δ)) + δ + 20 * (W + 2 * rr + 1) * σ * (1 + ℓ) + W + 2)
      ≤ C_valuation_submodule_constructions_2 - δ := by rw [inv_mul_le_iff₀ hρ]; exact key
  linarith

theorem sqrt_bound_inequality_scaled_inequality_component_bounds {W rr o δ : ℝ} (hW : 0 ≤ W) (hr : 1 ≤ rr) (ho : 0 ≤ o) (hδ : 0 ≤ δ) :
    (W + 2 * rr)⁻¹ * ((W + 2 * rr) * (Real.sqrt (W + 1) * o + δ) + δ + (2 * (W + 2 * rr) + W + 3) * δ) + δ ≤
      200 * (Real.sqrt (W + 1) * (o + δ)) := by
  have hρ : 0 < W + 2 * rr := by linarith
  have hn : 1 ≤ Real.sqrt (W + 1) := by rw [Real.one_le_sqrt]; linarith
  have key : (W + 2 * rr) * (Real.sqrt (W + 1) * o + δ) + δ + (2 * (W + 2 * rr) + W + 3) * δ ≤
      (W + 2 * rr) * (200 * (Real.sqrt (W + 1) * (o + δ)) - δ) := by
    have choice_2_aI1_n1_le_k0_2T : (W + 2 * rr) * δ ≤ (W + 2 * rr) * (Real.sqrt (W + 1) * δ) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hδ hn) hρ.le
    have choice_a_n1_bound : δ ≤ (W + 2 * rr) * δ := le_mul_of_one_le_left hδ (by linarith)
    have card_le_two_pow_T : (2 * (W + 2 * rr) + W + 3) * δ ≤ 6 * ((W + 2 * rr) * δ) := by nlinarith
    have choice_complex_product_le : 0 ≤ (W + 2 * rr) * (Real.sqrt (W + 1) * o) := by positivity
    nlinarith
  have : (W + 2 * rr)⁻¹ * ((W + 2 * rr) * (Real.sqrt (W + 1) * o + δ) + δ + (2 * (W + 2 * rr) + W + 3) * δ)
      ≤ 200 * (Real.sqrt (W + 1) * (o + δ)) - δ := by rw [inv_mul_le_iff₀ hρ]; exact key
  linarith

theorem monotone_bound_substitution_scaled_inequality_component_bounds {ρ a b W L R T : ℝ} (hρ : 1 ≤ ρ) (hab : a ≤ b) (ha : 0 ≤ a) (hL : 0 ≤ L)
    (hR : 0 ≤ R) (hW : 0 ≤ W) (h : 200 * ρ * (R + 1 + b * L) * (W + 1) ≤ T) :
    200 * (R + 1 + a * L) * (W + 1) ≤ T := by
  have e1 : a * L ≤ b * L := mul_le_mul_of_nonneg_right hab hL
  have e2 : 0 ≤ a * L := mul_nonneg ha hL
  have eval_rename_sum_inr_eq_aeval_map : (R + 1 + a * L) * (W + 1) ≤ (R + 1 + b * L) * (W + 1) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have bounded_rational_projection_from_linear_map : 0 ≤ (R + 1 + b * L) * (W + 1) := mul_nonneg (by linarith) (by linarith)
  have bounded_height_and_index_main_implication : (R + 1 + b * L) * (W + 1) ≤ ρ * ((R + 1 + b * L) * (W + 1)) := le_mul_of_one_le_left bounded_rational_projection_from_linear_map hρ
  linarith

end spectral_character_approximation.main_sieve_estimate.pairwise_approximation
