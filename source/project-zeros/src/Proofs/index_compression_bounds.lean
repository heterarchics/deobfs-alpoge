module
public import Proofs.exponential_scale_bounds
public import Proofs.scaled_threshold_indicator_defs

@[expose] public section

open scoped NNReal

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.bounded_index_compression

open additive_combinatorics_sieve spectral_character_approximation.subexponential_matrix spectral_character_approximation.main_sieve_estimate spectral_character_approximation.main_sieve_estimate.sieve_parity_and_spectral_tools

theorem counting_downward_closed_set {C : ℕ → Prop} [DecidablePred C] (hC : ∀ {m n : ℕ}, m ≤ n → C n → C m) {r : ℕ}
    (hr : ∀ n, C n → n < r) (ν : ℕ) : C ν ↔ ν < ((Finset.range r).filter C).card := by
  constructor
  · intro hν
    have hs : Finset.range (ν + 1) ⊆ (Finset.range r).filter C := by
      intro m hm
      simp only [Finset.mem_range] at hm
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨lt_of_le_of_lt (by omega) (hr ν hν), hC (by omega) hν⟩
    have := Finset.card_le_card hs
    simp only [Finset.card_range] at this
    omega
  · intro hlt
    by_contra hν
    have hs : (Finset.range r).filter C ⊆ Finset.range ν := by
      intro m hm
      simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢
      by_contra h_card_bound_16
      exact hν (hC (by omega) hm.2)
    have := Finset.card_le_card hs
    simp only [Finset.card_range] at this
    omega

theorem nnreal_le_pow_iff_lt_index {η β : ℝ} (hβ : β ≤ 4) {r h₀ : ℕ} (x : Fin (ceiling_step_count β r + 1) × Fin (2 ^ h₀))
    (k : ℤ) (ν : ℕ) :
    (((x.2 : ℕ) : ℝ≥0) + 1 ≤ (2 : ℝ≥0) ^ h₀ * exponential_nilpotent 1 η β r (x.1 : ℕ) ν k) ↔ ν < count_valid_indices η β r h₀ x k := by
  unfold count_valid_indices
  classical
  convert counting_downward_closed_set (C := fun ν => ((x.2 : ℕ) : ℝ≥0) + 1 ≤ (2 : ℝ≥0) ^ h₀ * exponential_nilpotent 1 η β r (x.1 : ℕ) ν k)
    ?_ ?_ ν
  · intro m n hmn hn
    exact hn.trans (mul_le_mul_of_nonneg_left (antitone_in_nu_bounded_index_compression one_pos η β r (Nat.lt_succ_iff.mp x.1.isLt) k hmn) (by positivity))
  · intro n hn
    by_contra hnr
    rw [vanishes_large_nu one_pos η hβ r _ (not_lt.mp hnr), mul_zero] at hn
    exact absurd hn (not_le.mpr (by positivity))

theorem equals_bounded_index_compression {h η β : ℝ} {r h₀ : ℕ} {Φ : Type} (hh : 0 < h) (hβ : β ≤ 4) (φ : Φ)
    (i : Fin (r + 1)) (x : bounded_index_subtype β r h₀) :
    binary_threshold_indicator h₀ (compute_shifted_sequence (Φ := Φ) (β := β) (r := r) h η) (((φ, i), x.1.1), x.1.2) =
      wrapped_shifted_frequency_grid r (count_from_product_element η β r h₀) (reverse_index_pairing φ i x) := by
  funext j k
  simp only [binary_threshold_indicator, compute_shifted_sequence, wrapped_shifted_frequency_grid, grid_function_type.exists_J_prime_halved, shifted_frequency_function, count_from_product_element, reverse_index_pairing, scale_h_bounded_index_compression_3 hh]
  have hi := i.isLt
  have key := nnreal_le_pow_iff_lt_index (η := η) hβ x.1 k ((i : ℕ) + j)
  by_cases hc : ((x.1.2 : ℕ) : ℝ≥0) + 1 ≤ (2 : ℝ≥0) ^ h₀ * exponential_nilpotent 1 η β r (x.1.1 : ℕ) ((i : ℕ) + j) k
  · have hj : j < count_valid_indices η β r h₀ x.1 k + (r - i) - r := by have := key.1 hc; omega
    simp only [hc, hj, ↓reduceIte]
  · have hj : ¬j < count_valid_indices η β r h₀ x.1 k + (r - i) - r := by intro hj; exact hc (key.2 (by omega))
    simp only [hc, hj, ↓reduceIte]

theorem nonzero_index_implies {η β : ℝ} {r h₀ : ℕ} {x : Fin (ceiling_step_count β r + 1) × Fin (2 ^ h₀)} {k : ℤ}
    (kernel_nonzero_2 : count_valid_indices η β r h₀ x k ≠ 0) : exponential_in_beta_band 1 η β k := by
  unfold count_valid_indices at kernel_nonzero_2
  obtain ⟨ν, hν⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero kernel_nonzero_2)
  rw [Finset.mem_filter] at hν
  refine nonzero_implies_bounded_index_compression (r := r) (l := (x.1 : ℕ)) (ν := ν) fun h0 => ?_
  rw [h0, mul_zero] at hν
  exact absurd hν.2 (not_le.mpr (by positivity))

theorem at_one_twentieth (r : ℕ) : ceiling_step_count (1 / 20) r = 1200 * r := by
  unfold ceiling_step_count
  rw [show 60 * (r : ℝ) / (1 / 20) = ((1200 * r : ℕ) : ℝ) by push_cast; ring]
  exact Nat.ceil_natCast _

theorem lower_bound_on_normalized_expression {η : ℝ} (hη : 0 < η) {r l : ℕ} (hr : 1 ≤ r) (hl : (l : ℝ) ≤ 3 * r) {ν : ℕ}
    (hν : (ν : ℝ) < r / 500) {k : ℤ} (from_membership : 1.4 * (1 - 1 / 400) ≤ Real.exp (k * η))
    (transfer_prop_a : Real.exp ((k + 1) * η) ≤ 1.4 * (1 + 1 / 400)) :
    (1 : ℝ) / 1400 ≤ (exponential_nilpotent 1 η (1 / 20) r l ν k : ℝ) := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have degree_le_x : Real.exp (k * η) ≤ Real.exp ((k + 1) * η) := Real.exp_le_exp.mpr (by nlinarith)
  have h_deriv_intbl : exponential_in_beta_band 1 η (1 / 20) k := by
    unfold exponential_in_beta_band scaled_height exponential_scale
    constructor <;> norm_num at from_membership transfer_prop_a ⊢ <;> linarith
  have h_nu_prop : (ν : ℝ) / r < 1 / 500 := by
    rw [div_lt_iff₀ (by linarith)]; linarith
  have h_nonneg_12 : (0 : ℝ) ≤ (ν : ℝ) / r := div_nonneg (Nat.cast_nonneg _) (by linarith)
  have hb : max 0 (1 - (ν : ℝ) / r) = 1 - (ν : ℝ) / r := max_eq_right (by linarith)
  set b := 1 - (ν : ℝ) / r with b_def_2
  have hb1 : 998 / 1000 ≤ b := by linarith
  have hb2 : b ≤ 1 := by linarith
  have hR : ((ceiling_step_count (1 / 20) r : ℕ) : ℝ) = 1200 * r := by rw [at_one_twentieth]; push_cast; ring
  have hρ : ((total_step_count (1 / 20) r : ℕ) : ℝ) = 1202 * r := by
    simp only [total_step_count, at_one_twentieth]; push_cast; ring
  have hθ : fractional_weight (1 / 20) r = (2 - 1 / 20 / 2) * (1200 * r) / (3 * (1202 * r)) := by
    unfold fractional_weight; rw [hR, hρ]
  set μ := exponential_scale 1 η k with mu_def
  have hμ1 : 13965 / 10000 ≤ μ := by simp only [mu_def, exponential_scale]; norm_num at from_membership ⊢; linarith
  have d_pow_ineq : μ ≤ 14035 / 10000 := by simp only [mu_def, exponential_scale]; norm_num at transfer_prop_a ⊢; linarith
  have hG : 138 / 100 ≤ 6 * min (7 / 5 * 1 * b) μ - 3 * (7 / 5 * 1) * b - 2 * μ := by
    rcases min_cases (7 / 5 * 1 * b) μ with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> linarith
  have hG' : 138 / 100 ≤ max 0 (6 * min (7 / 5 * 1 * b) μ - 3 * (7 / 5 * 1) * b - 2 * μ) :=
    hG.trans (le_max_right _ _)
  have finrank_pos_4 : (0 : ℝ) < r := by linarith
  have complex_sign_to_zmod2 : (1 : ℝ) / 1400 ≤ calculate_ratio_term 1 (1 / 20) r b (r * b) l μ - fractional_weight (1 / 20) r := by
    rw [hθ]
    unfold calculate_ratio_term scaled_height
    rw [hR, hρ]
    have h_log_height_bound_8 := mul_le_mul_of_nonneg_right hG' (by linarith : (0 : ℝ) ≤ 1200 * r / 2 - l)
    have computable_bound_existence_established : 998 / 1000 * (r : ℝ) ≤ r * b := by nlinarith
    rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]
    have e1 : (2 - 1 / 20 / 2) * (1200 * (r : ℝ)) / (3 * (1202 * r)) = 79 * 400 / (40 * 1202) := by
      field_simp; ring
    rw [e1]
    nlinarith
  unfold exponential_nilpotent
  simp only [h_deriv_intbl, ↓reduceIte]
  rw [hb, Real.coe_toNNReal _ (by linarith)]
  exact complex_sign_to_zmod2

end spectral_character_approximation.main_sieve_estimate.bounded_index_compression
