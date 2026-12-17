module

public import Proofs.le_act_box_mod_quotient

@[expose] public section

open scoped NNReal

noncomputable section

namespace spectral_character_approximation.canonical_submodule_pair.main_equidistribution_and_entropy_bounds.box_shift_operator_properties

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.canonical_submodule_pair.box_surjectivity_constructions

variable {σ Pl h_pl_type : Type} (e : root_continuity_and_factorization Pl h_pl_type σ)
  {Q' : σ → ℕ}

theorem box_shift_up (c : Pl → ℤ) (b : Box Q') (π : Pl) :
    box_add_at_index e 0 c b (e.up π) = b (e.up π) + ((c π : ℤ) : ZMod (Q' (e.up π))) := by
  simp [box_add_at_index, root_continuity_and_factorization.up]

theorem shift_at_lo (c : Pl → ℤ) (b : Box Q') (π : Pl) : box_add_at_index e 0 c b (e.lo π) = b (e.lo π) := by
  simp [box_add_at_index, root_continuity_and_factorization.lo]

theorem box_shift_inr (c : Pl → ℤ) (b : Box Q') (i : h_pl_type) :
    box_add_at_index e 0 c b (e (Sum.inr i)) = b (e (Sum.inr i)) := by
  simp [box_add_at_index]

theorem box_shift_compose (c c' : Pl → ℤ) (b : Box Q') :
    box_add_at_index e 0 c (box_add_at_index e 0 c' b) = box_add_at_index e 0 (c + c') b := by
  funext α
  obtain ⟨x, rfl⟩ := e.surjective α
  rcases x with ⟨π, j⟩ | i
  · fin_cases j
    · show box_add_at_index e 0 c (box_add_at_index e 0 c' b) (e.up π) = box_add_at_index e 0 (c + c') b (e.up π)
      rw [box_shift_up, box_shift_up, box_shift_up, Pi.add_apply, Int.cast_add]
      abel
    · show box_add_at_index e 0 c (box_add_at_index e 0 c' b) (e.lo π) = box_add_at_index e 0 (c + c') b (e.lo π)
      rw [shift_at_lo, shift_at_lo, shift_at_lo]
  · rw [box_shift_inr, box_shift_inr, box_shift_inr]

theorem box_shift_zero (b : Box Q') : box_add_at_index e 0 (0 : Pl → ℤ) b = b := by
  funext α
  simp only [box_add_at_index]
  split <;> simp

theorem box_shift_bijective (c : Pl → ℤ) : Function.Bijective (box_add_at_index (Q' := Q') e 0 c) := by
  refine Function.bijective_iff_has_inverse.2 ⟨box_add_at_index e 0 (-c), fun b => ?_, fun b => ?_⟩
  · rw [box_shift_compose, neg_add_cancel, box_shift_zero]
  · rw [box_shift_compose, add_neg_cancel, box_shift_zero]

theorem zmod_val_mod_invariant {M a : ℕ} [NeZero M] (hM : a ∣ M) (x : ZMod M) {k : ℤ} (hk : (a : ℤ) ∣ k) :
    (x + (k : ZMod M)).val % a = x.val % a := by
  have h1 : (((x + (k : ZMod M)).val : ℕ) : ZMod a) = ((x.val : ℕ) : ZMod a) := by
    rw [ZMod.natCast_val, ZMod.natCast_val, ZMod.cast_add hM, ZMod.cast_intCast hM,
      (ZMod.intCast_zmod_eq_zero_iff_dvd k a).2 hk, add_zero]
  exact (ZMod.natCast_eq_natCast_iff' _ _ _).1 h1

section ratio_bounded_by_infimum
variable {σ Pl h_pl_type : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] (e : root_continuity_and_factorization Pl h_pl_type σ)

omit [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] in
theorem at_up_equals_a_times_q (a : ℕ) (q : σ → ℕ) (π : Pl) : e.rescale_modulus a q (e.up π) = a * q (e.up π) := by
  simp [root_continuity_and_factorization.rescale_modulus, root_continuity_and_factorization.up]

theorem scaled_box_shift_invariant {Q : σ → ℕ} {a : ℕ} [∀ α, NeZero (e.rescale_modulus a Q α)] (c : Pl → ℤ) (hc : ∀ π, (a : ℤ) ∣ c π)
    (b : Box (e.rescale_modulus a Q)) (π : Pl) : e.lifted_coordinate a (box_add_at_index e 0 c b) π = e.lifted_coordinate a b π := by
  unfold root_continuity_and_factorization.lifted_coordinate
  rw [shift_at_lo, box_shift_up, zmod_val_mod_invariant ⟨Q (e.up π), at_up_equals_a_times_q e a Q π⟩ _ (hc π)]

def ternary_coefficients : Fin 3 → ℤ := ![0, 1, -1]

theorem ternary_value_bounded {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ} [∀ α, NeZero (e.rescale_modulus a q α)] (imaginary_part_inequality : 1 ≤ a)
    (main_implication_one_holds_number_theoretic_transfer : a ≤ 2) {wi : ℤ} {Hn J : ℝ} (hw : 0 ≤ wi) (hwH : (wi : ℝ) ≤ Hn) (term_odirzr : 1 ≤ Hn)
    (sieve_nonzero_cond : ∀ π, Hn * J * q (e.lo π) ≤ q (e.up π)) (left_kernel_of_one_minus_eps : 4 ≤ J) (c : Box (e.rescale_modulus a q)) (π : Pl) :
    -1 ≤ e.inverse_linear_comb a wi c π ∧ e.inverse_linear_comb a wi c π ≤ 1 := by
  unfold root_continuity_and_factorization.inverse_linear_comb
  set Y : ℤ := ((e.ex a wi c (e.up π)).val : ℤ) with h_diff_at_4
  set X : ℤ := ((e.ex a wi c (e.lo π)).val : ℤ) with h_deriv_continuous
  set L : ℤ := ((c (e.up π)).val : ℤ) with h_theta_3
  have hY : Y < q (e.up π) := by rw [h_diff_at_4]; exact_mod_cast ZMod.val_lt _
  have hX : X < q (e.lo π) := by rw [h_deriv_continuous]; exact_mod_cast ZMod.val_lt _
  have hL : L < (a : ℤ) * q (e.up π) := by
    have h1 := lt_of_lt_of_eq (ZMod.val_lt (c (e.up π))) (at_up_equals_a_times_q e a q π)
    rw [h_theta_3]; exact_mod_cast h1
  have log_height_nonneg : 0 ≤ Y := by rw [h_diff_at_4]; positivity
  have h_log_height_nonneg_4 : 0 ≤ X := by rw [h_deriv_continuous]; positivity
  have l_pos : 0 ≤ L := by rw [h_theta_3]; positivity
  have q_le_u : (1 : ℤ) ≤ q (e.up π) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  have finrank_eq_2 : ((a : ℝ) * wi + 1) * X < (a : ℝ) * q (e.up π) := by
    have x_le_shift : (X : ℝ) ≤ q (e.lo π) := by exact_mod_cast hX.le
    have h_x_nonneg_2 : (0 : ℝ) ≤ X := by exact_mod_cast h_log_height_nonneg_4
    have h_a_le_two : (a : ℝ) ≤ 2 := by exact_mod_cast main_implication_one_holds_number_theoretic_transfer
    have h_one_le_a_2 : (1 : ℝ) ≤ a := by exact_mod_cast imaginary_part_inequality
    have wi_nonneg : (0 : ℝ) ≤ wi := by exact_mod_cast hw
    have h_q_lower_bound_2 : (1 : ℝ) ≤ q (e.up π) := by exact_mod_cast q_le_u
    have h_q_nonneg_2 : (0 : ℝ) ≤ q (e.lo π) := by positivity
    have h1 : (a : ℝ) * wi + 1 ≤ 3 * Hn := by nlinarith
    have h2 : ((a : ℝ) * wi + 1) * X ≤ 3 * Hn * q (e.lo π) := by
      calc ((a : ℝ) * wi + 1) * X ≤ 3 * Hn * X := by nlinarith
        _ ≤ 3 * Hn * q (e.lo π) := by nlinarith
    have h3 : 4 * (Hn * q (e.lo π)) ≤ q (e.up π) := by
      have := sieve_nonzero_cond π
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ Hn) h_q_nonneg_2]
    nlinarith
  have hint : ((a : ℤ) * wi + 1) * X < (a : ℤ) * q (e.up π) := by exact_mod_cast finrank_eq_2
  have hD : (0 : ℤ) < (a : ℤ) * q (e.up π) := by
    have : (1 : ℤ) ≤ a := by exact_mod_cast imaginary_part_inequality
    nlinarith
  set D : ℤ := (a : ℤ) * q (e.up π) with h_norm_bound_18
  set N : ℤ := (a : ℤ) * (Y + wi * X) + X - L with h_det_nonzero
  have hN1 : N < 2 * D := by
    have : (a : ℤ) * Y < D := by
      rw [h_norm_bound_18]; exact mul_lt_mul_of_pos_left hY (by exact_mod_cast imaginary_part_inequality)
    rw [h_det_nonzero]; nlinarith
  have hN2 : -D < N := by
    have : 0 ≤ (a : ℤ) * (Y + wi * X) + X := by positivity
    rw [h_det_nonzero]; linarith
  have h1 := Int.ediv_mul_le N hD.ne'
  have h2 := Int.lt_ediv_add_one_mul_self N hD
  constructor
  · by_contra hc
    push_neg at hc
    have : N / D + 1 ≤ -1 := by omega
    nlinarith
  · by_contra hc
    push_neg at hc
    have : 2 ≤ N / D := by omega
    nlinarith

theorem ternary_value_equals_coefficient {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ} [∀ α, NeZero (e.rescale_modulus a q α)] (imaginary_part_inequality : 1 ≤ a)
    (main_implication_one_holds_number_theoretic_transfer : a ≤ 2) {wi : ℤ} {Hn J : ℝ} (hw : 0 ≤ wi) (hwH : (wi : ℝ) ≤ Hn) (term_odirzr : 1 ≤ Hn)
    (sieve_nonzero_cond : ∀ π, Hn * J * q (e.lo π) ≤ q (e.up π)) (left_kernel_of_one_minus_eps : 4 ≤ J) (c : Box (e.rescale_modulus a q)) (π : Pl) :
    e.inverse_linear_comb a wi c π = ternary_coefficients (e.inverse_sign_indicator a wi c π) := by
  obtain ⟨h1, h2⟩ := ternary_value_bounded e imaginary_part_inequality main_implication_one_holds_number_theoretic_transfer hw hwH term_odirzr sieve_nonzero_cond left_kernel_of_one_minus_eps c π
  unfold root_continuity_and_factorization.inverse_sign_indicator
  split_ifs with h0 h_coeff_eq_5
  · simp [ternary_coefficients, h0]
  · simp [ternary_coefficients, h_coeff_eq_5]
  · simp [ternary_coefficients]; omega

end ratio_bounded_by_infimum

end spectral_character_approximation.canonical_submodule_pair.main_equidistribution_and_entropy_bounds.box_shift_operator_properties
