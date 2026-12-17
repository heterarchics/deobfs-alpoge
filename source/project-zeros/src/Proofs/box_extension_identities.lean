module

public import Proofs.rescale_modulus_encoding

@[expose] public section

open scoped NNReal

noncomputable section

namespace spectral_character_approximation.canonical_submodule_pair.main_equidistribution_and_entropy_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair

section Char
variable {σ Pl h_pl_type : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype h_pl_type]
  (e : root_continuity_and_factorization Pl h_pl_type σ)

theorem box_divisibility_identity {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ} [∀ α, NeZero (e.rescale_modulus a q α)] (ha : e.parameter_constraints_modular_lift_approximations a q) (wi : ℤ)
    (X' : Box (e.rescale_modulus a q)) (π : Pl) :
    ((a : ℤ) * q (e.up π)) ∣ (a : ℤ) * (((e.ex a wi X' (e.up π)).val : ℤ) + wi * ((e.ex a wi X' (e.lo π)).val : ℤ)) +
      ((e.ex a wi X' (e.lo π)).val : ℤ) - ((X' (e.up π)).val : ℤ) := by
  have hX : (e.ex a wi X' (e.lo π)).val = e.lifted_coordinate a X' π := by
    rw [ex_lower_equals_lift, ZMod.val_natCast_of_lt (lt_modulus e ha X' π)]
  have hY : ((e.ex a wi X' (e.up π)).val : ZMod (q (e.up π))) = ((e.lifted_offset a wi X' π : ℤ) : ZMod (q (e.up π))) := by
    rw [ex_upper_equals_lift, ZMod.natCast_val, ZMod.cast_id]
  have hY' : (q (e.up π) : ℤ) ∣ ((e.ex a wi X' (e.up π)).val : ℤ) - e.lifted_offset a wi X' π := by
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
    simpa using hY.symm
  obtain ⟨k, hk⟩ := hY'
  refine ⟨k, ?_⟩
  rw [hX]
  have hL := Nat.div_add_mod (X' (e.up π)).val a
  unfold root_continuity_and_factorization.lifted_offset at hk
  unfold root_continuity_and_factorization.lifted_coordinate at hk ⊢
  generalize (X' (e.up π)).val / a = u at hk hL
  generalize (X' (e.up π)).val % a = r at hk hL ⊢
  rw [← hL]
  push_cast at hk ⊢
  linear_combination (a : ℤ) * hk

end Char

section section_local
variable {σ Pl h_pl_type : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype h_pl_type]
  (e : root_continuity_and_factorization Pl h_pl_type σ)

theorem box_extension_inverse {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ} [∀ α, NeZero (e.rescale_modulus a q α)] (ha : e.parameter_constraints_modular_lift_approximations a q) (wi : ℤ)
    (x : Box (e.rescale_modulus a q)) (y : Box q)
    (bound_monotone_exponent : ∀ π, x (e.up π) = (((a : ℤ) * (((y (e.up π)).val : ℤ) + wi * ((y (e.lo π)).val : ℤ)) +
      ((y (e.lo π)).val : ℤ) : ℤ) : ZMod (e.rescale_modulus a q (e.up π))))
    (hlo : ∀ π, (x (e.lo π)).val = (y (e.lo π)).val / a)
    (fiber_product_construction : ∀ j, (x (e (Sum.inr j))).val = (y (e (Sum.inr j))).val) : e.ex a wi x = y := by
  obtain ⟨x₀, rfl⟩ := (ex_bijective e ha wi).2 y
  congr 1
  have imaginary_part_inequality : 0 < a := ha.1
  have complex_sign_to_zmod2 : ∀ α, (x α).val = (x₀ α).val := by
    intro α
    obtain ⟨s, rfl⟩ := e.surjective α
    rcases s with ⟨π, j⟩ | j
    · fin_cases j
      · show (x (e.up π)).val = (x₀ (e.up π)).val
        congr 1
        rw [bound_monotone_exponent π]
        obtain ⟨k, hk⟩ := box_divisibility_identity e ha wi x₀ π
        have hN : ((e.rescale_modulus a q (e.up π) : ℕ) : ℤ) = (a : ℤ) * q (e.up π) := by rw [at_up_equals_a_times_q]; push_cast; ring
        rw [← ZMod.natCast_zmod_val (x₀ (e.up π)),
          show (((x₀ (e.up π)).val : ℕ) : ZMod (e.rescale_modulus a q (e.up π))) =
            ((((x₀ (e.up π)).val : ℕ) : ℤ) : ZMod (e.rescale_modulus a q (e.up π))) by simp,
          ZMod.intCast_eq_intCast_iff_dvd_sub, hN]
        exact ⟨-k, by linarith⟩
      · show (x (e.lo π)).val = (x₀ (e.lo π)).val
        rw [hlo π, ex_lower_equals_lift, ZMod.val_natCast_of_lt (lt_modulus e ha x₀ π)]
        unfold root_continuity_and_factorization.lifted_coordinate
        rw [Nat.mul_add_div imaginary_part_inequality, Nat.div_eq_of_lt (Nat.mod_lt _ imaginary_part_inequality), add_zero]
    · show (x (e (Sum.inr j))).val = (x₀ (e (Sum.inr j))).val
      rw [fiber_product_construction j, extraction_inner_cast]
      exact ZMod.val_natCast_of_lt ((ZMod.val_lt _).trans_eq (at_inr_equals_q e a q j))
  funext α
  exact ZMod.val_injective _ (complex_sign_to_zmod2 α)

end section_local

section Sum
variable {σ Pl h_pl_type : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype h_pl_type]
  (e : root_continuity_and_factorization Pl h_pl_type σ)

theorem box_extension_coefficient_identity {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ} [∀ α, NeZero (e.rescale_modulus a q α)] (ha : e.parameter_constraints_modular_lift_approximations a q) (wi : ℤ)
    (c : Box (e.rescale_modulus a q)) (π : Pl) :
    (a : ℤ) * q (e.up π) * e.inverse_linear_comb a wi c π = (a : ℤ) * (((e.ex a wi c (e.up π)).val : ℤ) +
      wi * ((e.ex a wi c (e.lo π)).val : ℤ)) + ((e.ex a wi c (e.lo π)).val : ℤ) - ((c (e.up π)).val : ℤ) := by
  unfold root_continuity_and_factorization.inverse_linear_comb
  rw [mul_comm]
  exact Int.ediv_mul_cancel (box_divisibility_identity e ha wi c π)

theorem box_extension_additivity {q Q : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (Q α)] {a : ℕ} [∀ α, NeZero (e.rescale_modulus a q α)]
    [∀ α, NeZero (e.rescale_modulus a Q α)] (ha : e.parameter_constraints_modular_lift_approximations a q) (h_log_deriv : e.parameter_constraints_modular_lift_approximations a Q) (h_mem_3 : ∀ α, q α ≤ Q α) (wi : ℤ)
    (b : Box (e.rescale_modulus a Q)) (c : Box (e.rescale_modulus a q)) (hno : ∀ π, e.lifted_coordinate a b π + e.lifted_coordinate a c π < Q (e.lo π)) :
    e.ex (q := Q) a wi (box_add_at_index e 0 (fun π => (a : ℤ) * q (e.up π) * e.inverse_linear_comb a wi c π)
      (box_add_at_index e 1 (box_sum_mod_quotient e a b c) (zmod_shift_add b c))) = zmod_shift_add (e.ex a wi b) (e.ex a wi c) := by
  have imaginary_part_inequality : 0 < a := ha.1
  have h_witness_59 : ∀ π, (e.ex (q := Q) a wi b (e.lo π)).val = e.lifted_coordinate a b π := fun π => by
    rw [ex_lower_equals_lift, ZMod.val_natCast_of_lt (lt_modulus e h_log_deriv b π)]
  have h_analytic_at_2 : ∀ π, (e.ex (q := q) a wi c (e.lo π)).val = e.lifted_coordinate a c π := fun π => by
    rw [ex_lower_equals_lift, ZMod.val_natCast_of_lt (lt_modulus e ha c π)]
  have h_witness_prop_2 : ∀ π, (zmod_shift_add (e.ex (q := Q) a wi b) (e.ex (q := q) a wi c) (e.lo π)).val =
      e.lifted_coordinate a b π + e.lifted_coordinate a c π := fun π => by
    unfold zmod_shift_add
    rw [ZMod.val_add, ZMod.val_natCast, h_witness_59, h_analytic_at_2, Nat.mod_eq_of_lt ((lt_modulus e ha c π).trans_le (h_mem_3 _)),
      Nat.mod_eq_of_lt (hno π)]
  apply box_extension_inverse e h_log_deriv wi
  · intro π
    set N := e.rescale_modulus a Q (e.up π) with card_def_x
    have hN : (N : ℤ) = (a : ℤ) * Q (e.up π) := by rw [card_def_x, at_up_equals_a_times_q]; push_cast; ring
    rw [box_shift_up, box_shift_up, if_pos rfl, if_neg (by decide), h_witness_prop_2 π]
    unfold zmod_shift_add
    have hvc : ((c (e.up π)).val : ZMod N) = ((((c (e.up π)).val : ℕ) : ℤ) : ZMod N) := by simp
    rw [← ZMod.natCast_zmod_val (b (e.up π)), hvc,
      show (((b (e.up π)).val : ℕ) : ZMod N) = ((((b (e.up π)).val : ℕ) : ℤ) : ZMod N) by simp,
      ← Int.cast_add, ← Int.cast_add, ZMod.intCast_eq_intCast_iff_dvd_sub, hN]
    rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt
      ((ZMod.val_lt (e.ex (q := q) a wi c (e.up π))).trans_le (h_mem_3 _))]
    have norm_inv_two_complex_le_one := box_extension_coefficient_identity e ha wi c π
    obtain ⟨k₁, hk₁⟩ := box_divisibility_identity e h_log_deriv wi b π
    rw [h_witness_59] at hk₁
    rw [h_analytic_at_2] at norm_inv_two_complex_le_one
    rw [norm_inv_two_complex_le_one]
    set phi_representable := Q (e.up π)
    set val_set := (e.ex (q := Q) a wi b (e.up π)).val
    set val_extracted := (e.ex (q := q) a wi c (e.up π)).val
    have hm : (((val_set + val_extracted) % phi_representable : ℕ) : ℤ) = (val_set : ℤ) + val_extracted - phi_representable * (((val_set + val_extracted) / phi_representable : ℕ) : ℤ) := by
      have := Nat.mod_add_div (val_set + val_extracted) phi_representable
      push_cast
      linarith [show ((val_set + val_extracted : ℕ) : ℤ) = ((val_set + val_extracted) % phi_representable : ℕ) + phi_representable * (((val_set + val_extracted) / phi_representable : ℕ) : ℤ) by
        exact_mod_cast this.symm]
    rw [hm]
    refine ⟨k₁ - (((val_set + val_extracted) / phi_representable : ℕ) : ℤ), ?_⟩
    push_cast at hk₁ ⊢
    linear_combination hk₁
  · intro π
    have h1 := hno π
    unfold root_continuity_and_factorization.lifted_coordinate at h1
    rw [h_witness_prop_2 π, shift_at_lo, shift_at_lo, if_neg (by decide), if_pos rfl]
    unfold zmod_shift_add box_sum_mod_quotient root_continuity_and_factorization.lifted_coordinate
    set M := e.rescale_modulus a Q (e.lo π) with matrix_def_proof
    have hM : Q (e.lo π) = a * M := by
      obtain ⟨m, hm⟩ := h_log_deriv.2 π
      rw [matrix_def_proof, scaled_modulus_lower, hm, Nat.mul_div_cancel_left _ imaginary_part_inequality]
    have q_in_span : e.rescale_modulus a q (e.lo π) ≤ M := by
      rw [matrix_def_proof, scaled_modulus_lower, scaled_modulus_lower]
      exact Nat.div_le_div_right (h_mem_3 _)
    set q_one_identity_bound := (b (e.lo π)).val
    set mod_Mprime_combined := (c (e.lo π)).val
    set growth_factor_expr := (b (e.up π)).val % a
    set tower_hom_comp_constants_is_phi := (c (e.up π)).val % a
    have h_v_cond : mod_Mprime_combined < M := (ZMod.val_lt _).trans_le q_in_span
    have hsum := Nat.div_add_mod (growth_factor_expr + tower_hom_comp_constants_is_phi) a
    have hlt : q_one_identity_bound + mod_Mprime_combined + (growth_factor_expr + tower_hom_comp_constants_is_phi) / a < M := by
      rw [hM] at h1
      by_contra hcon
      push_neg at hcon
      have h2 : a * M ≤ a * (q_one_identity_bound + mod_Mprime_combined + (growth_factor_expr + tower_hom_comp_constants_is_phi) / a) := Nat.mul_le_mul_left _ hcon
      have e1 : a * (q_one_identity_bound + mod_Mprime_combined + (growth_factor_expr + tower_hom_comp_constants_is_phi) / a) + (growth_factor_expr + tower_hom_comp_constants_is_phi) % a = a * q_one_identity_bound + growth_factor_expr + (a * mod_Mprime_combined + tower_hom_comp_constants_is_phi) := by
        rw [Nat.mul_add, Nat.mul_add, add_assoc, hsum]
        ring
      omega
    rw [Int.cast_natCast]
    rw [ZMod.val_add, ZMod.val_add, ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt h_v_cond,
      Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.le_add_right _ _) hlt),
      Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.le_add_left _ _) hlt),
      Nat.mod_eq_of_lt hlt]
    have hr : a * q_one_identity_bound + growth_factor_expr + (a * mod_Mprime_combined + tower_hom_comp_constants_is_phi) = a * (q_one_identity_bound + mod_Mprime_combined + (growth_factor_expr + tower_hom_comp_constants_is_phi) / a) + (growth_factor_expr + tower_hom_comp_constants_is_phi) % a := by
      rw [Nat.mul_add, Nat.mul_add]
      omega
    rw [hr, Nat.mul_add_div imaginary_part_inequality, Nat.div_eq_of_lt (Nat.mod_lt _ imaginary_part_inequality), add_zero]
  · intro j
    rw [box_shift_inr, box_shift_inr]
    unfold zmod_shift_add
    rw [extraction_inner_cast, extraction_inner_cast, ZMod.val_add, ZMod.val_add, ZMod.val_natCast, ZMod.val_natCast, ZMod.val_natCast,
      ZMod.val_natCast]
    have hb := (ZMod.val_lt (b (e (Sum.inr j)))).trans_eq (at_inr_equals_q e a Q j)
    have hc := (ZMod.val_lt (c (e (Sum.inr j)))).trans_eq (at_inr_equals_q e a q j)
    generalize (b (e (Sum.inr j))).val = vb at hb ⊢
    generalize (c (e (Sum.inr j))).val = pi_coding at hc ⊢
    rw [at_inr_equals_q e a Q j, Nat.mod_eq_of_lt (hc.trans_le (h_mem_3 _)), Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hc,
      Nat.mod_eq_of_lt (hc.trans_le (h_mem_3 _))]

end Sum

end spectral_character_approximation.canonical_submodule_pair.main_equidistribution_and_entropy_bounds
