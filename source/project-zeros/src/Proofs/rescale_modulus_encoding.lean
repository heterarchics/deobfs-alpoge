module

public import Proofs.le_act_box_mod_quotient

@[expose] public section

open scoped NNReal

noncomputable section

namespace spectral_character_approximation.canonical_submodule_pair.main_equidistribution_and_entropy_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair

section Change
variable {σ Pl h_pl_type : Type} (e : root_continuity_and_factorization Pl h_pl_type σ)

theorem at_up_equals_a_times_q (a : ℕ) (q : σ → ℕ) (π : Pl) : e.rescale_modulus a q (e.up π) = a * q (e.up π) := by
  simp [root_continuity_and_factorization.rescale_modulus, root_continuity_and_factorization.up]

theorem scaled_modulus_lower (a : ℕ) (q : σ → ℕ) (π : Pl) : e.rescale_modulus a q (e.lo π) = q (e.lo π) / a := by
  simp [root_continuity_and_factorization.rescale_modulus, root_continuity_and_factorization.lo]

theorem at_inr_equals_q (a : ℕ) (q : σ → ℕ) (i : h_pl_type) : e.rescale_modulus a q (e (Sum.inr i)) = q (e (Sum.inr i)) := by
  simp [root_continuity_and_factorization.rescale_modulus]

theorem ex_upper_equals_lift {q : σ → ℕ} (a : ℕ) (w : ℤ) (X' : Box (e.rescale_modulus a q)) (π : Pl) :
    e.ex a w X' (e.up π) = ((e.lifted_offset a w X' π : ℤ) : ZMod (q (e.up π))) := by
  simp [root_continuity_and_factorization.ex, root_continuity_and_factorization.up]

theorem ex_lower_equals_lift {q : σ → ℕ} (a : ℕ) (w : ℤ) (X' : Box (e.rescale_modulus a q)) (π : Pl) :
    e.ex a w X' (e.lo π) = ((e.lifted_coordinate a X' π : ℕ) : ZMod (q (e.lo π))) := by
  simp [root_continuity_and_factorization.ex, root_continuity_and_factorization.lo]

theorem extraction_inner_cast {q : σ → ℕ} (a : ℕ) (w : ℤ) (X' : Box (e.rescale_modulus a q)) (i : h_pl_type) :
    e.ex a w X' (e (Sum.inr i)) = ((X' (e (Sum.inr i))).val : ZMod (q (e (Sum.inr i)))) := by
  simp [root_continuity_and_factorization.ex]

end Change

section section_scope_6
variable {σ Pl h_pl_type : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype h_pl_type]
  (e : root_continuity_and_factorization Pl h_pl_type σ)

theorem lt_modulus {q : σ → ℕ} {a : ℕ} [∀ α, NeZero (e.rescale_modulus a q α)] (ha : e.parameter_constraints_modular_lift_approximations a q) (X' : Box (e.rescale_modulus a q)) (π : Pl) :
    e.lifted_coordinate a X' π < q (e.lo π) := by
  obtain ⟨imaginary_part_inequality, log_height_division_bound⟩ := ha
  obtain ⟨m, hm⟩ := log_height_division_bound π
  have h1 := (ZMod.val_lt (X' (e.lo π))).trans_eq (scaled_modulus_lower e a q π)
  rw [hm, Nat.mul_div_cancel_left _ (by omega)] at h1
  have h2 : (X' (e.up π)).val % a < a := Nat.mod_lt _ (by omega)
  unfold root_continuity_and_factorization.lifted_coordinate
  rw [hm]
  nlinarith

theorem extraction_injective {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ} [∀ α, NeZero (e.rescale_modulus a q α)] (ha : e.parameter_constraints_modular_lift_approximations a q)
    (wi : ℤ) : Function.Injective (e.ex (q := q) a wi) := by
  intro X' X'' h
  have hlo : ∀ π, e.lifted_coordinate a X' π = e.lifted_coordinate a X'' π := by
    intro π
    have h1 := congrFun h (e.lo π)
    rw [ex_lower_equals_lift, ex_lower_equals_lift] at h1
    have h2 := congrArg ZMod.val h1
    rwa [ZMod.val_natCast_of_lt (lt_modulus e ha X' π), ZMod.val_natCast_of_lt (lt_modulus e ha X'' π)] at h2
  have imaginary_part_inequality : 0 < a := ha.1
  have hsplit : ∀ π, (X' (e.lo π)).val = (X'' (e.lo π)).val ∧
      (X' (e.up π)).val % a = (X'' (e.up π)).val % a := by
    intro π
    have h1 := hlo π
    unfold root_continuity_and_factorization.lifted_coordinate at h1
    have r1 : (X' (e.up π)).val % a < a := Nat.mod_lt _ imaginary_part_inequality
    have r2 : (X'' (e.up π)).val % a < a := Nat.mod_lt _ imaginary_part_inequality
    have d1 := congrArg (· / a) h1
    have m1 := congrArg (· % a) h1
    rw [Nat.mul_add_div imaginary_part_inequality, Nat.mul_add_div imaginary_part_inequality, Nat.div_eq_of_lt r1, Nat.div_eq_of_lt r2] at d1
    rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_mod, Nat.mod_mod] at m1
    exact ⟨by simpa using d1, m1⟩
  have complex_sign_to_zmod2 : ∀ α, (X' α).val = (X'' α).val := by
    intro α
    obtain ⟨s, rfl⟩ := e.surjective α
    rcases s with ⟨π, i⟩ | i
    · fin_cases i
      ·
        have hu : e (Sum.inl (π, 0)) = e.up π := rfl
        have h1 := congrFun h (e.up π)
        rw [ex_upper_equals_lift, ex_upper_equals_lift] at h1
        have h2 := (ZMod.intCast_eq_intCast_iff' _ _ _).mp h1
        have hlt : ∀ X : Box (e.rescale_modulus a q), (X (e.up π)).val / a < q (e.up π) := by
          intro X
          have := (ZMod.val_lt (X (e.up π))).trans_eq (at_up_equals_a_times_q e a q π)
          exact Nat.div_lt_of_lt_mul this
        have hq : (0 : ℤ) < q (e.up π) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
        unfold root_continuity_and_factorization.lifted_offset at h2
        rw [(hsplit π).1, hlo π] at h2
        have h3 : (((X' (e.up π)).val / a : ℕ) : ℤ) = (((X'' (e.up π)).val / a : ℕ) : ℤ) := by
          rw [sub_sub, sub_sub] at h2
          have h5 := (show Int.ModEq _ _ _ from h2).add_right (((X'' (e.lo π)).val : ℤ) + wi * ((e.lifted_coordinate a X'' π : ℕ) : ℤ))
          rw [sub_add_cancel, sub_add_cancel] at h5
          unfold Int.ModEq at h5
          have l1 := hlt X'
          have choice_q_H_pi_bound := hlt X''
          rwa [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast l1),
            Int.emod_eq_of_lt (by positivity) (by exact_mod_cast choice_q_H_pi_bound)] at h5
        have h4 : (X' (e.up π)).val / a = (X'' (e.up π)).val / a := by exact_mod_cast h3
        show (X' (e.up π)).val = (X'' (e.up π)).val
        rw [← Nat.div_add_mod (X' (e.up π)).val a, ← Nat.div_add_mod (X'' (e.up π)).val a, h4, (hsplit π).2]
      · exact (hsplit π).1
    · have h1 := congrFun h (e (Sum.inr i))
      rw [extraction_inner_cast, extraction_inner_cast] at h1
      have h2 := congrArg ZMod.val h1
      have l1 := (ZMod.val_lt (X' (e (Sum.inr i)))).trans_eq (at_inr_equals_q e a q i)
      have choice_q_H_pi_bound := (ZMod.val_lt (X'' (e (Sum.inr i)))).trans_eq (at_inr_equals_q e a q i)
      rwa [ZMod.val_natCast_of_lt l1, ZMod.val_natCast_of_lt choice_q_H_pi_bound] at h2
  funext α
  exact ZMod.val_injective _ (complex_sign_to_zmod2 α)

end section_scope_6

section section_name_15
variable {σ Pl h_pl_type : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype h_pl_type]
  (e : root_continuity_and_factorization Pl h_pl_type σ)

theorem modified_modulus_product_eq {q : σ → ℕ} {a : ℕ} (ha : e.parameter_constraints_modular_lift_approximations a q) : ∏ α, e.rescale_modulus a q α = ∏ α, q α := by
  rw [← e.prod_comp (e.rescale_modulus a q), ← e.prod_comp q]
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_prod_type, Fintype.prod_prod_type]
  congr 1
  · refine Finset.prod_congr rfl fun π _ => ?_
    rw [Fin.prod_univ_two, Fin.prod_univ_two]
    have h0 : e (Sum.inl (π, 0)) = e.up π := rfl
    have h1 : e (Sum.inl (π, 1)) = e.lo π := rfl
    rw [h0, h1, at_up_equals_a_times_q, scaled_modulus_lower]
    obtain ⟨m, hm⟩ := ha.2 π
    rw [hm, Nat.mul_div_cancel_left _ (by have := ha.1; omega)]
    ring
  · exact Finset.prod_congr rfl fun i _ => at_inr_equals_q e a q i

theorem ex_bijective {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ} [∀ α, NeZero (e.rescale_modulus a q α)] (ha : e.parameter_constraints_modular_lift_approximations a q)
    (wi : ℤ) : Function.Bijective (e.ex (q := q) a wi) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨extraction_injective e ha wi, ?_⟩
  simp only [Fintype.card_pi, ZMod.card]
  exact modified_modulus_product_eq e ha

end section_name_15

section section_scope
variable {σ Pl h_pl_type : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype h_pl_type]
  (e : root_continuity_and_factorization Pl h_pl_type σ)

theorem box_shift_up {Q' : σ → ℕ} (i : Fin 2) (c : Pl → ℤ) (b : Box Q') (π : Pl) :
    box_add_at_index e i c b (e.up π) = if (0 : Fin 2) = i then b (e.up π) + ((c π : ℤ) : ZMod (Q' (e.up π))) else b (e.up π) := by
  simp [box_add_at_index, root_continuity_and_factorization.up]

theorem shift_at_lo {Q' : σ → ℕ} (i : Fin 2) (c : Pl → ℤ) (b : Box Q') (π : Pl) :
    box_add_at_index e i c b (e.lo π) = if (1 : Fin 2) = i then b (e.lo π) + ((c π : ℤ) : ZMod (Q' (e.lo π))) else b (e.lo π) := by
  simp [box_add_at_index, root_continuity_and_factorization.lo]

theorem box_shift_inr {Q' : σ → ℕ} (i : Fin 2) (c : Pl → ℤ) (b : Box Q') (j : h_pl_type) :
    box_add_at_index e i c b (e (Sum.inr j)) = b (e (Sum.inr j)) := by
  simp [box_add_at_index]

theorem box_shift_compose {Q' : σ → ℕ} (i : Fin 2) (c c' : Pl → ℤ) (b : Box Q') :
    box_add_at_index e i c' (box_add_at_index e i c b) = box_add_at_index e i (c + c') b := by
  funext α
  obtain ⟨s, rfl⟩ := e.surjective α
  rcases s with ⟨π, j⟩ | j
  · simp only [box_add_at_index, Equiv.symm_apply_apply]
    split_ifs <;> simp [add_assoc]
  · simp [box_add_at_index]

theorem box_shift_zero {Q' : σ → ℕ} (i : Fin 2) (b : Box Q') : box_add_at_index e i 0 b = b := by
  funext α
  obtain ⟨s, rfl⟩ := e.surjective α
  rcases s with ⟨π, j⟩ | j
  · simp only [box_add_at_index, Equiv.symm_apply_apply]
    split_ifs <;> simp
  · simp [box_add_at_index]

theorem shift_index_injective {Q' : σ → ℕ} (i : Fin 2) (c : Pl → ℤ) : Function.Injective (box_add_at_index e (Q' := Q') i c) := by
  intro b b' h
  have := congrArg (box_add_at_index e i (-c)) h
  rwa [box_shift_compose, box_shift_compose, add_neg_cancel, box_shift_zero, box_shift_zero] at this

theorem mixed_radix_subtract_correct {Q q : σ → ℕ} {a : ℕ} [∀ α, NeZero (e.rescale_modulus a Q α)] [∀ α, NeZero (e.rescale_modulus a q α)] (ha : 0 < a)
    (hq : ∀ π, q (e.up π) ≤ Q (e.up π)) (b : Box (e.rescale_modulus a Q)) (c : Box (e.rescale_modulus a q)) (π : Pl) :
    box_diff_mod_quotient e a (box_add_at_index e 1 (box_sum_mod_quotient e a b c) (zmod_shift_add b c)) c π = box_sum_mod_quotient e a b c π := by
  unfold box_diff_mod_quotient box_sum_mod_quotient
  rw [box_shift_up]
  simp only [Fin.zero_eq_one_iff, OfNat.ofNat_ne_one, if_false]
  unfold zmod_shift_add
  have hN : e.rescale_modulus a Q (e.up π) = a * Q (e.up π) := at_up_equals_a_times_q e a Q π
  have hc : (c (e.up π)).val < e.rescale_modulus a Q (e.up π) := by
    have := (ZMod.val_lt (c (e.up π))).trans_eq (at_up_equals_a_times_q e a q π)
    rw [hN]
    exact lt_of_lt_of_le this (Nat.mul_le_mul_left _ (hq π))
  rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt hc]
  have hdvd : (a : ℤ) ∣ (e.rescale_modulus a Q (e.up π) : ℤ) := by rw [hN]; exact_mod_cast Dvd.intro _ rfl
  have key : ((((((b (e.up π)).val + (c (e.up π)).val) % e.rescale_modulus a Q (e.up π) : ℕ) : ℤ) -
      ((c (e.up π)).val : ℤ)) % (a : ℤ)) = (((b (e.up π)).val % a : ℕ) : ℤ) := by
    rw [Int.natCast_mod, Int.sub_emod, Int.emod_emod_of_dvd _ hdvd, ← Int.sub_emod]
    push_cast
    ring_nf
  rw [key, ← Nat.cast_add, ← Int.natCast_div]

end section_scope

section section_proof_2
variable {σ Pl h_pl_type : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype h_pl_type]
  (e : root_continuity_and_factorization Pl h_pl_type σ)

theorem mixed_radix_negation_correct {Q q : σ → ℕ} {a : ℕ} [∀ α, NeZero (e.rescale_modulus a Q α)] [∀ α, NeZero (e.rescale_modulus a q α)] (ha : 0 < a)
    (hq : ∀ π, q (e.up π) ≤ Q (e.up π)) (b : Box (e.rescale_modulus a Q)) (c : Box (e.rescale_modulus a q)) :
    box_add_at_index e 1 (fun π => -box_diff_mod_quotient e a (box_add_at_index e 1 (box_sum_mod_quotient e a b c) (zmod_shift_add b c)) c π)
      (box_add_at_index e 1 (box_sum_mod_quotient e a b c) (zmod_shift_add b c)) = zmod_shift_add b c := by
  have h : (fun π => -box_diff_mod_quotient e a (box_add_at_index e 1 (box_sum_mod_quotient e a b c) (zmod_shift_add b c)) c π) = -box_sum_mod_quotient e a b c := by
    funext π
    rw [mixed_radix_subtract_correct e ha hq]
    rfl
  rw [h, box_shift_compose, add_neg_cancel, box_shift_zero]

theorem chinese_remainder_bijectivity_zmod_equidistribution_main {Q q : σ → ℕ} [∀ α, NeZero (Q α)] (c : Box q) :
    Function.Bijective fun b : Box Q => zmod_shift_add b c := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun b b' h => ?_, rfl⟩
  funext α
  have := congrFun h α
  simpa [zmod_shift_add] using this

theorem box_pairing_bijective_main_equidistribution_and_entropy_bounds {Q q : σ → ℕ} {a : ℕ} [∀ α, NeZero (e.rescale_modulus a Q α)] (c : Box (e.rescale_modulus a q)) :
    Function.Bijective fun b : Box (e.rescale_modulus a Q) => box_add_at_index e 1 (box_sum_mod_quotient e a b c) (zmod_shift_add b c) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun b b' h => ?_, rfl⟩
  dsimp only at h
  have bound_monotone_exponent : ∀ π, b (e.up π) = b' (e.up π) := by
    intro π
    have := congrFun h (e.up π)
    rw [box_shift_up, box_shift_up] at this
    simpa [zmod_shift_add] using this
  have hκ : box_sum_mod_quotient e a b c = box_sum_mod_quotient e a b' c := by
    funext π
    simp [box_sum_mod_quotient, bound_monotone_exponent π]
  rw [hκ] at h
  exact (chinese_remainder_bijectivity_zmod_equidistribution_main c).1 (shift_index_injective e 1 _ h)

theorem box_pairing_compatible_with_projection {Q q : σ → ℕ} {a : ℕ} (b : Box (e.rescale_modulus a Q)) (c : Box (e.rescale_modulus a q)) :
    e.zero_at_special_indices (box_add_at_index e 1 (box_sum_mod_quotient e a b c) (zmod_shift_add b c)) = zmod_shift_add (e.zero_at_special_indices b) (e.zero_at_special_indices c) := by
  funext α
  obtain ⟨s, rfl⟩ := e.surjective α
  rcases s with ⟨π, j⟩ | j
  · fin_cases j
    · have hn : ¬ e.is_lo (e.up π) := by
        rintro ⟨π', h'⟩
        have := e.injective h'
        simp at this
      show e.zero_at_special_indices (box_add_at_index e 1 (box_sum_mod_quotient e a b c) (zmod_shift_add b c)) (e.up π) =
        zmod_shift_add (e.zero_at_special_indices b) (e.zero_at_special_indices c) (e.up π)
      simp only [root_continuity_and_factorization.zero_at_special_indices, hn, if_false, box_shift_up, zmod_shift_add]
      simp
    · have hl : e.is_lo (e.lo π) := ⟨π, rfl⟩
      show e.zero_at_special_indices (box_add_at_index e 1 (box_sum_mod_quotient e a b c) (zmod_shift_add b c)) (e.lo π) =
        zmod_shift_add (e.zero_at_special_indices b) (e.zero_at_special_indices c) (e.lo π)
      simp [root_continuity_and_factorization.zero_at_special_indices, hl, zmod_shift_add]
  · have hn : ¬ e.is_lo (e (Sum.inr j)) := by
      rintro ⟨π', h'⟩
      have := e.injective h'
      simp at this
    simp [root_continuity_and_factorization.zero_at_special_indices, hn, box_shift_inr, zmod_shift_add]

theorem box_pairing_compatible_with {Q q : σ → ℕ} (b : Box Q) (c : Box q) :
    e.lower_bound_function (zmod_shift_add b c) = zmod_shift_add (e.lower_bound_function b) (e.lower_bound_function c) := by
  funext α
  by_cases h : e.is_lo α <;> simp [root_continuity_and_factorization.lower_bound_function, h, zmod_shift_add]

end section_proof_2

end spectral_character_approximation.canonical_submodule_pair.main_equidistribution_and_entropy_bounds
