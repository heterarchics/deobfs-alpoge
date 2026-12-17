module

public import Proofs.modular_correction_bounds

@[expose] public section

noncomputable section

namespace spectral_character_approximation.modular_action_structure.modular_frame_parameters.residue_uniqueness

open spectral_character_approximation.modular_action_structure.modular_frame_parameters

theorem residue_number_system_uniqueness (S : parameter_structure_modular_frame_parameters) (x y : ℕ → ℤ)
    (hx0 : ∃ v : ℤ, 0 ≤ v ∧ v < S.max_power_def ∧ x 0 = S.Ω * v) (hy0 : ∃ v : ℤ, 0 ≤ v ∧ v < S.max_power_def ∧ y 0 = S.Ω * v)
    (hx : ∀ j, 1 ≤ j → j ≤ S.r → 0 ≤ x j ∧ x j < S.N j) (hy : ∀ j, 1 ≤ j → j ≤ S.r → 0 ≤ y j ∧ y j < S.N j)
    (hH : ∀ j < S.r, ((x j / S.P + x (j + 1) : ℤ) : ZMod (S.scaled_N_def j)) = ((y j / S.P + y (j + 1) : ℤ) : ZMod (S.scaled_N_def j)))
    (hC : x S.r / S.w = y S.r / S.w) :
    ∀ j ≤ S.r, x j = y j := by
  have hP : (0 : ℤ) < S.P := by have := S.lower_bound; omega
  have hw : (0 : ℤ) < S.w := by exact_mod_cast S.weight_positive
  have hr := S.h_r_ge_one_2
  obtain ⟨M, hM⟩ : ∃ M : ℤ, M = (S.P : ℤ) ^ (S.r - 1) * S.w := ⟨_, rfl⟩
  have omega1_relation : 0 < M := by rw [hM]; positivity
  have sym_implies : (S.Ω : ℤ) = S.P * M := by
    have e : S.r = S.r - 1 + 1 := by omega
    simp only [parameter_structure_modular_frame_parameters.Ω, hM]
    push_cast
    rw [e, pow_succ, Nat.add_sub_cancel]
    ring
  have h_height_divisibility : ∀ j, M ∣ (S.scaled_N_def j : ℤ) := fun j =>
    ⟨(S.P : ℤ) ^ (S.a + (S.r - j) * (S.υ + 1)), by simp only [parameter_structure_modular_frame_parameters.scaled_N_def, hM]; push_cast; ring⟩
  have height_submodule_eq : (S.scaled_N_def 0 : ℤ) = M * S.max_power_def := by
    simp only [parameter_structure_modular_frame_parameters.scaled_N_def, parameter_structure_modular_frame_parameters.max_power_def, hM, Nat.sub_zero]
    push_cast
    ring
  have hN : ∀ j, (S.N j : ℤ) = S.P * S.scaled_N_def j := fun j => by
    have e : S.r = S.r - 1 + 1 := by omega
    simp only [parameter_structure_modular_frame_parameters.N, parameter_structure_modular_frame_parameters.scaled_N_def, parameter_structure_modular_frame_parameters.Ω]
    push_cast
    rw [e, pow_succ, Nat.add_sub_cancel]
    ring
  have h_apply_3 : ∀ j < S.r, (S.scaled_N_def j : ℤ) ∣ (y j / S.P + y (j + 1)) - (x j / S.P + x (j + 1)) := fun j hj =>
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (hH j hj)
  obtain ⟨sup_valuation_of_finite_family, h_sup_valuation, h_val_x1_sub, hvx⟩ := hx0
  obtain ⟨valuation_span_power_height_bound, h_val_ne_zero, h_val_gt_one, hvy⟩ := hy0
  have zero_character_bounded_denominator : x 0 / S.P = M * sup_valuation_of_finite_family ∧ y 0 / S.P = M * valuation_span_power_height_bound :=
    ⟨by rw [hvx, sym_implies, mul_assoc]; exact Int.mul_ediv_cancel_left _ hP.ne',
      by rw [hvy, sym_implies, mul_assoc]; exact Int.mul_ediv_cancel_left _ hP.ne'⟩
  have lin_diff_eq : ∀ a b : ℤ, |a % S.P - b % S.P| < S.P := fun a b => by
    have h1 := Int.emod_nonneg a hP.ne'
    have h2 := Int.emod_lt_of_pos a hP
    have h3 := Int.emod_nonneg b hP.ne'
    have h4 := Int.emod_lt_of_pos b hP
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  have bound_monotone_exponent : ∀ k, 1 ≤ k → k ≤ S.r → ((S.P : ℤ) ^ (S.r - k) * S.w ∣ x k - y k) ∧
      ∀ i, 1 ≤ i → i < k → x i % S.P = y i % S.P := by
    intro k from_membership
    induction k, from_membership using Nat.le_induction with
    | base =>
      intro _
      refine ⟨?_, fun i hi hi' => absurd hi' (by omega)⟩
      have h := (h_height_divisibility 0).trans (h_apply_3 0 (by omega))
      rw [zero_character_bounded_denominator.1, zero_character_bounded_denominator.2] at h
      have e : x 1 - y 1 = M * (valuation_span_power_height_bound - sup_valuation_of_finite_family) - ((M * valuation_span_power_height_bound + y (0 + 1)) - (M * sup_valuation_of_finite_family + x (0 + 1))) := by ring
      rw [← hM, e]
      exact dvd_sub (dvd_mul_right _ _) h
    | succ k hk ih =>
      intro h_ker_finrank_eq
      obtain ⟨h1_2, ihr⟩ := ih (by omega)
      obtain ⟨t, ht⟩ : ∃ t, S.r = k + 1 + t := ⟨S.r - (k + 1), by omega⟩
      have e1 : S.r - k = t + 1 := by omega
      have e2 : S.r - (k + 1) = t := by omega
      have eval_rename_sum_inr_eq_aeval_map : S.r - 1 = k + t := by omega
      rw [e1] at h1_2
      rw [e2]
      have hh := h_apply_3 k (by omega)
      have ex := Int.emod_def (x k) S.P
      have eval_mv_poly_map := Int.emod_def (y k) S.P
      have key : (x k % S.P - y k % S.P) - S.P * (x (k + 1) - y (k + 1)) =
          (x k - y k) + S.P * ((y k / S.P + y (k + 1)) - (x k / S.P + x (k + 1))) := by
        linear_combination ex - eval_mv_poly_map
      have hQ : (S.P : ℤ) ^ (t + 1) * S.w ∣ (x k % S.P - y k % S.P) - S.P * (x (k + 1) - y (k + 1)) := by
        rw [key]
        refine dvd_add h1_2 ?_
        have eq_inv_right : (S.P : ℤ) ^ (t + 1) * S.w ∣ S.P * M :=
          ⟨(S.P : ℤ) ^ k, by rw [hM, eval_rename_sum_inr_eq_aeval_map]; ring⟩
        exact eq_inv_right.trans (mul_dvd_mul_left _ ((h_height_divisibility k).trans hh))
      have hPQ : (S.P : ℤ) ∣ (S.P : ℤ) ^ (t + 1) * S.w := ⟨(S.P : ℤ) ^ t * S.w, by ring⟩
      have he : x k % S.P - y k % S.P = 0 := by
        refine Int.eq_zero_of_abs_lt_dvd ?_ (lin_diff_eq _ _)
        have h := hPQ.trans hQ
        have e : x k % S.P - y k % S.P =
            ((x k % S.P - y k % S.P) - S.P * (x (k + 1) - y (k + 1))) + S.P * (x (k + 1) - y (k + 1)) := by
          ring
        rw [e]
        exact dvd_add h (dvd_mul_right _ _)
      refine ⟨?_, fun i hi hi' => ?_⟩
      · rw [he, zero_sub] at hQ
        have e : (S.P : ℤ) ^ (t + 1) * S.w = S.P * ((S.P : ℤ) ^ t * S.w) := by ring
        rw [e, dvd_neg] at hQ
        exact (mul_dvd_mul_iff_left hP.ne').1 hQ
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hi' with h | h
        · exact ihr i hi h
        · subst h
          linarith
  obtain ⟨hdr, hres⟩ := bound_monotone_exponent S.r hr le_rfl
  rw [Nat.sub_self, pow_zero, one_mul] at hdr
  have htop : x S.r = y S.r := by
    have ex := Int.emod_def (x S.r) S.w
    have eval_mv_poly_map := Int.emod_def (y S.r) S.w
    have h1 := Int.emod_nonneg (x S.r) hw.ne'
    have h2 := Int.emod_lt_of_pos (x S.r) hw
    have h3 := Int.emod_nonneg (y S.r) hw.ne'
    have h4 := Int.emod_lt_of_pos (y S.r) hw
    have e : x S.r - y S.r = x S.r % S.w - y S.r % S.w := by
      rw [hC] at ex
      linarith
    have h0 := Int.eq_zero_of_abs_lt_dvd hdr (by rw [e]; exact abs_lt.2 ⟨by linarith, by linarith⟩)
    linarith
  have h_equiv_2 : ∀ k ≤ S.r, x (S.r - k) = y (S.r - k) := by
    intro k
    induction k with
    | zero => intro _; simpa using htop
    | succ k ih =>
      intro hk
      obtain ⟨j, hj⟩ : ∃ j, S.r - (k + 1) = j := ⟨_, rfl⟩
      have hj1 : S.r - k = j + 1 := by omega
      rw [hj]
      have hnext := ih (by omega)
      rw [hj1] at hnext
      have hh := h_apply_3 j (by omega)
      rw [hnext, add_sub_add_right_eq_sub] at hh
      rcases Nat.eq_zero_or_pos j with h0 | hpos
      · subst h0
        rw [zero_character_bounded_denominator.1, zero_character_bounded_denominator.2, height_submodule_eq, ← mul_sub] at hh
        have boolean_component_weight := Int.eq_zero_of_abs_lt_dvd ((mul_dvd_mul_iff_left omega1_relation.ne').1 hh)
          (abs_lt.2 ⟨by linarith, by linarith⟩)
        rw [hvx, hvy]
        have : sup_valuation_of_finite_family = valuation_span_power_height_bound := by linarith
        rw [this]
      · obtain ⟨hx1, hx2⟩ := hx j hpos (by omega)
        obtain ⟨hy1, hy2⟩ := hy j hpos (by omega)
        have nat_le_mul_height : (0 : ℤ) < S.scaled_N_def j := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (S.scaled_N_def j))
        have bounded_function_finset : x j / S.P < S.scaled_N_def j := Int.ediv_lt_of_lt_mul hP (by rw [mul_comm, ← hN]; exact hx2)
        have h_b_le_y : y j / S.P < S.scaled_N_def j := Int.ediv_lt_of_lt_mul hP (by rw [mul_comm, ← hN]; exact hy2)
        have h_ediv_nonneg := Int.ediv_nonneg hx1 hP.le
        have dot_product_zero := Int.ediv_nonneg hy1 hP.le
        have hq := Int.eq_zero_of_abs_lt_dvd hh (abs_lt.2 ⟨by linarith, by linarith⟩)
        have hr' := hres j hpos (by omega)
        have ex := Int.emod_def (x j) S.P
        have eval_mv_poly_map := Int.emod_def (y j) S.P
        have hq' : x j / S.P = y j / S.P := by linarith
        rw [hq'] at ex
        linarith
  intro j hj
  have h := h_equiv_2 (S.r - j) (by omega)
  rwa [Nat.sub_sub_self hj] at h

end spectral_character_approximation.modular_action_structure.modular_frame_parameters.residue_uniqueness
