module

public import Proofs.modular_frame_parameters

@[expose] public section

noncomputable section
open scoped BigOperators

namespace spectral_character_approximation.modular_action_structure.modular_frame_parameters.submodule_matrix_relation

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds additive_combinatorics_sieve.Field spectral_character_approximation.modular_action_structure.modular_frame_parameters

variable (S : parameter_structure_modular_frame_parameters)

theorem S_P_pos : 0 < S.P := by
  have := S.lower_bound
  omega

theorem norm_recurrence (j : ℕ) : S.N j = S.P * S.scaled_N_def j := by
  obtain ⟨r', hr⟩ : ∃ r', S.r = r' + 1 := ⟨S.r - 1, by have := S.h_r_ge_one_2; omega⟩
  simp only [parameter_structure_modular_frame_parameters.N, parameter_structure_modular_frame_parameters.scaled_N_def, parameter_structure_modular_frame_parameters.Ω, hr, Nat.add_sub_cancel]
  ring

theorem S_N_recurrence (j : ℕ) (hj : j < S.r) : S.N j = S.P * S.P ^ S.υ * S.N (j + 1) := by
  have h : S.r - j = (S.r - (j + 1)) + 1 := by omega
  simp only [parameter_structure_modular_frame_parameters.N, h]
  ring

theorem S_N_zero_eq_omega : S.N 0 = S.Ω * S.max_power_def := by
  simp [parameter_structure_modular_frame_parameters.N, parameter_structure_modular_frame_parameters.max_power_def]

theorem mod_P_independent_of_a (j : ℕ) (a T : ℤ) : slice_function S.P j a T % S.P = T % S.P := by
  unfold slice_function
  split_ifs
  · have h := (Int.mod_modEq (T + a % S.P) S.P).sub_right (a % S.P)
    simp only [add_sub_cancel_right] at h
    exact h
  · have h := (Int.mod_modEq (a % S.P - T) S.P).sub_left (a % S.P)
    simp only [sub_sub_cancel] at h
    exact h

theorem div_mul_add_mod_eq {P q r : ℤ} (hP : 0 < P) (h0 : 0 ≤ r) (h1 : r < P) : (P * q + r) / P = q := by
  rw [add_comm, Int.add_mul_ediv_left _ _ hP.ne', Int.ediv_eq_zero_of_lt h0 h1, zero_add]

theorem quotient_invariance_under_remainder (j : ℕ) (a T : ℤ) : (a + prop_to_sign j * slice_function S.P j a T) / S.P = a / S.P := by
  have hP : (0 : ℤ) < S.P := by exact_mod_cast S_P_pos S
  have ha := Int.emod_def a S.P
  unfold slice_function prop_to_sign
  split_ifs with hj
  · rw [hj.neg_one_pow, one_mul]
    have e : a + ((T + a % S.P) % S.P - a % S.P) = S.P * (a / S.P) + (T + a % S.P) % S.P := by
      linarith
    rw [e, div_mul_add_mod_eq hP (Int.emod_nonneg _ hP.ne') (Int.emod_lt_of_pos _ hP)]
  · rw [(Nat.not_even_iff_odd.1 hj).neg_one_pow]
    have e : a + -1 * (a % S.P - (a % S.P - T) % S.P) = S.P * (a / S.P) + (a % S.P - T) % S.P := by
      linarith
    rw [e, div_mul_add_mod_eq hP (Int.emod_nonneg _ hP.ne') (Int.emod_lt_of_pos _ hP)]

theorem remainder_bounded_by_p (j : ℕ) (a T : ℤ) : |slice_function S.P j a T| < S.P := by
  have hP : (0 : ℤ) < S.P := by exact_mod_cast S_P_pos S
  unfold slice_function
  rw [abs_lt]
  split_ifs
  · have h1 := Int.emod_nonneg (T + a % S.P) hP.ne'
    have h2 := Int.emod_lt_of_pos (T + a % S.P) hP
    have h3 := Int.emod_nonneg a hP.ne'
    have h4 := Int.emod_lt_of_pos a hP
    constructor <;> linarith
  · have h1 := Int.emod_nonneg (a % S.P - T) hP.ne'
    have h2 := Int.emod_lt_of_pos (a % S.P - T) hP
    have h3 := Int.emod_nonneg a hP.ne'
    have h4 := Int.emod_lt_of_pos a hP
    constructor <;> linarith

variable {S} {D : Type} [Fintype D] [DecidableEq D] (L : local_data_modular_frame_parameters S D)

theorem l_t_bounded_by_omega (j : ℕ) (ω : product_finite_type) (c : D) : |L.T j ω c| ≤ S.Ω := by
  have hP : (0 : ℤ) < S.P := by exact_mod_cast S_P_pos S
  have sym_implies : (1 : ℤ) ≤ S.Ω := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne S.Ω)
  induction j with
  | zero =>
    simp only [local_data_modular_frame_parameters.T]
    rw [abs_of_nonneg (Int.natCast_nonneg _)]
    exact_mod_cast (ZMod.val_lt (L.select_vector ω c)).le
  | succ j ih =>
    simp only [local_data_modular_frame_parameters.T]
    set t := slice_function S.P j (L.local_coefficient j ω c) (L.T j ω c)
    have hd : (S.P : ℤ) ∣ L.T j ω c - t := by
      refine Int.dvd_of_emod_eq_zero ?_
      rw [Int.sub_emod, mod_P_independent_of_a, sub_self, Int.zero_emod]
    obtain ⟨q, hq⟩ := hd
    rw [hq, Int.mul_ediv_cancel_left _ hP.ne']
    have ht : |t| < S.P := remainder_bounded_by_p S j (L.local_coefficient j ω c) (L.T j ω c)
    have h1 : |(S.P : ℤ) * q| ≤ S.Ω + S.P - 1 := by
      rw [← hq]
      have := abs_sub (L.T j ω c) t
      omega
    rw [abs_mul, abs_of_pos hP] at h1
    nlinarith [abs_nonneg q]

theorem delta_equals_remainder_of_x_prime (j : ℕ) (ω : product_finite_type) : reduce_mod_q S.P (L.X' j ω) = L.δ j ω := by
  have hdvd : S.P ∣ S.N j := ⟨S.scaled_N_def j, norm_recurrence S j⟩
  funext c
  simp only [reduce_mod_q, local_data_modular_frame_parameters.X', local_data_modular_frame_parameters.δ, local_data_modular_frame_parameters.X]
  rw [← ZMod.cast_eq_val, ZMod.cast_add hdvd, ZMod.cast_mul hdvd, ZMod.cast_natCast hdvd,
    ZMod.cast_intCast hdvd, ZMod.natCast_self, zero_mul, add_zero]

theorem h_measurable_wrt_va : measurable_wrt (fun ω (j : Fin S.r) => L.H j ω) (fun ω => (L.V ω, L.A ω)) := by
  intro ω ω' h
  simp only [Prod.mk.injEq] at h
  obtain ⟨hV, hA⟩ := h
  funext j c
  simp only [local_data_modular_frame_parameters.H, local_data_modular_frame_parameters.local_coefficient, hV, hA]

end spectral_character_approximation.modular_action_structure.modular_frame_parameters.submodule_matrix_relation
