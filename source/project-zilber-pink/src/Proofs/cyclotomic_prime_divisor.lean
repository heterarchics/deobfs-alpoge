import Mathlib
import Proofs.hecke_character_lseries
import Proofs.hecke_frobenius_ideals

namespace invariant_function_structure

namespace artin_l_frobenius

open NumberField NumberField.InfinitePlace

noncomputable section


open Polynomial in
private lemma j_times_n_plus_one_lt_n_pow_j (N j : ℕ) (hN : 2 ≤ N) (hj : 5 ≤ j) : j * (N + 1) + 1 < N ^ j := by
  induction j, hj using Nat.le_induction with
  | base =>
    have h4 : 2 ^ 4 ≤ N ^ 4 := Nat.pow_le_pow_left hN 4
    have h5 : N ^ 5 = N ^ 4 * N := pow_succ N 4
    rw [h5]
    norm_num at h4
    nlinarith
  | succ i hi ih =>
    rw [pow_succ]
    have h1 : N ^ i * 2 ≤ N ^ i * N := Nat.mul_le_mul_left _ hN
    have h2 : N + 1 ≤ i * (N + 1) := Nat.le_mul_of_pos_left _ (by omega)
    nlinarith

open Polynomial in
private lemma cyclotomic_eval_lower_bound (N : ℝ) (n j : ℕ) (hN : 1 < N) (hj : j.Prime) (hjn : ¬ j ∣ n) :
    (N ^ j - 1) ^ n.totient ≤ eval N (cyclotomic (n * j) ℝ) * (N + 1) ^ n.totient := by
  have e := congrArg (eval N) (cyclotomic_expand_eq_cyclotomic_mul hj hjn ℝ)
  rw [expand_eval, eval_mul] at e
  have h_witness_35 : 1 < N ^ j := one_lt_pow₀ hN hj.ne_zero
  have h1 := sub_one_pow_totient_le_cyclotomic_eval h_witness_35 n
  have h2 := cyclotomic_eval_le_add_one_pow_totient hN n
  have h3 := cyclotomic_pos' (n * j) hN
  rw [e] at h1
  calc (N ^ j - 1) ^ n.totient ≤ eval N (cyclotomic (n * j) ℝ) * eval N (cyclotomic n ℝ) := h1
    _ ≤ eval N (cyclotomic (n * j) ℝ) * (N + 1) ^ n.totient :=
        mul_le_mul_of_nonneg_left h2 h3.le

open Polynomial in
private lemma cyclotomic_prime_divisor_properties (N k Q : ℕ) (hN : 0 < N) (hk : k ≠ 0) (hQ : Q.Prime) (h_top_le_preimage : Q ∣ k)
    (hdvd : (Q : ℤ) ∣ eval (N : ℤ) (cyclotomic k ℤ)) :
    (∀ R : ℕ, R.Prime → R ∣ k → R ≤ Q) ∧ Q ∣ N ^ (k / Q) - 1 := by
  have := Fact.mk hQ
  obtain ⟨e, m, h_witness_exists_2, final_assembly_result⟩ := Nat.exists_eq_pow_mul_and_not_dvd hk Q hQ.one_lt.ne'
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp at final_assembly_result
    exact hk final_assembly_result
  have : NeZero (m : ZMod Q) := ⟨by rwa [Ne, ZMod.natCast_eq_zero_iff]⟩
  have bounded_integral_power_and_root : (cyclotomic (Q ^ e * m) (ZMod Q)).IsRoot (N : ZMod Q) := by
    rw [← final_assembly_result, ← map_cyclotomic k (Int.castRingHom (ZMod Q)), IsRoot.def]
    have : (N : ZMod Q) = ((N : ℤ) : ZMod Q) := by push_cast; rfl
    rw [this, eval_intCast_map]
    simpa [ZMod.intCast_zmod_eq_zero_iff_dvd] using hdvd
  have hprim : IsPrimitiveRoot (N : ZMod Q) m :=
    (isRoot_cyclotomic_prime_pow_mul_iff_of_charP).mp bounded_integral_power_and_root
  have kernel_nonzero : (N : ZMod Q) ≠ 0 := hprim.ne_zero hm0
  have h_m_ne_zero_2 : m ∣ Q - 1 := hprim.eq_orderOf ▸ ZMod.orderOf_dvd_card_sub_one kernel_nonzero
  have he : e ≠ 0 := by
    rintro rfl
    rw [pow_zero, one_mul] at final_assembly_result
    exact h_witness_exists_2 (final_assembly_result ▸ h_top_le_preimage)
  have eval_homogeneous_division_equivalence : k / Q = Q ^ (e - 1) * m := by
    have : k = Q * (Q ^ (e - 1) * m) := by
      rw [final_assembly_result, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr he)]
    rw [this, Nat.mul_div_cancel_left _ hQ.pos]
  refine ⟨fun R hR h_intro_var_66 => ?_, ?_⟩
  · by_cases rational_submodule_ext : R = Q
    · exact rational_submodule_ext.le
    · rw [final_assembly_result] at h_intro_var_66
      rcases (Nat.Prime.dvd_mul hR).mp h_intro_var_66 with h | h
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hR hQ).mp (hR.dvd_of_dvd_pow h)) rational_submodule_ext
      · have h1 := Nat.le_of_dvd hm0.bot_lt h |>.trans
          (Nat.le_of_dvd (Nat.sub_pos_of_lt hQ.one_lt) h_m_ne_zero_2)
        omega
  · have house_pow_le_pow_house : (N : ZMod Q) ^ (k / Q) = 1 := by
      rw [eval_homogeneous_division_equivalence, pow_mul', hprim.pow_eq_one, one_pow]
    have h1 : 1 ≤ N ^ (k / Q) := Nat.one_le_pow _ _ hN
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub h1]
    push_cast
    rw [house_pow_le_pow_house, sub_self]

open Polynomial in
private lemma no_square_division_of_cyclotomic_eval (N k Q : ℕ) (hN : 2 ≤ N) (hQ : Q.Prime) (h_odd_q : Odd Q) (h_top_le_preimage : Q ∣ k)
    (hk : k ≠ 0) (hsub : Q ∣ N ^ (k / Q) - 1) (n_aux : ℕ)
    (hΦ : (n_aux : ℤ) = eval (N : ℤ) (cyclotomic k ℤ)) : ¬ Q ^ 2 ∣ n_aux := by
  have := Fact.mk hQ
  set d := k / Q with hd
  have hdk : d * Q = k := Nat.div_mul_cancel h_top_le_preimage
  have moller_character_formula : 0 < d := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hk) h_top_le_preimage) hQ.pos
  have hmem : d ∈ k.properDivisors := by
    rw [Nat.mem_properDivisors]
    exact ⟨Dvd.intro Q hdk, Nat.div_lt_self (Nat.pos_of_ne_zero hk) hQ.one_lt⟩
  have coefficients_realizable_as_mvpolynomials := eval_dvd (x := (N : ℤ)) (X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ hmem)
  simp only [eval_mul, eval_sub, eval_pow, eval_X, eval_one] at coefficients_realizable_as_mvpolynomials
  set x := N ^ d with hx
  have hx1 : 1 < x := Nat.one_lt_pow moller_character_formula.ne' (by omega)
  have logHeight_nat_bound : (x - 1) * n_aux ∣ x ^ Q - 1 := by
    have hk' : (N : ℤ) ^ k = ((x : ℕ) : ℤ) ^ Q := by rw [hx, ← hdk]; push_cast; rw [pow_mul]
    have hxQ : 1 ≤ x ^ Q := Nat.one_le_pow _ _ (by omega)
    rw [← Int.natCast_dvd_natCast]
    rw [Nat.cast_mul, Nat.cast_sub hx1.le, Nat.cast_sub hxQ, hΦ]
    push_cast
    rw [hk'] at coefficients_realizable_as_mvpolynomials
    have : ((N : ℤ) ^ d) = (x : ℤ) := by rw [hx]; push_cast; rfl
    rw [this] at coefficients_realizable_as_mvpolynomials
    exact coefficients_realizable_as_mvpolynomials
  have hnx : ¬ Q ∣ x := by
    intro h
    have := Nat.dvd_sub h hsub
    rw [show x - (x - 1) = 1 by omega] at this
    exact hQ.one_lt.ne' (Nat.dvd_one.mp this)
  have h_l_t_pe_l_bound := padicValNat.pow_sub_pow (p := Q) (x := x) (y := 1) h_odd_q hx1 hsub hnx hQ.ne_zero
  rw [one_pow, padicValNat_self] at h_l_t_pe_l_bound
  intro hsq
  have boolean_component_weight := pow_padicValNat_dvd (p := Q) (n := x - 1)
  have h3 : Q ^ (padicValNat Q (x - 1) + 2) ∣ x ^ Q - 1 := by
    rw [pow_add]
    exact (mul_dvd_mul boolean_component_weight hsq).trans logHeight_nat_bound
  have kernel_nonzero : x ^ Q - 1 ≠ 0 := by
    have : x ≤ x ^ Q := Nat.le_self_pow hQ.ne_zero x
    omega
  rw [padicValNat_dvd_iff_le kernel_nonzero, h_l_t_pe_l_bound] at h3
  omega

theorem exists_prime_divisor_of_cyclotomic_not_dividing_index {N n j : ℕ} (hN : 2 ≤ N) (hn : 0 < n) (hj : j.Prime)
    (h_j_lower_bound : 8 ≤ j) (hjn : n < j) :
    ∃ Q : ℕ, Q.Prime ∧ (Q : ℤ) ∣ (Polynomial.cyclotomic (n * j) ℤ).eval (N : ℤ) ∧ ¬ Q ∣ n * j := by
  classical
  have hk : n * j ≠ 0 := Nat.mul_ne_zero hn.ne' hj.ne_zero
  have h_j1_le_n : ¬ j ∣ n := Nat.not_dvd_of_pos_of_lt hn hjn
  set Φ : ℤ := (Polynomial.cyclotomic (n * j) ℤ).eval (N : ℤ) with mobius_periodicity_diff
  have h_card_le_n_2 : (Polynomial.cyclotomic (n * j) ℝ).eval (N : ℝ) = (Φ : ℝ) := by
    rw [← Polynomial.map_cyclotomic (n * j) (Int.castRingHom ℝ)]
    have : (N : ℝ) = ((N : ℤ) : ℝ) := by push_cast; rfl
    rw [this, Polynomial.eval_intCast_map]
    rfl
  have h_reduction_bound : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have diag_conjugator_low_eigenvalue := cyclotomic_eval_lower_bound (N : ℝ) n j h_reduction_bound hj h_j1_le_n
  rw [h_card_le_n_2] at diag_conjugator_low_eigenvalue
  have hb := j_times_n_plus_one_lt_n_pow_j N j hN (by omega)
  have h_ceil_bound_4 : (j : ℝ) * ((N : ℝ) + 1) < (N : ℝ) ^ j - 1 := by
    have : ((j * (N + 1) + 1 : ℕ) : ℝ) < ((N ^ j : ℕ) : ℝ) := by exact_mod_cast hb
    push_cast at this
    linarith
  have ht : 0 < n.totient := Nat.totient_pos.mpr hn
  obtain ⟨s, hs⟩ : ∃ s, n.totient = s + 1 := ⟨n.totient - 1, by omega⟩
  have hc : (0 : ℝ) < (N : ℝ) + 1 := by linarith
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hca : (N : ℝ) + 1 ≤ (N : ℝ) ^ j - 1 := by
    have : (1 : ℝ) ≤ j := by exact_mod_cast hj.one_lt.le
    nlinarith
  have v_le_bound_expr : (j : ℝ) * ((N : ℝ) + 1) ^ n.totient < ((N : ℝ) ^ j - 1) ^ n.totient := by
    rw [hs, pow_succ, pow_succ]
    have h1 : ((N : ℝ) + 1) ^ s ≤ ((N : ℝ) ^ j - 1) ^ s := pow_le_pow_left₀ hc.le hca s
    have h2 : (0 : ℝ) < ((N : ℝ) + 1) ^ s := pow_pos hc s
    calc (j : ℝ) * (((N : ℝ) + 1) ^ s * ((N : ℝ) + 1))
        = ((N : ℝ) + 1) ^ s * ((j : ℝ) * ((N : ℝ) + 1)) := by ring
      _ < ((N : ℝ) + 1) ^ s * ((N : ℝ) ^ j - 1) := mul_lt_mul_of_pos_left h_ceil_bound_4 h2
      _ ≤ ((N : ℝ) ^ j - 1) ^ s * ((N : ℝ) ^ j - 1) :=
          mul_le_mul_of_nonneg_right h1 (by linarith)
  have h_j_lt_phi : (j : ℝ) < Φ := by
    have h3 : (j : ℝ) * ((N : ℝ) + 1) ^ n.totient < (Φ : ℝ) * ((N : ℝ) + 1) ^ n.totient :=
      lt_of_lt_of_le v_le_bound_expr diag_conjugator_low_eigenvalue
    exact lt_of_mul_lt_mul_right h3 (pow_pos hc _).le
  have h_eps_bound_2 : (j : ℤ) < Φ := by exact_mod_cast h_j_lt_phi
  have phi_nonneg : 0 ≤ Φ := by have : (0 : ℤ) ≤ j := Nat.cast_nonneg j; linarith
  set n_aux : ℕ := Φ.toNat with h_nat_def
  have h_phi_in_subalg : (n_aux : ℤ) = Φ := Int.toNat_of_nonneg phi_nonneg
  have h_j_lt : j < n_aux := by have := h_eps_bound_2; rw [← h_phi_in_subalg] at this; exact_mod_cast this
  by_contra hcon
  push Not at hcon
  have cubic_diophantine_bound_for_helper_fn : ∀ Q : ℕ, Q.Prime → Q ∣ n_aux → Q = j := by
    intro Q hQ hq_exists
    have q_divides_phi : (Q : ℤ) ∣ Φ := by rw [← h_phi_in_subalg]; exact_mod_cast hq_exists
    have h_top_le_preimage := hcon Q hQ q_divides_phi
    have hmax := (cyclotomic_prime_divisor_properties N (n * j) Q (by omega) hk hQ h_top_le_preimage q_divides_phi).1 j hj (dvd_mul_left j n)
    rcases (Nat.Prime.dvd_mul hQ).mp h_top_le_preimage with h | h
    · have := Nat.le_of_dvd hn h
      omega
    · exact (Nat.prime_dvd_prime_iff_eq hQ hj).mp h
  have val_ne_one : n_aux ≠ 1 := by omega
  have h_j_def : j ∣ n_aux := by
    have := cubic_diophantine_bound_for_helper_fn _ (Nat.minFac_prime val_ne_one) (Nat.minFac_dvd n_aux)
    rw [← this]
    exact Nat.minFac_dvd n_aux
  have j_dives_phi : (j : ℤ) ∣ Φ := by rw [← h_phi_in_subalg]; exact_mod_cast h_j_def
  have hsub := (cyclotomic_prime_divisor_properties N (n * j) j (by omega) hk hj (dvd_mul_left j n) j_dives_phi).2
  have hodd : Odd j := hj.odd_of_ne_two (by omega)
  have analytic_at_squared_norm := no_square_division_of_cyclotomic_eval N (n * j) j hN hj hodd (dvd_mul_left j n) hk hsub n_aux h_phi_in_subalg
  have house_pow_le_pow_house := Nat.eq_prime_pow_of_unique_prime_dvd (by omega : n_aux ≠ 0)
    (fun {d} hd h => cubic_diophantine_bound_for_helper_fn d hd h)
  set L := n_aux.primeFactorsList.length
  by_cases hL : 2 ≤ L
  · exact analytic_at_squared_norm (house_pow_le_pow_house ▸ pow_dvd_pow j hL)
  · have : n_aux ≤ j ^ 1 := by
      rw [house_pow_le_pow_house]
      exact Nat.pow_le_pow_right hj.pos (by omega)
    rw [pow_one] at this
    omega

end

end artin_l_frobenius

end invariant_function_structure
