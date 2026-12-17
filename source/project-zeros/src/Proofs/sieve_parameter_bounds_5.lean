module
public import Proofs.galois_prime_enumeration

@[expose] public section

open scoped BigOperators
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation.sieve_parameter_bounds
open additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem field_sieve_parameter_bounds {w : main_construction_data_additive_combinatorics_sieve L} {c c' pi_form_sum cH m : ℕ} {q₀ : Nat.Primes} (P : field_construction_data_field_galois_approximation_2 w c c' pi_form_sum cH m q₀)
    (hc : 1 ≤ c) :
    1 ≤ ((q₀ : ℝ) * (m : ℝ) ^ 2) ^ 2 ∧ 4 * ((q₀ : ℝ) * (m : ℝ) ^ 2) ^ 2 ≤ P.sc.T ∧
      ((q₀ : ℝ) * (m : ℝ) ^ 2) ^ 2 ≤ P.sc.T ∧ Real.log (((q₀ : ℝ) * (m : ℝ) ^ 2) ^ 2) ≤ P.ℓ ∧
      ((q₀ : ℕ) : ℝ) ≤ ((q₀ : ℝ) * (m : ℝ) ^ 2) ^ 2 ∧ Real.exp (P.Lp * P.g.η) ≤ ((q₀ : ℕ) : ℝ) ∧
      (P.Lp : ℝ) * P.g.η ≤ P.ℓ ∧
      Real.exp (P.g.K * P.g.η) ≤ Real.exp (P.Lp * P.g.η) * Real.exp (P.Lp * P.g.η) ∧
      Real.exp (P.g.K * P.g.η) ≤ P.sc.T ∧ 4 * Real.log (m : ℝ) ≤ P.ℓ ∧ (m : ℝ) ≤ P.sc.T ∧
      (∀ n ≤ 2 * m, P.bounding_function_computation_height_and_lattice_definitions n ≤ P.rho_image_in_ball_2) ∧ 1 ≤ P.rho_image_in_ball_2 ∧
      (Fintype.card w.D : ℝ) * Real.log (P.rho_image_in_ball_2 : ℝ) ≤ P.sc.T ∧ 0 < P.N₀ ∧ P.N₀ ≤ P.rho_image_in_ball_2 ∧
      Real.log (P.N₀ : ℝ) ≤ m * P.ℓ ^ 2 ∧ P.g.η * m ≤ 1 ∧ (P.g.K : ℝ) * P.g.η ≤ 2 * P.ℓ ∧
      (Fintype.card w.D : ℝ) * (m * P.ℓ ^ 2) ≤ m * P.ℓ ^ 3 ∧ Real.log ((q₀ : ℕ) : ℝ) ≤ 2 * P.ℓ ∧
      0 ≤ w.supported_by_K_only ∧ 16 * (4 * (c : ℝ)) * (4 + 2 * Real.log m) / m ≤ 200 * c * P.ℓ / m := by
  have exponential_inverse_for_level_two : (2 : ℝ) ≤ m := P.ell_ge_two.trans P.ell_le_m
  have hm0 : (0 : ℝ) < m := by linarith only [exponential_inverse_for_level_two]
  have hη := P.g.h_eta_pos_4
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have integral_valued_implies_bounded_denominator : (1 : ℝ) ≤ ((q₀ : ℕ) : ℝ) := by exact_mod_cast q₀.2.one_lt.le
  have nonneg_l : (0 : ℝ) ≤ P.ℓ := by linarith [P.ell_ge_two]
  have finrank_pos_2 : 0 < Fintype.card w.D := by
    rw [← Module.finrank_eq_card_basis w.b]; exact Module.finrank_pos
  set ℓ := P.ℓ with hℓ
  set T := P.sc.T with hT
  set vr := Real.exp (P.Lp * P.g.η) with coord_i_le_k_sq
  set Z := ((q₀ : ℝ) * (m : ℝ) ^ 2) ^ 2 with one_point_weighted_sum_probabilistic_independence_bounds
  have valuation_subring_integral : 100 ≤ T := P.sc.sc_T_lower_bound
  have hqm : (q₀ : ℝ) ≤ (q₀ : ℝ) * (m : ℝ) ^ 2 := le_mul_of_one_le_right (by linarith) (by nlinarith only [exponential_inverse_for_level_two])
  have q_le_exp_z : (q₀ : ℝ) ≤ Z := hqm.trans (le_self_pow₀ (by linarith) (by norm_num))
  have jac_det_field : 1 ≤ Z := integral_valued_implies_bounded_denominator.trans q_le_exp_z
  have h_card_pow_le : (4 * Z) ^ Fintype.card w.D ≤ T := P.cardinality_bound_2
  have h_four_z_le_t : 4 * Z ≤ T := (le_self_pow₀ (by linarith) finrank_pos_2.ne').trans h_card_pow_le
  have hZT : Z ≤ T := by linarith only [h_four_z_le_t, jac_det_field]
  have h_log_abs_norm : Real.log T ≤ ℓ := P.log_T_bound
  have h_log_bound_166 : Real.log Z ≤ ℓ := (Real.log_le_log (by linarith) hZT).trans h_log_abs_norm
  have vr_bound : vr ≤ (q₀ : ℝ) := by
    have h := P.exp_upper_bound_4
    have : (q₀ : ℝ) * (1 - 1 / T) ≤ q₀ := by
      have : 0 ≤ 1 / T := by positivity
      nlinarith only [this, integral_valued_implies_bounded_denominator]
    linarith only [h, this]
  have hypothesis_ref : (P.Lp : ℝ) * P.g.η ≤ ℓ := by
    rw [← Real.log_exp ((P.Lp : ℝ) * P.g.η)]
    exact (Real.log_le_log (by positivity) (vr_bound.trans (q_le_exp_z.trans hZT))).trans h_log_abs_norm
  have h_exp_bound_29 : Real.exp (P.g.K * P.g.η) ≤ vr * vr := by
    rw [coord_i_le_k_sq, ← Real.exp_add]; apply Real.exp_le_exp.2
    have : (P.g.K : ℝ) ≤ 2 * P.Lp := by exact_mod_cast P.lower_monotone_in_level
    have := mul_le_mul_of_nonneg_right this hη.le
    linarith only [this]
  have h_q_sq_le_z : (q₀ : ℝ) * q₀ ≤ Z := by
    have : (q₀ : ℝ) * q₀ ≤ ((q₀ : ℝ) * (m : ℝ) ^ 2) * ((q₀ : ℝ) * (m : ℝ) ^ 2) :=
      mul_le_mul hqm hqm (by linarith) (by linarith)
    rw [one_point_weighted_sum_probabilistic_independence_bounds, sq]; exact this
  have opaque_proposition_trivial_proof : Real.exp (P.g.K * P.g.η) ≤ T := by
    have : vr * vr ≤ (q₀ : ℝ) * q₀ := mul_le_mul vr_bound vr_bound (by positivity) (by linarith)
    linarith only [h_exp_bound_29, this, h_q_sq_le_z, hZT]
  have m_pow_four_le_z : (m : ℝ) ^ 4 ≤ Z := by
    have e : (m : ℝ) ^ 2 ≤ (q₀ : ℝ) * (m : ℝ) ^ 2 := le_mul_of_one_le_left (by positivity) integral_valued_implies_bounded_denominator
    have : (m : ℝ) ^ 4 = ((m : ℝ) ^ 2) ^ 2 := by ring
    rw [this, one_point_weighted_sum_probabilistic_independence_bounds]; exact pow_le_pow_left₀ (by positivity) e 2
  have exp_inv_level_two : 4 * Real.log (m : ℝ) ≤ ℓ := by
    have := (Real.log_le_log (by positivity) m_pow_four_le_z).trans h_log_bound_166
    rwa [Real.log_pow, Nat.cast_ofNat] at this
  have h_applied_8 : (m : ℝ) ≤ T := by
    have : (m : ℝ) ≤ (m : ℝ) ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
    linarith only [this, m_pow_four_le_z, hZT]
  have h_quasi_compact : ∀ n ≤ 2 * m, P.bounding_function_computation_height_and_lattice_definitions n ≤ P.rho_image_in_ball_2 := by
    intro n hn
    rw [P.rho_image_in_ball, P.bounding_formula, P.bounding_formula]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (P.equiv_downward_closing n hn)))
  have h_module_conversion : 1 ≤ P.rho_image_in_ball_2 := by rw [P.rho_image_in_ball]; exact P.height_pos_2 _
  have card_log_rho_bound : (Fintype.card w.D : ℝ) * Real.log (P.rho_image_in_ball_2 : ℝ) ≤ T :=
    (mul_le_mul_of_nonneg_left P.log_bound_19 (by positivity)).trans P.card_mul_bound
  have h_norm_sq_pos : 0 < P.N₀ := by rw [P.n_zero_product]; exact Finset.prod_pos fun Q _ => Q.2.pos
  have hN1 : (1 : ℝ) ≤ P.N₀ := by exact_mod_cast h_norm_sq_pos
  have h_nonneg_le_poly : P.N₀ ≤ P.rho_image_in_ball_2 := by
    have h := P.height_pos_2 (2 * m)
    rw [P.rho_image_in_ball, P.bounding_formula]; rw [P.bounding_formula] at h
    exact Nat.le_of_dvd h ⟨w.m0 * 2 ^ P.e (2 * m) * P.v₁, by ring⟩
  have h_mem_cast : Real.log (P.N₀ : ℝ) ≤ m * ℓ ^ 2 :=
    (Real.log_le_log (by linarith only [hN1]) (by exact_mod_cast h_nonneg_le_poly)).trans P.log_bound_19
  have h_mem_adjoin : P.g.η * m ≤ 1 := by
    have := mul_le_mul_of_nonneg_right P.eta_upper_bound hm0.le
    rwa [inv_mul_cancel₀ hm0.ne'] at this
  have k_eta_bound_2 : (P.g.K : ℝ) * P.g.η ≤ 2 * ℓ := by
    have h : (P.g.K : ℝ) ≤ 2 * P.Lp := by exact_mod_cast P.lower_monotone_in_level
    have := mul_le_mul_of_nonneg_right h hη.le
    linarith only [this, hypothesis_ref]
  have obtain_decomp : (Fintype.card w.D : ℝ) * (m * ℓ ^ 2) ≤ m * ℓ ^ 3 := by
    have hdl : (Fintype.card w.D : ℝ) ≤ ℓ := w.entropy_admissible.norm_le_total_norm.trans P.bound_le_S
    calc (Fintype.card w.D : ℝ) * (m * ℓ ^ 2) ≤ ℓ * (m * ℓ ^ 2) :=
          mul_le_mul_of_nonneg_right hdl (by positivity)
      _ = m * ℓ ^ 3 := by ring
  have hlq : Real.log ((q₀ : ℕ) : ℝ) ≤ 2 * ℓ := by
    have := (Real.log_le_log (by linarith only [integral_valued_implies_bounded_denominator]) P.q_le_two_x).trans h_log_abs_norm
    linarith only [this, nonneg_l]
  have spec_map_comp_eq : 0 ≤ w.supported_by_K_only := by have := w.entropy_admissible.hundred; linarith only [this]
  have hY : 16 * (4 * (c : ℝ)) * (4 + 2 * Real.log m) / m ≤ 200 * c * ℓ / m := by
    apply div_le_div_of_nonneg_right _ hm0.le
    have h : 4 + 2 * Real.log m ≤ 3 * ℓ := by linarith only [exp_inv_level_two, P.ell_ge_two]
    have := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 64 * c)
    nlinarith only [this, hc1, nonneg_l]
  exact ⟨jac_det_field, h_four_z_le_t, hZT, h_log_bound_166, q_le_exp_z, vr_bound, hypothesis_ref, h_exp_bound_29, opaque_proposition_trivial_proof, exp_inv_level_two, h_applied_8, h_quasi_compact, h_module_conversion, card_log_rho_bound, h_norm_sq_pos, h_nonneg_le_poly, h_mem_cast,
    h_mem_adjoin, k_eta_bound_2, obtain_decomp, hlq, spec_map_comp_eq, hY⟩

theorem sieve_level_relations_and_log_bounds {w : main_construction_data_additive_combinatorics_sieve L} {c c' pi_form_sum cH m : ℕ} {q₀ : Nat.Primes} (P : field_construction_data_field_galois_approximation_2 w c c' pi_form_sum cH m q₀)
    (hc : 1 ≤ c) :
    (∀ n ≤ 2 * m, P.rho_image_in_ball_2 = P.bounding_function_computation_height_and_lattice_definitions n * 2 ^ (P.e (2 * m) - P.e n)) ∧
      (∀ n ≤ 2 * m, Real.log (P.bounding_function_computation_height_and_lattice_definitions n : ℝ) ≤ Real.log (P.N₀ : ℝ) +
        ((n : ℝ) + 1) * Real.log ((q₀ : ℕ) : ℝ) / (Fintype.card w.D : ℝ) + (2 * (pi_form_sum : ℝ) + 3) * P.ℓ) ∧
      (∀ n ≤ 2 * m, 0 ≤ Real.log (P.bounding_function_computation_height_and_lattice_definitions n : ℝ) ∧ Real.log (P.bounding_function_computation_height_and_lattice_definitions n : ℝ) ≤ Real.log (P.rho_image_in_ball_2 : ℝ)) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h_quasi_compact, -, -, h_norm_sq_pos, -⟩ := field_sieve_parameter_bounds P hc
  refine ⟨fun n hn => ?_, fun n hn => ?_, fun n hn => ⟨Real.log_nonneg (by exact_mod_cast P.height_pos_2 n),
    Real.log_le_log (by exact_mod_cast P.height_pos_2 n) (by exact_mod_cast h_quasi_compact n hn)⟩⟩
  · rw [P.rho_image_in_ball, P.bounding_formula, P.bounding_formula]
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (P.equiv_downward_closing _ hn)
    rw [ht, Nat.add_sub_cancel_left, pow_add]; ring
  · have hN1 : (1 : ℝ) ≤ P.N₀ := by exact_mod_cast h_norm_sq_pos
    have h := P.height_pos_2 n
    rw [P.bounding_formula] at h
    have h_q_ne_zero_2 : 0 < w.m0 := Nat.pos_of_ne_zero fun h0 => by simp [h0] at h
    have h_map_ne_zero_4 : 0 < P.v₁ := Nat.pos_of_ne_zero fun h0 => by simp [h0] at h
    have h_max_eq_sup : 0 < (w.m0 : ℝ) * 2 ^ P.e n * P.v₁ :=
      mul_pos (mul_pos (by exact_mod_cast h_q_ne_zero_2) (by positivity)) (by exact_mod_cast h_map_ne_zero_4)
    rw [P.bounding_formula]; push_cast
    rw [show (w.m0 : ℝ) * P.N₀ * 2 ^ P.e n * P.v₁ = P.N₀ * (w.m0 * 2 ^ P.e n * P.v₁) by ring,
      Real.log_mul (ne_of_gt (by linarith only [hN1])) h_max_eq_sup.ne']
    have := P.h_approx_bound_6 _ hn
    linarith only [this]

end additive_combinatorics_sieve.Field.field_galois_approximation.sieve_parameter_bounds
