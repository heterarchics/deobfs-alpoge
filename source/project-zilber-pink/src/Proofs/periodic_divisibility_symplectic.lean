import Proofs.gauss_sum_multiplicativity_2

set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds.symplectic_congruence_valuation
open Matrix Complex matrix_quadratic_form_bounds.poly_q
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
open matrix_quadratic_form_bounds.number_theoretic_transfer Filter Topology
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (bounded_coefficient_condition_bounded_growth_radical)

theorem exp_addition_formula (a b : ℂ) : ex (a + b) = ex a * ex b := by rw [ex, ex, ex, mul_add, exp_add]
theorem exp_of_zero {x : ℚ} (h : ex x = 1) : ∃ n : ℤ, x = n := by
  obtain ⟨n, hn⟩ := exp_eq_one_iff.1 h
  rw [mul_comm] at hn
  exact ⟨n, by exact_mod_cast mul_right_cancel₀ two_pi_I_ne_zero hn⟩
theorem periodicity_implies_integer {f : ℂ → ℂ} {ρ w : ℚ} {T : ℕ} (h : exponential_growth_rate f ρ) (e : ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, f u = ex w * f (u + T)) :
    ∃ n : ℤ, ρ * T + w = n := by
  obtain ⟨c, c0, hc⟩ := h
  have : (comap im atTop).NeBot := atTop_neBot.comap_of_surj im_surjective
  have t : Tendsto (fun u : ℂ => u + T) (comap im atTop) (comap im atTop) :=
    tendsto_comap_iff.2 (tendsto_comap.congr fun u => by simp)
  have := tendsto_nhds_unique (((hc.comp t).const_mul (ex (ρ * T + w : ℚ))).congr' (by
    filter_upwards [tendsto_comap.eventually (eventually_gt_atTop (0 : ℝ))] with u hu
    have a := complex_exp_ne_zero_torus_fourier_theta_series (ρ * u)
    have b := complex_exp_ne_zero_torus_fourier_theta_series (ρ * T)
    rw [e u hu, Function.comp, mul_add]
    push_cast
    rw [exp_addition_formula, exp_addition_formula]
    field_simp)) hc
  exact exp_of_zero ((mul_eq_right₀ c0).1 this)
theorem prime_divisibility_matrix {l : ℕ} (lp : l.Prime) (choice_q_H_pi_bound : ¬ l ∣ 2) {X : matrix_over g ℤ} (s : p_adic_valuation_bound_spectral_decomposition_core l (Xᵀ * J (Fin g) ℤ + J (Fin g) ℤ * X))
    (h : ∀ a, (l : ℤ) ∣ closure_transfer_across_spans (X *ᵥ a) a) : p_adic_valuation_bound_spectral_decomposition_core l X := by
  have swap_flag : ∀ a b, (l : ℤ) ∣ closure_transfer_across_spans (X *ᵥ a) b - closure_transfer_across_spans (X *ᵥ b) a := fun a b => by
    have : closure_transfer_across_spans (X *ᵥ a) b - closure_transfer_across_spans (X *ᵥ b) a = a ⬝ᵥ (Xᵀ * J (Fin g) ℤ + J (Fin g) ℤ * X) *ᵥ b := by
      rw [valuation_gauss_sum_transcendence.symplectic_form_antisymmetry a, sub_neg_eq_add, closure_transfer_across_spans, closure_transfer_across_spans, add_mulVec, dotProduct_add, ← mulVec_mulVec, ← mulVec_mulVec,
        dotProduct_mulVec a Xᵀ, vecMul_transpose]
    rw [this]
    exact Finset.dvd_sum (s := Finset.univ) fun i _ =>
      (Finset.dvd_sum (s := Finset.univ) fun j _ => (s i j).mul_right (b j)).mul_left (a i)
  intro i j
  have := valuation_gauss_sum_transcendence.divisibility_of_component_valuation_gauss_sum_transcendence (l := l) (d := X *ᵥ Pi.single j 1) (fun n => by
    have k := dvd_add (dvd_sub (dvd_sub (h (Pi.single j 1 + n)) (h n)) (h (Pi.single j 1))) (swap_flag (Pi.single j 1) n)
    rw [valuation_gauss_sum_transcendence.symplectic_form_antisymmetry, dvd_neg]
    refine ((Nat.prime_iff_prime_int.1 lp).dvd_or_dvd (a := 2) ?_).resolve_left fun e => choice_q_H_pi_bound (by exact_mod_cast e)
    convert k using 1
    simp only [mulVec_add, valuation_gauss_sum_transcendence.symplectic_form_add_left_valuation_gauss_sum_transcendence, valuation_gauss_sum_transcendence.symplectic_form_add_right_valuation_gauss_sum_transcendence]
    ring) i
  simpa using this

theorem periodic_coefficient_divisibility_from_ac_sys (ac : galois_height_theory) (sys : uniform_growth_bound) : periodic_coefficient_divisibility := by
  intro g M lv c₀ τ z R e l s₀ N s lp lt e0 hR main_result_step_three sq sk hu az diagonal_twist h
  obtain ⟨𝒯, ⟨M0, ⟨q, hq⟩, -⟩, -⟩ := lv.2.1
  have p_adic_prime_nonzero := lp.pos
  have iterated_schwartz_lemma_alg_closed : ¬ l ∣ M := fun e => by have := Nat.le_of_dvd M0 e; omega
  have choice_q_H_pi_bound : ¬ l ∣ 2 := fun e => iterated_schwartz_lemma_alg_closed (e.trans ⟨2 * q, by omega⟩)
  have scalar_mul_preserves_valuation := Nat.prime_iff_prime_int.1 lp
  obtain ⟨-, κ, hκ⟩ := ac g M lv c₀ R hR main_result_step_three
  obtain ⟨m, hm⟩ := periodicity_implies_integer (w := 0) az fun u a => by rw [(hu u a).2.2.2, ← Int.cast_zero, Rat.cast_intCast, exp_int_one, one_mul]
  obtain ⟨ν, hν⟩ : ∃ ν, R.1 = 1 + ν := ⟨R.1 - 1, by abel⟩
  rw [hν, add_sub_cancel_left] at sq sk ⊢
  have up : ∀ n : ℕ, ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, u + n ∈ bounded_coefficient_condition_bounded_growth_radical := fun n u a => by
    change 0 < (u + n).im
    rw [add_im, natCast_im, add_zero]; exact a
  have it : ∀ (n : ℕ) x, ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, pair_well_formed l c₀ (τ u) x =
      (ex (1 / (8 * M ^ 2)) ^ κ) ^ n * pair_well_formed l c₀ (τ (u + (n * e : ℕ))) (x + (n : ℤ) • ν *ᵥ x) := fun n x u a => by
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨bound_iterated, k_leq_R_bound, card_le_two_pow_T, -⟩ := hu _ (up (n * e) u a)
      rw [ih, ((hκ _ bound_iterated k_leq_R_bound).2.2 l p_adic_prime_nonzero).1, ← card_le_two_pow_T, ← mul_assoc, ← pow_succ, hν]
      congr 2
      · congr 1; push_cast; ring
      · rw [add_mulVec, one_mulVec, mulVec_add, mulVec_smul, mulVec_mulVec, sq, zero_mulVec]
        push_cast; module
  have integer_matrix_one : ex (1 / (8 * M ^ 2)) ^ (8 * M ^ 2) = 1 := by
    exact_mod_cast (primitive_root_exp_one_over_n (show 0 < 8 * M ^ 2 by positivity)).pow_eq_one
  refine ⟨-2 * m, prime_divisibility_matrix lp choice_q_H_pi_bound (fun i j => ?_) fun a => ?_⟩
  · rw [show (s • ν - (-2 * m) • N)ᵀ * J (Fin g) ℤ + J (Fin g) ℤ * (s • ν - (-2 * m) • N) =
      s • (νᵀ * J (Fin g) ℤ + J (Fin g) ℤ * ν) + (2 * m) • (Nᵀ * J (Fin g) ℤ + J (Fin g) ℤ * N) by
        simp only [transpose_sub, transpose_smul, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm]; module,
      show νᵀ * J (Fin g) ℤ + J (Fin g) ℤ * ν = 0 from sk, smul_zero, zero_add]
    exact (diagonal_twist i j).mul_left _
  obtain ⟨η, D, k, ρ, zero_pos_def, exp_growth_rate, e1, b, t, ht, e2⟩ := h a
  generalize hx : (4 : ℤ) • a + (2 * l : ℤ) • η = x at exp_growth_rate
  have l1 : (l : ℂ) ≠ 0 := by exact_mod_cast p_adic_prime_nonzero.ne'
  obtain ⟨c, hc⟩ := periodicity_implies_integer (w := (4 * q ^ 2 * closure_transfer_across_spans (ν *ᵥ x) x : ℤ) / l) (T := 8 * M ^ 2 * l * e) exp_growth_rate fun u a => by
    obtain ⟨bound_iterated, k_leq_R_bound, -⟩ := hu _ (up (8 * M ^ 2 * l * e) u a)
    rw [it (8 * M ^ 2 * l) x u a, pow_right_comm, pow_mul, integer_matrix_one, one_pow, one_pow, one_mul,
      show ((8 * M ^ 2 * l : ℕ) : ℤ) • ν *ᵥ x = (4 * (2 * l) : ℤ) • ((M : ℤ) ^ 2) • ν *ᵥ x by push_cast; module,
      valuation_gauss_sum_transcendence.u_shift_by_smul (gauss_sum_multiplicative_property sys p_adic_prime_nonzero bound_iterated k_leq_R_bound).1, valuation_gauss_sum_transcendence.symplectic_form_smul_left_valuation_gauss_sum_transcendence, complex_exponential_at_rational]
    congr 2
    rw [hq]; push_cast; field_simp; ring
  have g_inverse_lipschitz : 8 * M ^ 2 * m * l ^ 2 * k = D * (l * c - 4 * q ^ 2 * closure_transfer_across_spans (ν *ᵥ x) x) := by
    have l1 : (l : ℚ) ≠ 0 := by positivity
    field_simp at hc
    rw [← Int.cast_inj (α := ℚ)]
    push_cast at hc ⊢
    linear_combination D * hc - 8 * M ^ 2 * l ^ 2 * e * e1 - 8 * M ^ 2 * l ^ 2 * k * hm
  have eventually_property_c_at_top : t * s * (l * c - 4 * q ^ 2 * closure_transfer_across_spans (ν *ᵥ x) x) = 8 * M ^ 2 * m * (t * closure_transfer_across_spans (N *ᵥ a) a + l * b) :=
    mul_left_cancel₀ (show (D : ℤ) ≠ 0 by positivity) (by linear_combination 8 * M ^ 2 * m * e2 - t * s * g_inverse_lipschitz)
  have bounded_height_and_index_main_implication : (l : ℤ) ∣ t * ((2 * M) ^ 2 * closure_transfer_across_spans ((s • ν - (-2 * m) • N) *ᵥ a) a) := by
    refine ⟨t * s * c - 8 * M ^ 2 * m * b - t * s * 4 * q ^ 2 *
      (8 * closure_transfer_across_spans (ν *ᵥ a) η + 8 * closure_transfer_across_spans (ν *ᵥ η) a + 4 * l * closure_transfer_across_spans (ν *ᵥ η) η), ?_⟩
    rw [← hx] at eventually_property_c_at_top
    simp only [sub_mulVec, smul_mulVec, mulVec_add, mulVec_smul, valuation_gauss_sum_transcendence.symplectic_form_add_left_valuation_gauss_sum_transcendence, valuation_gauss_sum_transcendence.symplectic_form_add_right_valuation_gauss_sum_transcendence, valuation_gauss_sum_transcendence.symplectic_form_smul_left_valuation_gauss_sum_transcendence, valuation_gauss_sum_transcendence.symplectic_form_smul_right_valuation_gauss_sum_transcendence,
      valuation_gauss_sum_transcendence.symplectic_form_sub_left, hq] at eventually_property_c_at_top ⊢
    push_cast at eventually_property_c_at_top ⊢
    linear_combination -eventually_property_c_at_top
  exact (scalar_mul_preserves_valuation.dvd_or_dvd ((scalar_mul_preserves_valuation.dvd_or_dvd bounded_height_and_index_main_implication).resolve_left ht)).resolve_left fun d =>
    lp.not_dvd_mul choice_q_H_pi_bound iterated_schwartz_lemma_alg_closed (by exact_mod_cast scalar_mul_preserves_valuation.dvd_of_dvd_pow d)

end matrix_quadratic_form_bounds.symplectic_congruence_valuation
