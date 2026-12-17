module

public import Proofs.zeta_approximation_sieve
public import Proofs.zmod_sieve_equidistribution

@[expose] public section

open scoped NNReal

noncomputable section

namespace spectral_character_approximation.canonical_submodule_pair.enlarged_moduli_existence

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair

set_option maxHeartbeats 800000 in
theorem existence_of_enlarged_moduli_enlarged_moduli_existence {sc : sieve_parameter_context} {σ Pl h_pl_type : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    {e : root_continuity_and_factorization Pl h_pl_type σ} {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ} [∀ α, NeZero (e.rescale_modulus a q α)]
    (ha : e.parameter_constraints_modular_lift_approximations a q) (main_implication_one_holds_number_theoretic_transfer : a ≤ 2) {Hn lo U : ℝ} (term_odirzr : 1 ≤ Hn) (hT : 2 ≤ sc.T)
    (hq : ∀ α, Real.log (q α) + Real.log Hn + 50 * Real.log sc.T ≤ U)
    (Q' : σ → ℕ) [∀ α, NeZero (Q' α)] (hQ' : ∀ α, (e.rescale_modulus a q α : ℝ) * sc.T ^ 10 ≤ Q' α)
    (h_log_bounds : ∀ α, lo ≤ Real.log (Q' α) ∧ Real.log (Q' α) ≤ U - Real.log Hn - 20 * Real.log sc.T) :
    ∃ (Q₀ : σ → ℕ) (_ : ∀ α, NeZero (Q₀ α)) (_ : ∀ α, NeZero (e.rescale_modulus a Q₀ α)),
      e.parameter_constraints_modular_lift_approximations a Q₀ ∧ (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q₀ α) ∧
      (∀ α, lo ≤ Real.log (Q₀ α) ∧ Real.log (Q₀ α) ≤ U) ∧
      (∀ α, (Q' α : ℝ) * sc.T ^ 4 ≤ e.rescale_modulus a Q₀ α) ∧
      (∀ α, lo ≤ Real.log (e.rescale_modulus a Q₀ α) ∧ Real.log (e.rescale_modulus a Q₀ α) ≤ U) ∧
      ∀ π, Hn * sc.T ^ 4 * Q₀ (e.lo π) ≤ Q₀ (e.up π) := by
  classical
  have valuation_subring_integral : (0:ℝ) < sc.T := by linarith
  have ha0 : 0 < a := ha.1
  have h_one_le_a : (1:ℝ) ≤ a := by exact_mod_cast ha.1
  have a_le_two : (a:ℝ) ≤ 2 := by exact_mod_cast main_implication_one_holds_number_theoretic_transfer
  have h_hn_nonneg : (0:ℝ) < Hn := by linarith
  have hs : (0:ℝ) < sc.T ^ 10 := by positivity
  set u : ℝ := sc.T ^ 4 with hu
  have h_u_ge_sixteen : (16:ℝ) ≤ u := by
    have h : (2:ℝ) ^ 4 ≤ sc.T ^ 4 := by gcongr
    rw [hu]; norm_num at h; linarith
  have h_q_plus_one_bound : ∀ β, (1:ℝ) ≤ Q' β := fun β => by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (Q' β))
  have integral_valued_implies_bounded_denominator : ∀ β, (1:ℝ) ≤ q β := fun β => by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (q β))
  have hbound : ∀ β, (Q' β : ℝ) * Hn * u ^ 5 ≤ Real.exp U := by
    intro β
    have h := (h_log_bounds β).2
    have hQp : (0:ℝ) < Q' β := by linarith [h_q_plus_one_bound β]
    have hpos : (0:ℝ) < (Q' β : ℝ) * Hn * u ^ 5 := by positivity
    rw [← Real.exp_log hpos]
    apply Real.exp_le_exp.mpr
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, hu, Real.log_pow]
    push_cast
    linarith
  have key : ∀ X : ℝ, 0 ≤ X → X * Hn * u ^ 5 ≤ Real.exp U →
      8 * (X * u) ≤ Real.exp U ∧ 40 * (Hn * u ^ 2 * X) ≤ Real.exp U := by
    intro X hX h
    have h4 : (16:ℝ) ^ 4 ≤ u ^ 4 := by gcongr
    have h3 : (16:ℝ) ^ 3 ≤ u ^ 3 := by gcongr
    have eta_in_interval : 8 ≤ Hn * u ^ 4 := by nlinarith
    have hu3 : 40 ≤ u ^ 3 := by nlinarith
    have h_det_unit : 0 ≤ X * u := mul_nonneg hX (by linarith)
    have x_times_h_ne_zero : 0 ≤ Hn * u ^ 2 * X := mul_nonneg (by positivity) hX
    constructor
    · calc 8 * (X * u) = (X * u) * 8 := by ring
        _ ≤ (X * u) * (Hn * u ^ 4) := mul_le_mul_of_nonneg_left eta_in_interval h_det_unit
        _ = X * Hn * u ^ 5 := by ring
        _ ≤ _ := h
    · calc 40 * (Hn * u ^ 2 * X) = (Hn * u ^ 2 * X) * 40 := by ring
        _ ≤ (Hn * u ^ 2 * X) * u ^ 3 := mul_le_mul_of_nonneg_left hu3 x_times_h_ne_zero
        _ = X * Hn * u ^ 5 := by ring
        _ ≤ _ := h
  have h_exp_bound_20 : ∀ (x : ℕ) (β : σ), (Q' β : ℝ) ≤ x → (x : ℝ) ≤ Real.exp U →
      lo ≤ Real.log x ∧ Real.log x ≤ U := by
    intro x β h1 h2
    have hx : (0:ℝ) < x := lt_of_lt_of_le (by linarith [h_q_plus_one_bound β]) h1
    refine ⟨le_trans (h_log_bounds β).1 (Real.log_le_log (by linarith [h_q_plus_one_bound β]) h1), ?_⟩
    have := Real.log_le_log hx h2
    rwa [Real.log_exp] at this
  have at_up_equals_a_times_q : ∀ (r : σ → ℕ) (π : Pl), e.rescale_modulus a r (e.up π) = a * r (e.up π) := by
    intro r π; simp [root_continuity_and_factorization.rescale_modulus, root_continuity_and_factorization.up]
  have scaled_modulus_lower : ∀ (r : σ → ℕ) (π : Pl), e.rescale_modulus a r (e.lo π) = r (e.lo π) / a := by
    intro r π; simp [root_continuity_and_factorization.rescale_modulus, root_continuity_and_factorization.lo]
  have semiconj_map : ∀ (r : σ → ℕ) (j : h_pl_type), e.rescale_modulus a r (e (Sum.inr j)) = r (e (Sum.inr j)) := by
    intro r j; simp [root_continuity_and_factorization.rescale_modulus]
  obtain ⟨c, hc⟩ : ∃ c : σ → ℕ, ∀ β, c β = ⌈(Q' β : ℝ) * u⌉₊ := ⟨_, fun _ => rfl⟩
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : ∀ β, (Q' β : ℝ) * u ≤ c β := fun β => by rw [hc]; exact Nat.le_ceil _
  have hcu : ∀ β, (c β : ℝ) ≤ 2 * ((Q' β : ℝ) * u) := fun β => by
    have h1 : (1:ℝ) ≤ Q' β * u := by nlinarith [h_q_plus_one_bound β]
    have h2 := Nat.ceil_lt_add_one (show (0:ℝ) ≤ Q' β * u by linarith)
    rw [hc]; linarith
  obtain ⟨d, hd⟩ : ∃ d : Pl → ℕ, ∀ π, d π = ⌈Hn * u * ((a * c (e.lo π) : ℕ) : ℝ)⌉₊ :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨Q₀, prod_monic⟩ : ∃ Q₀ : σ → ℕ, ∀ α, Q₀ α = Sum.elim
      (fun p : Pl × Fin 2 => if p.2 = 0 then c α + d p.1 else a * c α) (fun _ => c α) (e.symm α) :=
    ⟨_, fun _ => rfl⟩
  have log_q_upper_bound_2 : ∀ π, Q₀ (e.up π) = c (e.up π) + d π := by
    intro π; rw [prod_monic]; simp [root_continuity_and_factorization.up]
  have hq_bound : ∀ π, Q₀ (e.lo π) = a * c (e.lo π) := by
    intro π; rw [prod_monic]; simp [root_continuity_and_factorization.lo]
  have h_idempotent_8 : ∀ j, Q₀ (e (Sum.inr j)) = c (e (Sum.inr j)) := by
    intro j; rw [prod_monic]; simp
  have cubic_diophantine_bound_for_helper_fn : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q₀ α ∧ (Q' α : ℝ) ≤ Q₀ α ∧ (Q₀ α : ℝ) ≤ Real.exp U ∧
      (Q' α : ℝ) * u ≤ e.rescale_modulus a Q₀ α ∧ (e.rescale_modulus a Q₀ α : ℝ) ≤ Real.exp U := by
    have bound_monotone_exponent : ∀ π, (q (e.up π) : ℝ) * sc.T ^ 10 ≤ Q₀ (e.up π) ∧ (Q' (e.up π) : ℝ) ≤ Q₀ (e.up π) ∧
        (Q₀ (e.up π) : ℝ) ≤ Real.exp U ∧ (Q' (e.up π) : ℝ) * u ≤ e.rescale_modulus a Q₀ (e.up π) ∧
        (e.rescale_modulus a Q₀ (e.up π) : ℝ) ≤ Real.exp U := by
      intro π
      have h := hQ' (e.up π)
      rw [at_up_equals_a_times_q] at h
      push_cast at h
      rw [at_up_equals_a_times_q, log_q_upper_bound_2]
      push_cast
      have q_rewrite := h_q_plus_one_bound (e.up π)
      have hQl := h_q_plus_one_bound (e.lo π)
      have obtain_result_6 := nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat (e.up π)
      have hcu_up_apply := hcu (e.up π)
      have cu_applied := hcu (e.lo π)
      have moller_character_formula : (0:ℝ) ≤ d π := Nat.cast_nonneg _
      have h_q_exists_3 : (q (e.up π) : ℝ) * sc.T ^ 10 ≤ Q' (e.up π) := by
        have : (q (e.up π) : ℝ) * sc.T ^ 10 ≤ a * q (e.up π) * sc.T ^ 10 := by
          have : (0:ℝ) ≤ q (e.up π) * sc.T ^ 10 := by positivity
          nlinarith
        linarith
      have q_le_q_mul_u : (Q' (e.up π) : ℝ) ≤ Q' (e.up π) * u := by nlinarith
      have hac : (a : ℝ) * c (e.lo π) ≤ 4 * ((Q' (e.lo π) : ℝ) * u) := by
        have : (0:ℝ) ≤ c (e.lo π) := Nat.cast_nonneg _
        nlinarith
      have h_moller_cond : (d π : ℝ) ≤ 5 * (Hn * u ^ 2 * Q' (e.lo π)) := by
        have h2 := Nat.ceil_lt_add_one
          (show (0:ℝ) ≤ Hn * u * ((a * c (e.lo π) : ℕ) : ℝ) by positivity)
        rw [← hd] at h2
        push_cast at h2
        have h3 : Hn * u * ((a : ℝ) * c (e.lo π)) ≤ Hn * u * (4 * ((Q' (e.lo π) : ℝ) * u)) :=
          mul_le_mul_of_nonneg_left hac (by positivity)
        have h4 : (1:ℝ) ≤ Hn * u ^ 2 * Q' (e.lo π) := by
          have : (1:ℝ) ≤ u ^ 2 := by nlinarith
          have : (1:ℝ) ≤ Hn * u ^ 2 := by nlinarith
          nlinarith
        nlinarith
      have ceiling_quotient_formula := (key _ (by linarith) (hbound (e.up π))).1
      have degree_formula_local_embedding_approximation := (key _ (by linarith) (hbound (e.lo π))).2
      have hsum : (c (e.up π) : ℝ) + d π ≤ Real.exp U / 2 := by nlinarith
      have sum_abs_nonneg : (0:ℝ) ≤ (c (e.up π) : ℝ) + d π := by positivity
      refine ⟨by linarith, by linarith, by linarith, ?_, ?_⟩
      · nlinarith
      · nlinarith
    have hlo : ∀ π, (q (e.lo π) : ℝ) * sc.T ^ 10 ≤ Q₀ (e.lo π) ∧ (Q' (e.lo π) : ℝ) ≤ Q₀ (e.lo π) ∧
        (Q₀ (e.lo π) : ℝ) ≤ Real.exp U ∧ (Q' (e.lo π) : ℝ) * u ≤ e.rescale_modulus a Q₀ (e.lo π) ∧
        (e.rescale_modulus a Q₀ (e.lo π) : ℝ) ≤ Real.exp U := by
      intro π
      obtain ⟨m, hm⟩ := ha.2 π
      have h := hQ' (e.lo π)
      rw [scaled_modulus_lower, hm, Nat.mul_div_cancel_left m ha0] at h
      rw [scaled_modulus_lower, hq_bound, Nat.mul_div_cancel_left _ ha0, hm]
      push_cast
      have hQl := h_q_plus_one_bound (e.lo π)
      have obtain_result_6 := nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat (e.lo π)
      have hcu_up_apply := hcu (e.lo π)
      have hc0 : (0:ℝ) ≤ c (e.lo π) := Nat.cast_nonneg _
      have q_le_q_mul_u : (Q' (e.lo π) : ℝ) ≤ Q' (e.lo π) * u := by nlinarith
      have ceiling_quotient_formula := (key _ (by linarith) (hbound (e.lo π))).1
      have hm0 : (0:ℝ) ≤ m * sc.T ^ 10 := by positivity
      have hac : (c (e.lo π) : ℝ) ≤ a * c (e.lo π) := by nlinarith
      refine ⟨?_, by linarith, by nlinarith, obtain_result_6, by linarith⟩
      have : (a : ℝ) * m * sc.T ^ 10 ≤ 2 * (m * sc.T ^ 10) := by nlinarith
      have : 2 * (Q' (e.lo π) : ℝ) ≤ Q' (e.lo π) * u := by nlinarith
      nlinarith
    have fiber_product_construction : ∀ j, (q (e (Sum.inr j)) : ℝ) * sc.T ^ 10 ≤ Q₀ (e (Sum.inr j)) ∧
        (Q' (e (Sum.inr j)) : ℝ) ≤ Q₀ (e (Sum.inr j)) ∧ (Q₀ (e (Sum.inr j)) : ℝ) ≤ Real.exp U ∧
        (Q' (e (Sum.inr j)) : ℝ) * u ≤ e.rescale_modulus a Q₀ (e (Sum.inr j)) ∧
        (e.rescale_modulus a Q₀ (e (Sum.inr j)) : ℝ) ≤ Real.exp U := by
      intro j
      have h := hQ' (e (Sum.inr j))
      rw [semiconj_map] at h
      rw [semiconj_map, h_idempotent_8]
      have hQl := h_q_plus_one_bound (e (Sum.inr j))
      have obtain_result_6 := nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat (e (Sum.inr j))
      have hcu_up_apply := hcu (e (Sum.inr j))
      have q_le_q_mul_u : (Q' (e (Sum.inr j)) : ℝ) ≤ Q' (e (Sum.inr j)) * u := by nlinarith
      have ceiling_quotient_formula := (key _ (by linarith) (hbound (e (Sum.inr j)))).1
      refine ⟨by linarith, by linarith, by linarith, obtain_result_6, by linarith⟩
    intro α
    obtain ⟨x, rfl⟩ := e.surjective α
    rcases x with ⟨π, i⟩ | j
    · obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
      · exact bound_monotone_exponent π
      · exact hlo π
    · exact fiber_product_construction j
  refine ⟨Q₀, fun α => ⟨?_⟩, fun α => ⟨?_⟩, ⟨ha.1, fun π => ?_⟩, fun α => (cubic_diophantine_bound_for_helper_fn α).1,
    fun α => h_exp_bound_20 _ α (cubic_diophantine_bound_for_helper_fn α).2.1 (cubic_diophantine_bound_for_helper_fn α).2.2.1, fun α => (cubic_diophantine_bound_for_helper_fn α).2.2.2.1,
    fun α => h_exp_bound_20 _ α (by nlinarith [(cubic_diophantine_bound_for_helper_fn α).2.2.2.1, h_q_plus_one_bound α]) (cubic_diophantine_bound_for_helper_fn α).2.2.2.2, fun π => ?_⟩
  · have h1 : (0:ℝ) < Q₀ α := lt_of_lt_of_le (mul_pos (by linarith [integral_valued_implies_bounded_denominator α]) hs) (cubic_diophantine_bound_for_helper_fn α).1
    exact Nat.pos_iff_ne_zero.mp (by exact_mod_cast h1)
  · have h1 : (0:ℝ) < e.rescale_modulus a Q₀ α :=
      lt_of_lt_of_le (mul_pos (by linarith [h_q_plus_one_bound α]) (by linarith)) (cubic_diophantine_bound_for_helper_fn α).2.2.2.1
    exact Nat.pos_iff_ne_zero.mp (by exact_mod_cast h1)
  · rw [hq_bound]; exact dvd_mul_right a _
  · rw [hq_bound, log_q_upper_bound_2, hd]
    have h1 := Nat.le_ceil (Hn * u * ((a * c (e.lo π) : ℕ) : ℝ))
    have h0 : (0:ℝ) ≤ c (e.up π) := Nat.cast_nonneg _
    push_cast at h1 ⊢
    linarith

end spectral_character_approximation.canonical_submodule_pair.enlarged_moduli_existence
