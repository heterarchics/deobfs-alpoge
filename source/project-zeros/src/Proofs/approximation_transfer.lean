module

public import Proofs.lwe_rounding_error
public import Proofs.empty_placeholder
public import Proofs.shear_matrix_equidistribution
public import Proofs.zmod_equidistribution
public import Proofs.equidistribution_height_bound
public import Proofs.independence_measure_action
public import Proofs.free_lattice_independence
public import Proofs.crt_and_log_bounds
public import Proofs.crt_approximation_surjection
public import Proofs.crt_sieve_counting_bounds
public import Proofs.zmod_product_counting_2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.zmod_equidistribution_main

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
  [∀ α, NeZero (q α)] {p : σ → ℕ → ℝ → ℝ≥0} {lo U δ : ℝ}

private theorem chinese_remainder_bijectivity_zmod_equidistribution_main {Q₀ q' : σ → ℕ} (d : ∀ α, ZMod (q' α)) :
    Function.Bijective fun a : (∀ α, ZMod (Q₀ α)) => zmod_shift_add a d := by
  have e : (fun a : (∀ α, ZMod (Q₀ α)) => zmod_shift_add a d) =
      ⇑(Equiv.addRight (fun α => ((d α).val : ZMod (Q₀ α)))) := by
    funext a; rfl
  rw [e]; exact Equiv.bijective _


private theorem approximation_transfer_inequality (hT : sieve_condition sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    {q' : σ → ℕ} [∀ α, NeZero (q' α)] (hq : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α)
    (y : approximation_data_field_sieve_construction w (∀ α, ZMod (q α))) {Q₀ Q : σ → ℕ} [∀ α, NeZero (Q₀ α)] [∀ α, NeZero (Q α)]
    (prod_monic : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q₀ α) (hQ : ∀ α, (Q α : ℝ) * sc.T ^ 4 ≤ Q₀ α)
    (h_cov_2 : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ Q α) (h_log_bound : ∀ α, Real.log (Q₀ α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (J₀ : ∀ α, w.field_sieve_data sc (Q₀ α) (p α)) (J : ∀ α, w.field_sieve_data sc (Q α) (p α))
    (h₀ : Le zmod_shift_add (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J₀ α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) y (δ * √(Fintype.card σ))) :
    Le zmod_shift_add (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (injective_reindex 1 q' y)
      ((δ + sieve_decay_power sc 1) * √(Fintype.card σ)) := by
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have iterated_tower_bounds_2 : (4 : ℝ) ≤ sc.T ^ 10 :=
    le_trans (le_trans (le_trans (by norm_num : (4 : ℝ) ≤ 10 ^ 1)
      (pow_le_pow_right₀ (by norm_num) (by norm_num : 1 ≤ 5000))) hT.1) (le_self_pow₀ analytic_approx (by norm_num))
  have omega1_relation : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
  have tau_nonneg_2 : (0 : ℝ) ≤ (sc.T ^ 10)⁻¹ := by positivity
  have h_inv_t_pow_le : (sc.T ^ 10)⁻¹ ≤ 1 / 4 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) iterated_tower_bounds_2
  have h_mem_3 : ∀ α, (q α : ℝ) ≤ (sc.T ^ 10)⁻¹ * Q₀ α := fun α => by
    rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]; exact prod_monic α
  have root_le_t : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
      _ = sc.T := Real.rpow_one _
  have pos_power_term : ∀ α, (0 : ℝ) < q α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
  have q0_pos : ∀ α, (0 : ℝ) < Q₀ α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q₀ α))
  have h_q_exists_3 : ∀ α, Real.log (q α) ≤ sc.T := fun α => by
    have h_q_times_t_pow_2 : (q α : ℝ) ≤ Q₀ α :=
      le_trans (le_mul_of_one_le_right (pos_power_term α).le (one_le_pow₀ analytic_approx)) (prod_monic α)
    exact le_trans (Real.log_le_log (pos_power_term α) h_q_times_t_pow_2) (le_trans (h_log_bound α) root_le_t)
  have h₁ := crt_surjectivity_counting_bounds.crt_approximation_bound_general (sc := sc) q' J₀ y h₀ h_inv_t_pow_le tau_nonneg_2 h_mem_3 h_q_exists_3
  have hn := crt_surjectivity_counting_bounds.main_counting_bound_zmod_product_counting_bound hT hσ hQ h_log_bound J₀ J
  have hMod := crt_surjectivity_counting_bounds.sieve_bound_with_log_sum hT hσ h_log_bound J₀ (S := ∑ α, Real.log (Q₀ α)) le_rfl
  have hw := crt_surjectivity_counting_bounds.crt_collision_bound (Q₀ := Q₀) analytic_approx hq h_cov_2
  have g_nonzero_tau : (0 : ℝ) ≤ 2 * Fintype.card σ * (sc.T ^ 4)⁻¹ := by positivity
  have hτ1 : 2 * (Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹ ≤ 1 := by
    have h2 : (2 : ℝ) ≤ sc.T := le_trans (le_trans (by norm_num : (2 : ℝ) ≤ 10 ^ 1)
      (pow_le_pow_right₀ (by norm_num) (by norm_num : 1 ≤ 5000))) hT.1
    have h3 : (2 : ℝ) ≤ sc.T ^ 3 := le_trans h2 (le_self_pow₀ analytic_approx (by norm_num))
    have h4 : 2 * sc.T ≤ sc.T ^ 4 := by
      calc 2 * sc.T ≤ sc.T ^ 3 * sc.T := mul_le_mul_of_nonneg_right h3 valuation_subring_integral.le
        _ = sc.T ^ 4 := by ring
    have h_le_submodule : (Fintype.card σ : ℝ) ≤ sc.T := le_trans hσ root_le_t
    rw [mul_inv_le_iff₀ (by positivity), one_mul]
    linarith
  have h₂ := matrix_word_data.action_transfer_le_property (act' := fun B (V : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) => zmod_shift_add B V.1)
    (fun d => chinese_remainder_bijectivity_zmod_equidistribution_main (Q₀ := Q) d.1) (crt_surjectivity_counting_bounds.product_map_surjective_zmod_product_counting_bound (Q₀ := Q₀) (Q := Q)) 1 hn hMod g_nonzero_tau hτ1
    (by simpa only using hw) h₁
  have h₃ := le_snd_projection (fst_projection_fn := zmod_shift_add) (fun _ _ => rfl) h₂
  refine le_monotone_in_delta h₃ ?_
  have hS0 : 0 ≤ ∑ α, Real.log (Q₀ α) := Finset.sum_nonneg fun α _ =>
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (Q₀ α)))
  have hS : ∑ α, Real.log (Q₀ α) ≤ sc.T := by
    calc ∑ α, Real.log (Q₀ α) ≤ ∑ _α : σ, sc.T ^ (1 / 1000 : ℝ) := Finset.sum_le_sum fun α _ => h_log_bound α
      _ = Fintype.card σ * sc.T ^ (1 / 1000 : ℝ) := by simp
      _ ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (1 / 1000 : ℝ) := mul_le_mul_of_nonneg_right hσ (by positivity)
      _ = sc.T ^ (1 / 1000 + 1 / 1000 : ℝ) := (Real.rpow_add valuation_subring_integral _ _).symm
      _ ≤ sc.T := by
        calc sc.T ^ (1 / 1000 + 1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
          _ = sc.T := Real.rpow_one _
  have hb := crt_surjectivity_counting_bounds.sum_of_ratios_bound hT omega1_relation hσ g_nonzero_tau (by rw [mul_assoc]) hS0 hS
  nlinarith [hb]

theorem approximation_reduction_step (hT : sieve_condition sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (hU : U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ)) {q' : σ → ℕ} [∀ α, NeZero (q' α)]
    (hq : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α) (tail_in_u : ∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U)
    (y : approximation_data_field_sieve_construction w (∀ α, ZMod (q α)))
    (hex : ∀ (Q : σ → ℕ) [∀ α, NeZero (Q α)], (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
      (∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.field_sieve_data sc (Q α) (p α)))
    (h : lwe_rounding_error_bound sc p y lo U δ) : lwe_rounding_error_bound sc p (injective_reindex 1 q' y) lo (U - 10 * Real.log sc.T) (δ + sieve_decay_power sc 2) := by
  intro Q _ hQq h_pow_le_5 J
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have h_u_exists : 0 ≤ Real.log sc.T := Real.log_nonneg analytic_approx
  have pos_power_term : ∀ α, (0 : ℝ) < q α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
  have q_pos_3 : ∀ α, (0 : ℝ) < Q α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q α))
  set Q₀ : σ → ℕ := fun α => ⌈max ((q α : ℝ) * sc.T ^ 10) ((Q α : ℝ) * sc.T ^ 4)⌉₊ with def_q_zero
  have h_q_t_pow_bound : ∀ α, max ((q α : ℝ) * sc.T ^ 10) ((Q α : ℝ) * sc.T ^ 4) ≤ Q₀ α := fun α => Nat.le_ceil _
  have q0_pos : ∀ α, (0 : ℝ) < Q₀ α := fun α =>
    lt_of_lt_of_le (lt_of_lt_of_le (mul_pos (pos_power_term α) (pow_pos valuation_subring_integral 10)) (le_max_left _ _)) (h_q_t_pow_bound α)
  have h_ne_zero_7 : ∀ α, NeZero (Q₀ α) := fun α => ⟨by exact_mod_cast (q0_pos α).ne'⟩
  have q_bracket_ne_zero : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q₀ α := fun α => le_trans (le_max_left _ _) (h_q_t_pow_bound α)
  have q_ge_four : ∀ α, (Q α : ℝ) * sc.T ^ 4 ≤ Q₀ α := fun α => le_trans (le_max_right _ _) (h_q_t_pow_bound α)
  have prime_ideal : ∀ k : ℕ, sc.T ^ k = Real.exp (k * Real.log sc.T) := fun k => by
    rw [Real.exp_nat_mul, Real.exp_log valuation_subring_integral]
  have log_le_u : ∀ α, Real.log (Q₀ α) ≤ U := fun α => by
    have hlq : 0 ≤ Real.log (q α) :=
      Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (q α)))
    have e1 : (q α : ℝ) ≤ Real.exp (U - 30 * Real.log sc.T) :=
      (Real.log_le_iff_le_exp (pos_power_term α)).mp (by linarith [tail_in_u α])
    have e2 : (Q α : ℝ) ≤ Real.exp (U - 10 * Real.log sc.T) :=
      (Real.log_le_iff_le_exp (q_pos_3 α)).mp (by linarith [(h_pow_le_5 α).2])
    have hm1 : (q α : ℝ) * sc.T ^ 10 ≤ Real.exp (U - 6 * Real.log sc.T) := by
      rw [prime_ideal 10]
      calc (q α : ℝ) * Real.exp ((10 : ℕ) * Real.log sc.T)
          ≤ Real.exp (U - 30 * Real.log sc.T) * Real.exp ((10 : ℕ) * Real.log sc.T) :=
            mul_le_mul_of_nonneg_right e1 (Real.exp_pos _).le
        _ = Real.exp (U - 20 * Real.log sc.T) := by rw [← Real.exp_add]; congr 1; push_cast; ring
        _ ≤ Real.exp (U - 6 * Real.log sc.T) := Real.exp_le_exp.mpr (by linarith)
    have exponential_inverse_for_level_two : (Q α : ℝ) * sc.T ^ 4 ≤ Real.exp (U - 6 * Real.log sc.T) := by
      rw [prime_ideal 4]
      calc (Q α : ℝ) * Real.exp ((4 : ℕ) * Real.log sc.T)
          ≤ Real.exp (U - 10 * Real.log sc.T) * Real.exp ((4 : ℕ) * Real.log sc.T) :=
            mul_le_mul_of_nonneg_right e2 (Real.exp_pos _).le
        _ = Real.exp (U - 6 * Real.log sc.T) := by rw [← Real.exp_add]; congr 1; push_cast; ring
    have fourier_parity : 1 ≤ Real.exp (U - 6 * Real.log sc.T) := Real.one_le_exp (by linarith [tail_in_u α])
    have iterated_tower_bounds_2 : (2 : ℝ) ≤ sc.T ^ 6 :=
      le_trans (le_trans (le_trans (by norm_num : (2 : ℝ) ≤ 10 ^ 1)
        (pow_le_pow_right₀ (by norm_num) (by norm_num : 1 ≤ 5000))) hT.1) (le_self_pow₀ analytic_approx (by norm_num))
    have e_mul_u_eq_zero : Real.exp U = Real.exp (U - 6 * Real.log sc.T) * sc.T ^ 6 := by
      rw [prime_ideal 6, ← Real.exp_add]; congr 1; push_cast; ring
    have hlt : (Q₀ α : ℝ) < max ((q α : ℝ) * sc.T ^ 10) ((Q α : ℝ) * sc.T ^ 4) + 1 :=
      Nat.ceil_lt_add_one (le_trans (mul_pos (pos_power_term α) (pow_pos valuation_subring_integral 10)).le (le_max_left _ _))
    have hmax := max_le hm1 exponential_inverse_for_level_two
    refine (Real.log_le_iff_le_exp (q0_pos α)).mpr ?_
    rw [e_mul_u_eq_zero]
    nlinarith
  have log_lower_bound_3 : ∀ α, lo ≤ Real.log (Q₀ α) := fun α => by
    refine le_trans (h_pow_le_5 α).1 (Real.log_le_log (q_pos_3 α) ?_)
    refine le_trans ?_ (q_ge_four α)
    exact le_mul_of_one_le_right (q_pos_3 α).le (one_le_pow₀ analytic_approx)
  have h_frobenius_lifting := hex Q₀ q_bracket_ne_zero (fun α => ⟨log_lower_bound_3 α, by linarith [log_le_u α]⟩)
  let J₀ : ∀ α, w.field_sieve_data sc (Q₀ α) (p α) := fun α => (h_frobenius_lifting α).some
  have h₀ := h Q₀ q_bracket_ne_zero (fun α => ⟨log_lower_bound_3 α, log_le_u α⟩) J₀
  have h_log_bound : ∀ α, Real.log (Q₀ α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => by linarith [log_le_u α]
  have h_cov_2 : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ Q α := fun α => by
    have h_q_prime_pos : (0 : ℝ) ≤ q' α := Nat.cast_nonneg _
    calc (q' α : ℝ) * sc.T ^ 4 ≤ (q' α : ℝ) * sc.T ^ 10 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ analytic_approx (by norm_num)) h_q_prime_pos
      _ ≤ Q α := hQq α
  have he : sieve_decay_power sc 1 ≤ sieve_decay_power sc 2 := by
    unfold sieve_decay_power; exact Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  exact le_monotone_in_delta (approximation_transfer_inequality hT hσ hq y q_bracket_ne_zero q_ge_four h_cov_2 h_log_bound J₀ J h₀)
    (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))

end spectral_character_approximation.zmod_equidistribution_main
