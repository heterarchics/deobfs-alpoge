module
public import Proofs.tiling_parameter_sequence
public import Proofs.decay_rate_existence
public import Proofs.weighted_log_bounds
public import Proofs.gamma_sequence_weight_bound

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open additive_combinatorics_sieve.CoefficientData

structure parameter_constraints_structure_additive_combinatorics_sieve (κ : ℕ) (ω : prime_weight_structure) (g : Parameters) (L m h k Y : ℕ) (ℓ S G wd : ℝ) : Prop where
  main_hypothesis_implies_ultrafilter_growth : ultrafilter_growth_data ω S G
  m_ge : (10 : ℝ) ^ 6 ≤ m
  ell_lower_bound_2 : 200 ≤ ℓ
  power_bound_3 : (200 * ℓ) ^ κ ≤ m
  kappa_lower_bound : 10 ≤ κ
  s_lower_bound_2 : (m : ℝ) ^ (40 * κ) ≤ S
  log_s_le_l : Real.log S ≤ ℓ
  log_g_le_l : Real.log G ≤ ℓ
  h_log_bound_17 : ∀ P ∈ ω.S, Real.log P ≤ ℓ
  thin : ω.frame_prop_condition Y (S ^ κ)⁻¹
  h_sieve_bound : (4 * ((m : ℝ) ^ 2 * wd) * S) ^ κ ≤ Y
  parameter_bound : (4 * ((m : ℝ) ^ 2 * wd) * S) ^ κ ≤ ω.Λ
  h_bound_5 : (4 * ((m : ℝ) ^ 2 * wd)) ^ 4 ≤ G
  eta_power_le_beta : (S * g.exponential_eta L) ^ κ ≤ g.β
  cur_k_pow_60_le_T : S ^ κ ≤ k
  size_bound_4 : 2 * (m * wd) ≤ k * g.beta_times_exponential L
  exp_bound_2 : 8 * (k : ℝ) * (m : ℝ) ^ 2 ≤ g.exponential_eta L
  wd_bound : 6 * ((m : ℝ) ^ 2 * wd) ≤ g.exponential_eta L * g.beta_times_exponential L
  kappa_constraint : (k : ℝ) * ((k : ℝ) * S) ^ κ ≤ g.β
  h_eta_bound_5 : g.beta_times_exponential L * (m : ℝ) ^ (40 * κ + 2) ≤ wd
  top_le : 4 * ((m : ℝ) ^ 2 * wd) ≤ g.β * Real.exp (g.K * g.η)
  eta_bound_5 : g.η ≤ ((m : ℝ) ^ 40)⁻¹
  bound_A_jR_ge_R : (m : ℝ) ^ 6 ≤ 2 ^ h
  infl_bound_via_A : (2 : ℝ) ^ h ≤ 2 * (m : ℝ) ^ 6
  L_pos : 1 ≤ L

theorem parameter_constraints_structure_additive_combinatorics_sieve.mono {κ κ' : ℕ} {ω : prime_weight_structure} {g : Parameters} {L m h k Y : ℕ} {ℓ S G wd : ℝ}
    (hR : parameter_constraints_structure_additive_combinatorics_sieve κ' ω g L m h k Y ℓ S G wd) (hκ : 10 ≤ κ) (hκκ' : κ ≤ κ') :
    parameter_constraints_structure_additive_combinatorics_sieve κ ω g L m h k Y ℓ S G wd := by
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) hR.m_ge
  have hS1 : (1 : ℝ) ≤ S := le_trans (one_le_pow₀ hm1) hR.s_lower_bound_2
  have hpr : (1 : ℝ) ≤ g.exponential_eta L := by
    unfold Parameters.exponential_eta
    exact Real.one_le_exp (by have := g.h_eta_pos_3; positivity)
  have from_membership : (1 : ℝ) ≤ k := le_trans (one_le_pow₀ hS1) hR.cur_k_pow_60_le_T
  have one_le_exp_beta : (1 : ℝ) ≤ g.β :=
    le_trans (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hS1 hpr)) hR.eta_power_le_beta
  have hj1 : (1 : ℝ) ≤ g.beta_times_exponential L := by
    unfold Parameters.beta_times_exponential
    exact one_le_mul_of_one_le_of_one_le one_le_exp_beta hpr
  have h_w_c_inv_g : (1 : ℝ) ≤ wd :=
    le_trans (one_le_mul_of_one_le_of_one_le hj1 (one_le_pow₀ hm1)) hR.h_eta_bound_5
  have hb1 : (1 : ℝ) ≤ 4 * ((m : ℝ) ^ 2 * wd) * S := by
    have : (1 : ℝ) ≤ (m : ℝ) ^ 2 * wd := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hm1) h_w_c_inv_g
    nlinarith
  have hℓ : (1 : ℝ) ≤ 200 * ℓ := by linarith [hR.ell_lower_bound_2]
  have hsk : S ^ κ ≤ S ^ κ' := pow_le_pow_right₀ hS1 hκκ'
  have h_u_pos : 0 < S ^ κ := by positivity
  have volume_real_thin_eq := hR.thin
  unfold prime_weight_structure.frame_prop_condition at volume_real_thin_eq
  refine
    { main_hypothesis_implies_ultrafilter_growth := hR.main_hypothesis_implies_ultrafilter_growth
      m_ge := hR.m_ge
      ell_lower_bound_2 := hR.ell_lower_bound_2
      power_bound_3 := (pow_le_pow_right₀ hℓ hκκ').trans hR.power_bound_3
      kappa_lower_bound := hκ
      s_lower_bound_2 := (pow_le_pow_right₀ hm1 (by omega)).trans hR.s_lower_bound_2
      log_s_le_l := hR.log_s_le_l
      log_g_le_l := hR.log_g_le_l
      h_log_bound_17 := hR.h_log_bound_17
      thin := ?_
      h_sieve_bound := (pow_le_pow_right₀ hb1 hκκ').trans hR.h_sieve_bound
      parameter_bound := (pow_le_pow_right₀ hb1 hκκ').trans hR.parameter_bound
      h_bound_5 := hR.h_bound_5
      eta_power_le_beta := (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hS1 hpr) hκκ').trans hR.eta_power_le_beta
      cur_k_pow_60_le_T := hsk.trans hR.cur_k_pow_60_le_T
      size_bound_4 := hR.size_bound_4
      exp_bound_2 := hR.exp_bound_2
      wd_bound := hR.wd_bound
      kappa_constraint := (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le from_membership hS1) hκκ') (by positivity)).trans
        hR.kappa_constraint
      h_eta_bound_5 := (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hm1 (by omega))
        (by linarith)).trans hR.h_eta_bound_5
      top_le := hR.top_le
      eta_bound_5 := hR.eta_bound_5
      bound_A_jR_ge_R := hR.bound_A_jR_ge_R
      infl_bound_via_A := hR.infl_bound_via_A
      L_pos := hR.L_pos }
  unfold prime_weight_structure.frame_prop_condition
  intro P hP
  obtain ⟨h1, h2⟩ := volume_real_thin_eq P hP
  refine ⟨h1, h2.trans ?_⟩
  gcongr

def sieving_condition_additive_combinatorics_sieve (κ : ℕ) (ω : prime_weight_structure) (m : ℕ) (ℓ S wd : ℝ) (n q : ℕ) : Prop :=
  (∀ P ∈ ω.S, (P : ℝ) ^ n * (4 * ((m : ℝ) ^ 2 * wd) * S) ^ κ ≤ q) ∧ Real.log q ≤ m * ℓ ^ 2

def sieve_weight_factor (m : ℕ) (wd r : ℝ) (B : ℕ) : ℝ :=
  ratio_b_plus_five B * four_times_b_plus_one (m_div_four_minus_one m) * r * wd / (2 * B)

def sieve_sum_expression (m k : ℕ) (wd r μ : ℝ) (i : ℕ) : ℝ :=
  ∑ B ∈ Finset.Icc 2 (m_div_four_minus_one m), Real.log (1 + 1 / (B : ℝ)) * (8 * inverse_two_b_plus_two B) * ratio_b_plus_five B *
    iterate_step_gap_bounds.fold_list (decay_rate_function k (sieve_weight_factor m wd r B) μ) (1 / (2 * ((B : ℝ) + 5))) (iterative_update_exists_gamma B) i

end additive_combinatorics_sieve
