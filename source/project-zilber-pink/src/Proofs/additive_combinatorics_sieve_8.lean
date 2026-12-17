module
public import Proofs.sieve_parameter_constraints
public import Proofs.tiling_parameter_sequence

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve

theorem sieving_condition_additive_combinatorics_sieve.mono {κ κ' : ℕ} {ω : prime_weight_structure} {m : ℕ} {ℓ S wd : ℝ} {n q : ℕ}
    (hB : sieving_condition_additive_combinatorics_sieve κ' ω m ℓ S wd n q) (hκ : κ ≤ κ') (h1 : 1 ≤ 4 * ((m : ℝ) ^ 2 * wd) * S) :
    sieving_condition_additive_combinatorics_sieve κ ω m ℓ S wd n q := by
  refine ⟨fun P hP => le_trans ?_ (hB.1 P hP), hB.2⟩
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 hκ) (by positivity)

namespace parameter_constraints_structure_additive_combinatorics_sieve
variable {κ : ℕ} {ω : prime_weight_structure} {g : Parameters} {L m h k Y : ℕ} {ℓ S G wd : ℝ}

theorem m_lower_bound (hR : parameter_constraints_structure_additive_combinatorics_sieve κ ω g L m h k Y ℓ S G wd) : (10 : ℝ) ^ 6 ≤ m := hR.m_ge

theorem g_pos (g : Parameters) (L : ℕ) : 0 < g.beta_times_exponential L :=
  mul_pos g.beta_pos_x (Real.exp_pos _)

theorem S_lower_bound (hR : parameter_constraints_structure_additive_combinatorics_sieve κ ω g L m h k Y ℓ S G wd) : 1 ≤ S := by
  have hm : (1 : ℝ) ≤ m := le_trans (by norm_num) hR.m_ge
  exact le_trans (one_le_pow₀ hm) hR.s_lower_bound_2

theorem k_lower_bound (hR : parameter_constraints_structure_additive_combinatorics_sieve κ ω g L m h k Y ℓ S G wd) : (1 : ℝ) ≤ k :=
  le_trans (one_le_pow₀ hR.S_lower_bound) hR.cur_k_pow_60_le_T

theorem wd_lower_bound (hR : parameter_constraints_structure_additive_combinatorics_sieve κ ω g L m h k Y ℓ S G wd) : 8 * g.beta_times_exponential L ≤ wd := by
  have hm : (8 : ℝ) ≤ m := le_trans (by norm_num) hR.m_ge
  have hj := g_pos g L
  have z_sub_x_ne_zero : (8 : ℝ) ≤ (m : ℝ) ^ (40 * κ + 2) :=
    le_trans hm (le_self_pow₀ (by linarith) (by omega))
  nlinarith [hR.h_eta_bound_5]

theorem wd_pos (hR : parameter_constraints_structure_additive_combinatorics_sieve κ ω g L m h k Y ℓ S G wd) : 0 < wd := by
  have := hR.wd_lower_bound; have := g_pos g L; linarith

theorem wd_times_m_bound (hR : parameter_constraints_structure_additive_combinatorics_sieve κ ω g L m h k Y ℓ S G wd) : 8 * g.beta_times_exponential L ≤ (m : ℝ) * wd := by
  have hm : (1 : ℝ) ≤ m := le_trans (by norm_num) hR.m_ge
  have := hR.wd_lower_bound; have := hR.wd_pos
  nlinarith

theorem eight_m_wd_le_m_sq_wd (hR : parameter_constraints_structure_additive_combinatorics_sieve κ ω g L m h k Y ℓ S G wd) :
    8 * ((m : ℝ) * wd) ≤ (m : ℝ) ^ 2 * wd := by
  have hm : (8 : ℝ) ≤ m := le_trans (by norm_num) hR.m_ge
  have := hR.wd_pos
  have : (m : ℝ) ^ 2 * wd = m * (m * wd) := by ring
  have hM : 0 < (m : ℝ) * wd := mul_pos (by linarith) (by assumption)
  rw [this]; nlinarith

end parameter_constraints_structure_additive_combinatorics_sieve

theorem exp_eta_le_50_49 (g : Parameters) : Real.exp g.η ≤ 50 / 49 := by
  have h := Real.exp_bound_div_one_sub_of_interval' g.h_eta_pos_3 (by linarith [g.eta_bound_5])
  have : 1 / (1 - g.η) ≤ 50 / 49 := by
    rw [div_le_div_iff₀ (by linarith [g.eta_bound_5]) (by norm_num)]; linarith [g.eta_bound_5]
  linarith

theorem fin_prod_sum_reindex {A : ℕ} (f : Fin A × Fin A → ℝ) :
    ∑ x : Fin (A * A), f (finProdFinEquiv.symm x) = ∑ α : Fin A, ∑ a : Fin A, f (α, a) := by
  rw [Equiv.sum_comp finProdFinEquiv.symm f, Fintype.sum_prod_type]

namespace parameter_constraints_structure_additive_combinatorics_sieve
variable {κ : ℕ} {ω : prime_weight_structure} {g : Parameters} {L m h k Y : ℕ} {ℓ S G wd : ℝ}

theorem beta_exp_t_eta_ratio_in_Icc (hR : parameter_constraints_structure_additive_combinatorics_sieve κ ω g L m h k Y ℓ S G wd) {t : ℕ}
    (h1 : 0.8 * ((m : ℝ) ^ 2 * wd) ≤ g.β * Real.exp (t * g.η))
    (h2 : g.β * Real.exp (t * g.η) ≤ 1.3 * ((m : ℝ) ^ 2 * wd) * Real.exp g.η) :
    g.β * Real.exp (t * g.η) / ((m : ℝ) ^ 2 * wd) ∈ Set.Icc (3 / 4 : ℝ) 2 := by
  have ha : 0 < (m : ℝ) ^ 2 * wd := by
    have := hR.wd_pos
    have hm : (0 : ℝ) < m := lt_of_lt_of_le (by norm_num) hR.m_ge
    positivity
  have he := exp_eta_le_50_49 g
  constructor
  · rw [le_div_iff₀ ha]; linarith
  · rw [div_le_iff₀ ha]; nlinarith

theorem m_ge_condition (hR : parameter_constraints_structure_additive_combinatorics_sieve κ ω g L m h k Y ℓ S G wd) {iA commuting_subalgebra_def : ℕ → ℕ}
    (hE : ∀ α < 2 ^ h, iA α ≤ commuting_subalgebra_def α ∧ commuting_subalgebra_def α ≤ g.K ∧
      0.8 * ((m : ℝ) * wd) ≤ g.β * Real.exp (iA α * g.η) ∧
      g.β * Real.exp (iA α * g.η) ≤ 1.3 * ((m : ℝ) * wd) * Real.exp g.η ∧
      0.8 * ((m : ℝ) ^ 2 * wd) ≤ g.β * Real.exp (commuting_subalgebra_def α * g.η) ∧
      g.β * Real.exp (commuting_subalgebra_def α * g.η) ≤ 1.3 * ((m : ℝ) ^ 2 * wd) * Real.exp g.η) :
    tiling_hypotheses g L m (2 ^ h) k wd (fun α => g.β * Real.exp (commuting_subalgebra_def α * g.η) / ((m : ℝ) ^ 2 * wd)) iA commuting_subalgebra_def where
  m_ge := by have := hR.m_ge; exact_mod_cast (show (12 : ℝ) ≤ m by linarith)
  cartan_matrix_positive_definite := Nat.one_le_two_pow
  m_le_a := by
    have hm : (1 : ℝ) ≤ m := le_trans (by norm_num) hR.m_ge
    have : (m : ℝ) ≤ 2 ^ h := le_trans (le_self_pow₀ hm (by norm_num)) hR.bound_A_jR_ge_R
    exact_mod_cast this
  L_pos := hR.L_pos
  h_tiling_bound := by
    have hm : (1 : ℝ) ≤ m := le_trans (by norm_num) hR.m_ge
    have hp : (m : ℝ) ≤ (m : ℝ) ^ 40 := le_self_pow₀ hm (by norm_num)
    have hpos : (0 : ℝ) < (m : ℝ) ^ 40 := by positivity
    calc (m : ℝ) * g.η ≤ (m : ℝ) * ((m : ℝ) ^ 40)⁻¹ :=
          mul_le_mul_of_nonneg_left hR.eta_bound_5 (by linarith)
      _ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one hpos]; exact hp
  k_pos := by have := hR.k_lower_bound; exact_mod_cast this
  positivity_entropy_determinant_bounds := hR.wd_pos
  mem_ultraproduct_valuation_ring_iff := fun α hα => hR.beta_exp_t_eta_ratio_in_Icc (hE α hα).2.2.2.2.1 (hE α hα).2.2.2.2.2
  tiles := by
    intro α hα
    obtain ⟨h0, h1, h2, -, -, -⟩ := hE α hα
    refine ⟨?_, h0, h1⟩
    have hM := hR.wd_times_m_bound
    have hj := g_pos g L
    have hlt : g.β * Real.exp (L * g.η) < g.β * Real.exp (iA α * g.η) := by
      have : g.beta_times_exponential L = g.β * Real.exp (L * g.η) := rfl
      linarith
    have h3 := Real.exp_lt_exp.1 (lt_of_mul_lt_mul_left hlt g.beta_pos_x.le)
    have h4 := lt_of_mul_lt_mul_right h3 g.h_eta_pos_3.le
    exact_mod_cast h4.le
  wd_2 := by
    intro α hα
    obtain ⟨-, -, -, -, h1, h2⟩ := hE α hα
    obtain ⟨hr1, norm_inv_two_real_le_one⟩ := hR.beta_exp_t_eta_ratio_in_Icc h1 h2
    have h_wd_eq := hR.wd_pos
    have hk := hR.k_lower_bound
    have hj := g_pos g L
    have hm : (1 : ℝ) ≤ m := le_trans (by norm_num) hR.m_ge
    have hkj := hR.size_bound_4
    rw [div_le_div_iff₀ (by positivity) (by nlinarith)]
    nlinarith
  top_eq := by
    intro α hα
    have ha : (m : ℝ) ^ 2 * wd ≠ 0 := by
      have := hR.wd_pos
      have hm : (0 : ℝ) < m := lt_of_lt_of_le (by norm_num) hR.m_ge
      positivity
    exact div_mul_cancel₀ _ ha
  low_bound_le_K_component := by
    intro α hα
    obtain ⟨-, -, h2, -, -, -⟩ := hE α hα
    have hM := hR.wd_times_m_bound
    have hj := g_pos g L
    linarith


theorem beta_le_div_three (hR : parameter_constraints_structure_additive_combinatorics_sieve κ ω g L m h k Y ℓ S G wd) : g.β ≤ g.beta_times_exponential L / 3 := by
  have hk := hR.k_lower_bound
  have hm : (1 : ℝ) ≤ m := le_trans (by norm_num) hR.m_ge
  have final_assembly_result : (1 : ℝ) ≤ k * (m : ℝ) ^ 2 := one_le_mul_of_one_le_of_one_le hk (one_le_pow₀ hm)
  have coord_i_le_k_sq : 3 ≤ g.exponential_eta L := by have := hR.exp_bound_2; nlinarith
  show g.β ≤ g.β * g.exponential_eta L / 3
  have := g.beta_pos_x
  rw [le_div_iff₀ (by norm_num)]; nlinarith

theorem one_le_four_m_sq_wd_S (hR : parameter_constraints_structure_additive_combinatorics_sieve κ ω g L m h k Y ℓ S G wd) : 1 ≤ 4 * ((m : ℝ) ^ 2 * wd) * S := by
  have hS := hR.S_lower_bound
  have hk := hR.k_lower_bound
  have hm : (1 : ℝ) ≤ m := le_trans (by norm_num) hR.m_ge
  have exponential_inverse_for_level_two : (1 : ℝ) ≤ (m : ℝ) ^ 2 := one_le_pow₀ hm
  have final_assembly_result : (1 : ℝ) ≤ k * (m : ℝ) ^ 2 := one_le_mul_of_one_le_of_one_le hk exponential_inverse_for_level_two
  have coord_i_le_k_sq : 1 ≤ g.exponential_eta L := by have := hR.exp_bound_2; nlinarith
  have hβ : 1 ≤ g.β := le_trans (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hS coord_i_le_k_sq)) hR.eta_power_le_beta
  have hj : 1 ≤ g.beta_times_exponential L := one_le_mul_of_one_le_of_one_le hβ coord_i_le_k_sq
  have h_wd_eq := hR.wd_lower_bound
  have h1 : 1 ≤ (m : ℝ) ^ 2 * wd := one_le_mul_of_one_le_of_one_le exponential_inverse_for_level_two (by linarith)
  nlinarith

theorem log_m_le_ell_pow_c (hR : parameter_constraints_structure_additive_combinatorics_sieve κ ω g L m h k Y ℓ S G wd) {c : ℕ} (hc : 2 ≤ c) :
    2000 * Real.log m ≤ ℓ ^ c := by
  have hm : (1 : ℝ) ≤ m := le_trans (by norm_num) hR.m_ge
  have hlm : 0 ≤ Real.log m := Real.log_nonneg hm
  have hS : ((40 * κ : ℕ) : ℝ) * Real.log m ≤ ℓ := by
    have := Real.log_le_log (pow_pos (by linarith) _) hR.s_lower_bound_2
    rw [Real.log_pow] at this; linarith [hR.log_s_le_l]
  have hκ : (400 : ℝ) ≤ ((40 * κ : ℕ) : ℝ) := by
    have := hR.kappa_lower_bound; exact_mod_cast (by omega : 400 ≤ 40 * κ)
  have hℓ := hR.ell_lower_bound_2
  have h2 : ℓ ^ 2 ≤ ℓ ^ c := pow_le_pow_right₀ (by linarith) hc
  nlinarith [mul_le_mul_of_nonneg_right hκ hlm]

theorem two_pow_h_sq_le_S_cubed (hR : parameter_constraints_structure_additive_combinatorics_sieve κ ω g L m h k Y ℓ S G wd) : ((2 ^ h * 2 ^ h : ℕ) : ℝ) ≤ S ^ 3 := by
  have hm : (4 : ℝ) ≤ m := le_trans (by norm_num) hR.m_ge
  have hA := hR.infl_bound_via_A
  have hS := hR.S_lower_bound
  have h_poly_coeff_nonneg : (0 : ℝ) ≤ 2 ^ h := by positivity
  have h12 : (2 : ℝ) ^ h * 2 ^ h ≤ 4 * (m : ℝ) ^ 12 := by
    calc (2 : ℝ) ^ h * 2 ^ h ≤ (2 * (m : ℝ) ^ 6) * (2 * (m : ℝ) ^ 6) :=
          mul_le_mul hA hA h_poly_coeff_nonneg (by positivity)
      _ = 4 * (m : ℝ) ^ 12 := by ring
  have h13 : 4 * (m : ℝ) ^ 12 ≤ (m : ℝ) ^ (40 * κ) := by
    calc 4 * (m : ℝ) ^ 12 ≤ (m : ℝ) * (m : ℝ) ^ 12 :=
          mul_le_mul_of_nonneg_right hm (by positivity)
      _ = (m : ℝ) ^ 13 := by ring
      _ ≤ (m : ℝ) ^ (40 * κ) := pow_le_pow_right₀ (by linarith) (by have := hR.kappa_lower_bound; omega)
  push_cast
  calc (2 : ℝ) ^ h * 2 ^ h ≤ S := h12.trans (h13.trans hR.s_lower_bound_2)
    _ ≤ S ^ 3 := le_self_pow₀ hS (by norm_num)

end parameter_constraints_structure_additive_combinatorics_sieve

theorem four_200ell_pow_le_ell_pow_c {ℓ : ℝ} {κ' κ c : ℕ} (hℓ : 200 ≤ ℓ) (hκ' : κ' ≤ κ) (eval_sum_result : 10 ≤ κ) (hc : 3 * κ ≤ c) :
    4 * (200 * ℓ) ^ (κ' + 3) ≤ ℓ ^ c := by
  have h1 : (1 : ℝ) ≤ ℓ := by linarith
  have h2 : 200 * ℓ ≤ ℓ ^ 2 := by nlinarith
  calc 4 * (200 * ℓ) ^ (κ' + 3) ≤ ℓ * (ℓ ^ 2) ^ (κ' + 3) :=
        mul_le_mul (by linarith) (pow_le_pow_left₀ (by linarith) h2 _) (pow_nonneg (by linarith) _)
          (by linarith)
    _ = ℓ ^ (2 * κ' + 7) := by ring
    _ ≤ ℓ ^ c := pow_le_pow_right₀ h1 (by omega)

end additive_combinatorics_sieve
