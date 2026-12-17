module
public import Proofs.extended_index_valuation
public import Proofs.prime_cardinality_finrank_bound

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.iterative_sequence_structure.field_secondary_bound_estimates
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem bound_ten_d_yn_le_tau_q {d T β Y τ q : ℝ} {n c : ℕ} (hT : 100 ≤ T) (hβ : 1 ≤ β) (hd : d ≤ T) (moller_character_formula : 0 ≤ d)
    (hc : 1 ≤ c) (hn1 : 1 ≤ n) (hY : 1 ≤ Y ^ n) (hq : Y ^ n * (β * T) ^ (c * (n + 1)) ≤ q) (hτ : β⁻¹ ≤ τ) :
    10 * d * Y ^ n ≤ τ * q := by
  have hB1 : 1 ≤ β * T := by nlinarith
  have exp_nilpotent_intertiner : 2 ≤ c * (n + 1) := by
    have := Nat.mul_le_mul hc (show 2 ≤ n + 1 by omega)
    omega
  have house_pow_le_pow_house : (β * T) ^ 2 ≤ (β * T) ^ (c * (n + 1)) := pow_le_pow_right₀ hB1 exp_nilpotent_intertiner
  have h1 : 10 * d ≤ T * T := by nlinarith
  have h2 : T * T * β ≤ (β * T) ^ 2 := by
    have : β ≤ β * β := by nlinarith
    have h_indep_family_2 : 0 ≤ T * T := by positivity
    nlinarith
  have eval_sum_result : 10 * d * β ≤ (β * T) ^ (c * (n + 1)) := by nlinarith
  have beta_ne_zero : 0 < β := by linarith
  have log_height_nonneg_2 : 0 ≤ Y ^ n := by linarith
  have zero_character_bounded_denominator : 0 ≤ q := le_trans (mul_nonneg log_height_nonneg_2 (pow_nonneg (by linarith) _)) hq
  calc 10 * d * Y ^ n = β⁻¹ * (Y ^ n * (10 * d * β)) := by field_simp
    _ ≤ β⁻¹ * (Y ^ n * (β * T) ^ (c * (n + 1))) := by gcongr
    _ ≤ β⁻¹ * q := by gcongr
    _ ≤ τ * q := by gcongr

theorem bound_a_le_sd {B Y Γ q sd A : ℝ} {n j c cH : ℕ} (hB : 100 ≤ B) (hY : 1 ≤ Y ^ n) (h_gamma_exists : 1 ≤ Γ)
    (h_47 : Γ ≤ B ^ 4) (hj : j ≤ 2 * n + 1) (hc : 30 * cH + 40 ≤ c) (hA : A ≤ Y ^ n * B ^ (30 * cH))
    (hq : Y ^ n * B ^ (c * (n + 1)) ≤ q) (hs : q - Γ ^ (n + 3) * Γ ^ j ≤ sd * Γ ^ j) : A ≤ sd := by
  have hB1 : 1 ≤ B := by linarith
  have hB0 : 0 ≤ B := by linarith
  have h_gamma_pow_pos : 0 < Γ ^ j := pow_pos (by linarith) _
  have h_eval_split_2 : Γ ^ j ≤ B ^ (8 * n + 4) := by
    calc Γ ^ j ≤ (B ^ 4) ^ j := pow_le_pow_left₀ (by linarith) h_47 _
      _ = B ^ (4 * j) := by rw [← pow_mul]
      _ ≤ B ^ (8 * n + 4) := pow_le_pow_right₀ hB1 (by omega)
  have h_q_2 : Γ ^ (n + 3) ≤ B ^ (4 * n + 12) := by
    calc Γ ^ (n + 3) ≤ (B ^ 4) ^ (n + 3) := pow_le_pow_left₀ (by linarith) h_47 _
      _ = B ^ (4 * n + 12) := by rw [← pow_mul]; ring_nf
  have fourier_parity : B ^ (30 * cH) * B ^ (8 * n + 4) ≤ B ^ (30 * cH + 12 * n + 16) := by
    rw [← pow_add]; exact pow_le_pow_right₀ hB1 (by omega)
  have implies_euclidean_plane : B ^ (4 * n + 12) * B ^ (8 * n + 4) ≤ B ^ (30 * cH + 12 * n + 16) := by
    rw [← pow_add]; exact pow_le_pow_right₀ hB1 (by omega)
  have h_e_eq_zero : 0 ≤ B ^ (30 * cH + 12 * n + 16) := pow_nonneg hB0 _
  have lie_adj_intertwining : 2 * B ^ (30 * cH + 12 * n + 16) ≤ B ^ (c * (n + 1)) := by
    have h1 : B ^ (30 * cH + 12 * n + 16 + 1) ≤ B ^ (c * (n + 1)) := by
      apply pow_le_pow_right₀ hB1
      have : 12 * n ≤ c * n := Nat.mul_le_mul_right _ (by omega)
      have : c * (n + 1) = c * n + c := by ring
      omega
    have h2 : 2 * B ^ (30 * cH + 12 * n + 16) ≤ B ^ (30 * cH + 12 * n + 16 + 1) := by
      rw [pow_succ B (30 * cH + 12 * n + 16), mul_comm (B ^ (30 * cH + 12 * n + 16)) B]
      exact mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ B by linarith) h_e_eq_zero
    exact h2.trans h1
  have log_height_nonneg_2 : 0 ≤ Y ^ n := by linarith
  have matrix_right_inverse : A * Γ ^ j ≤ Y ^ n * B ^ (30 * cH + 12 * n + 16) := by
    calc A * Γ ^ j ≤ Y ^ n * B ^ (30 * cH) * B ^ (8 * n + 4) := by
          apply mul_le_mul hA h_eval_split_2 h_gamma_pow_pos.le (mul_nonneg log_height_nonneg_2 (pow_nonneg hB0 _))
      _ = Y ^ n * (B ^ (30 * cH) * B ^ (8 * n + 4)) := by ring
      _ ≤ Y ^ n * B ^ (30 * cH + 12 * n + 16) := by gcongr
  have matrix_left_inverse : Γ ^ (n + 3) * Γ ^ j ≤ Y ^ n * B ^ (30 * cH + 12 * n + 16) := by
    calc Γ ^ (n + 3) * Γ ^ j ≤ B ^ (4 * n + 12) * B ^ (8 * n + 4) :=
          mul_le_mul h_q_2 h_eval_split_2 h_gamma_pow_pos.le (pow_nonneg hB0 _)
      _ ≤ B ^ (30 * cH + 12 * n + 16) := implies_euclidean_plane
      _ ≤ Y ^ n * B ^ (30 * cH + 12 * n + 16) := le_mul_of_one_le_left h_e_eq_zero hY
  have unit_shift_lemma : 2 * (Y ^ n * B ^ (30 * cH + 12 * n + 16)) ≤ q := by
    calc 2 * (Y ^ n * B ^ (30 * cH + 12 * n + 16)) = Y ^ n * (2 * B ^ (30 * cH + 12 * n + 16)) := by ring
      _ ≤ Y ^ n * B ^ (c * (n + 1)) := by gcongr
      _ ≤ q := hq
  have key : A * Γ ^ j ≤ sd * Γ ^ j := by linarith
  exact le_of_mul_le_mul_right key h_gamma_pow_pos

theorem bound_d_log_sd_le_T_cubed {d T : ℝ} {sd q : ℕ} (moller_character_formula : 0 ≤ d) (hle : sd ≤ q) (hq : d * Real.log q ≤ T) (hT : 1 ≤ T) :
    d * Real.log sd ≤ T ^ 30 := by
  have t_le_l30 : T ≤ T ^ 30 := le_self_pow₀ hT (by norm_num)
  rcases Nat.eq_zero_or_pos sd with h0 | h0
  · rw [h0]; simp only [Nat.cast_zero, Real.log_zero, mul_zero]; linarith
  · have nonvanishing_log_representation : Real.log (sd : ℝ) ≤ Real.log q := Real.log_le_log (by exact_mod_cast h0) (by exact_mod_cast hle)
    nlinarith [mul_le_mul_of_nonneg_left nonvanishing_log_representation moller_character_formula]

theorem existence_of_secondary_bounds (cH c₂ cF : ℕ) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : main_construction_data_additive_combinatorics_sieve L) (sc : sieve_parameter_context) (g : Parameters) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA commuting_subalgebra_def : κ → ℕ) (S : κ → CoefficientData g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)]
      (X : ∀ α, saturation_set → uniform_ball w.D (q α)) (V : ∀ α, saturation_set → Θ α) (Ps : Finset (transcendental_witness L)) (s : κ → transcendental_witness L → ℝ),
      tiling_data_structure w c sc g σ iA commuting_subalgebra_def S q X V Ps s →
      (∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ sc.T) →
    ∀ sc₂ : sieve_parameter_context, scaled_schedule_condition w sc sc₂ g c₂ cF →
      (∀ α, 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n ≤ sc₂.τ * q α) ∧
      (∀ x : Ps × κ × Fin (2 * sc.n + 1),
        sc.Y ^ sc.n * (g.β * sc₂.T) ^ cH ≤ extended_index_modulus (Ps := Ps) g sc.T sc.n q (Sum.inr x) ∧
        (Fintype.card w.D : ℝ) * Real.log (extended_index_modulus (Ps := Ps) g sc.T sc.n q (Sum.inr x)) ≤ sc₂.T) ∧
      (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * Fintype.card (extended_index_type_main_existence_theorem κ Ps sc.n) ≤ sc.T ^ 5 ∧
      (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ≤ sc.T := by
  refine ⟨30 * cH + 40, ?_⟩
  intro c hc w sc g σ κ _ _ iA commuting_subalgebra_def S q _ Θ _ _ X V Ps s h h_log_inverse_eq sc₂ hI
  obtain ⟨⟨⟨_, _⟩, _, _, nat_inequality_bound, term_sytkvn, _, _, _, _⟩, _, _, supported_by_k_3⟩ := h.jacobian_u_bound_exp
  have h_sc_lower_bound : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have analytic_approx_3 : (1 : ℝ) ≤ sc.T := by linarith
  have one_le_exp_beta : (1 : ℝ) ≤ g.β := (one_le_pow₀ analytic_approx_3).trans nat_inequality_bound
  have hB : (100 : ℝ) ≤ g.β * sc.T := by nlinarith
  have hB1 : (1 : ℝ) ≤ g.β * sc.T := by linarith
  have h_lo_bounded : sc.lo ≤ sc.Y := by
    obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
      by_contra kernel_nonzero
      rw [Finset.not_nonempty_iff_eq_empty] at kernel_nonzero
      have h1 := sc.ω.gaussian_sum_one_dim_bound
      rw [kernel_nonzero, Finset.sum_empty] at h1
      norm_num at h1
    exact (sc.scaled_component_has P hP).1.trans (sc.scaled_component_has P hP).2
  have hY : (100 : ℝ) ≤ sc.Y := by
    have h1 : g.β * sc.T ≤ (g.β * sc.T) ^ c := le_self_pow₀ hB1 (by omega)
    linarith
  have h_strict_witness : (1 : ℝ) ≤ sc.Y ^ sc.n := one_le_pow₀ (by linarith)
  have h_support_ge_100 : (100 : ℝ) ≤ w.supported_by_K_only := w.entropy_admissible.hundred
  have hdc : (Fintype.card w.D : ℝ) ≤ w.supported_by_K_only := w.entropy_admissible.norm_le_total_norm
  have c_lt_length : w.supported_by_K_only ≤ sc.T := (le_self_pow₀ (by linarith) (by norm_num)).trans supported_by_k_3
  have h_moller_2 : (Fintype.card w.D : ℝ) ≤ sc.T := hdc.trans c_lt_length
  have moller_character_formula : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have hcf : Fintype.card w.D = Module.finrank ℚ L := (Module.finrank_eq_card_basis w.b).symm
  have card_aut_eq_card_wd : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) = Fintype.card w.D := by
    rw [Fintype.card_eq_nat_card, IsGalois.card_aut_eq_finrank, hcf]
  have hn : (sc.n : ℝ) ≤ sc.T := by
    have he : Real.exp 1 ≤ sc.Y := by linarith [Real.exp_one_lt_d9]
    have hl : (1 : ℝ) ≤ Real.log sc.Y := by
      have := Real.log_le_log (Real.exp_pos 1) he
      rwa [Real.log_exp] at this
    have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
    have := sc.log_bound_13
    nlinarith
  have hT₂ : sc₂.T = sc.T ^ 30 := hI.1.2.2.2.2
  have hτ₂ : g.β⁻¹ ≤ sc₂.τ := hI.2.2.1.2.1
  refine ⟨fun α => bound_ten_d_yn_le_tau_q h_sc_lower_bound one_le_exp_beta h_moller_2 moller_character_formula (by omega) sc.n_at_least_one h_strict_witness (h.side α) hτ₂, ?_, ?_, ?_⟩
  · rintro ⟨p, α, j⟩
    have hP2 : 2 ≤ prime_ideal_degree p.1 := (p.1.1.P).2.two_le
    have wronskian_vanishing_membership : ((prime_ideal_degree p.1 : ℕ) : ℝ) ≤ sc.T := h.prime_norm_leq_threshold p.1 p.2
    have hX1 : 1 < cubic_parameter g sc.T := by
      unfold cubic_parameter
      have : g.β * sc.T ≤ (g.β * sc.T) ^ 3 := le_self_pow₀ hB1 (by norm_num)
      linarith
    obtain ⟨power_bound_result, gamma_nonneg, -⟩ := power_bound_properties hP2 hX1
    have h_gamma_exists : (1 : ℝ) ≤ power_bound_main_existence_theorem (prime_ideal_degree p.1) (cubic_parameter g sc.T) := le_trans hX1.le power_bound_result
    have h_47 : (power_bound_main_existence_theorem (prime_ideal_degree p.1) (cubic_parameter g sc.T) : ℝ) ≤ (g.β * sc.T) ^ 4 := by
      have h_equivariant_perm : sc.T ≤ g.β * sc.T := le_mul_of_one_le_left (by linarith) one_le_exp_beta
      have h1 : ((prime_ideal_degree p.1 : ℕ) : ℝ) * cubic_parameter g sc.T ≤ (g.β * sc.T) * (g.β * sc.T) ^ 3 := by
        unfold cubic_parameter
        exact mul_le_mul_of_nonneg_right (wronskian_vanishing_membership.trans h_equivariant_perm) (pow_nonneg (by linarith) _)
      have h2 : (g.β * sc.T) * (g.β * sc.T) ^ 3 = (g.β * sc.T) ^ 4 := by ring
      linarith
    have hq : extended_index_modulus (Ps := Ps) g sc.T sc.n q (Sum.inr (p, α, j)) =
        approximation_numerator (prime_ideal_degree p.1) (cubic_parameter g sc.T) sc.n (q α) (j.1 + 1) := rfl
    rw [hq]
    obtain ⟨hb1, hb2⟩ := approximation_error_bounds_main_existence_theorem (prime_ideal_degree p.1) (cubic_parameter g sc.T) sc.n (q α) (j.1 + 1)
    have hS : (scaled_power_cubed (prime_ideal_degree p.1) (cubic_parameter g sc.T) sc.n : ℝ) =
        (power_bound_main_existence_theorem (prime_ideal_degree p.1) (cubic_parameter g sc.T) : ℝ) ^ (sc.n + 3) := by
      simp [scaled_power_cubed]
    rw [hS] at hb2
    have hj : j.1 + 1 ≤ 2 * sc.n + 1 := j.2
    refine ⟨?_, ?_⟩
    · have power_bound_5 : (g.β * sc₂.T) ^ cH ≤ (g.β * sc.T) ^ (30 * cH) := by
        rw [hT₂, pow_mul]
        apply pow_le_pow_left₀ (mul_nonneg (by linarith) (pow_nonneg (by linarith) _))
        have : g.β ≤ g.β ^ 30 := le_self_pow₀ one_le_exp_beta (by norm_num)
        calc g.β * sc.T ^ 30 ≤ g.β ^ 30 * sc.T ^ 30 :=
              mul_le_mul_of_nonneg_right this (pow_nonneg (by linarith) _)
          _ = (g.β * sc.T) ^ 30 := (mul_pow g.β sc.T 30).symm
      have hA : sc.Y ^ sc.n * (g.β * sc₂.T) ^ cH ≤ sc.Y ^ sc.n * (g.β * sc.T) ^ (30 * cH) :=
        mul_le_mul_of_nonneg_left power_bound_5 (by linarith)
      push_cast at hb2
      exact bound_a_le_sd hB h_strict_witness h_gamma_exists h_47 hj hc hA (h.side α) hb2
    · rw [hT₂]
      have hle : approximation_numerator (prime_ideal_degree p.1) (cubic_parameter g sc.T) sc.n (q α) (j.1 + 1) ≤ q α := by
        have hpos : 0 < power_bound_main_existence_theorem (prime_ideal_degree p.1) (cubic_parameter g sc.T) := by exact_mod_cast (lt_of_lt_of_le one_pos h_gamma_exists)
        have : 1 ≤ power_bound_main_existence_theorem (prime_ideal_degree p.1) (cubic_parameter g sc.T) ^ (j.1 + 1) := Nat.one_le_pow _ _ hpos
        exact (Nat.le_mul_of_pos_right _ this).trans hb1
      exact bound_d_log_sd_le_T_cubed moller_character_formula hle (h_log_inverse_eq α) analytic_approx_3
  · have h_t_le_sq : (10 : ℝ) ^ 20 ≤ sc.T := by
      have : (100 : ℝ) ^ 10 ≤ w.supported_by_K_only ^ 10 := pow_le_pow_left₀ (by norm_num) h_support_ge_100 10
      norm_num at this ⊢
      linarith
    have hdr : (Module.finrank ℚ L : ℝ) ≤ sc.T ^ ((1 : ℝ) / 10) := by
      have hc0 : (0 : ℝ) ≤ w.supported_by_K_only := by linarith
      have h1 : w.supported_by_K_only = (w.supported_by_K_only ^ 10) ^ ((1 : ℝ) / 10) := by
        have := Real.pow_rpow_inv_natCast hc0 (n := 10) (by norm_num)
        rw [Nat.cast_ofNat] at this
        rw [one_div]; exact this.symm
      rw [← hcf]
      calc (Fintype.card w.D : ℝ) ≤ w.supported_by_K_only := hdc
        _ = (w.supported_by_K_only ^ 10) ^ ((1 : ℝ) / 10) := h1
        _ ≤ sc.T ^ ((1 : ℝ) / 10) := Real.rpow_le_rpow (pow_nonneg hc0 _) supported_by_k_3 (by norm_num)
    rw [card_aut_eq_card_wd, hcf]
    exact h.finrank_times_card_leq_t_pow_five h_t_le_sq hdr hn
  · rw [card_aut_eq_card_wd]; exact h_moller_2

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.iterative_sequence_structure.field_secondary_bound_estimates
