module

public import Proofs.sieve_weighted_bounds
public import Proofs.log_integral_indicator_bounds

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace spectral_character_approximation.flat_function_degree

open additive_combinatorics_sieve additive_combinatorics_sieve.Field entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem flat_function_degree_bound {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {tendsto_to_zero_transverse_tendsto : sieve_data_spectral_character_approximation L β₀ A a c B} {K₀ Q cH scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework : ℕ}
    (R : full_sieve_construction tendsto_to_zero_transverse_tendsto K₀ Q cH scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework) (p : R.supp) {κ : Type} [Fintype κ]
    {S : κ → (L ≃ₐ[ℚ] L) → ℝ → ℝ} {n J : ℕ} (h : (R.L' p).flat_structure_diophantine_approximation_main_10 tendsto_to_zero_transverse_tendsto.a₀ S n J) (k : κ) (τ : L ≃ₐ[ℚ] L) (j : ℕ)
    (hf : (R.L' p).flat tendsto_to_zero_transverse_tendsto.a₀ (S k) τ j ≠ 0) : (R.L' p).exponential_threshold_diophantine_approximation_main_10 j ≤ tendsto_to_zero_transverse_tendsto.a₀ := by
  set E := R.L' p with hE
  have hη := E.g.h_eta_pos_4
  have hβ := E.g.beta_pos_x
  have hN := E.h_n1_lower_bound
  have ha0 : 0 < tendsto_to_zero_transverse_tendsto.a₀ := h.a_pos_2
  set μ := E.exponential_threshold_diophantine_approximation_main_10 j * Real.exp E.eta_times_n1_minus_one with hμ
  have h_stabilizer_in_mu : μ ∈ E.union_of_sets_for_block j := log_integral_indicator_bounds.scaled_exp_in_set E j
  have hμ0 : 0 < μ := mul_pos (mul_pos hβ (Real.exp_pos _)) (Real.exp_pos _)
  have hS : S k τ (Real.log (tendsto_to_zero_transverse_tendsto.a₀ / μ)) ≠ 0 := by
    have h1 : 1 ≤ sInf ((fun ν => S k τ (Real.log (tendsto_to_zero_transverse_tendsto.a₀ / ν))) '' E.union_of_sets_for_block j) := by
      by_contra hlt
      push_neg at hlt
      exact hf (Nat.floor_eq_zero.mpr hlt)
    have hbdd : BddBelow ((fun ν => S k τ (Real.log (tendsto_to_zero_transverse_tendsto.a₀ / ν))) '' E.union_of_sets_for_block j) :=
      ⟨0, by rintro _ ⟨ν, -, rfl⟩; exact h.nonneg k τ _⟩
    have h2 : sInf ((fun ν => S k τ (Real.log (tendsto_to_zero_transverse_tendsto.a₀ / ν))) '' E.union_of_sets_for_block j) ≤ S k τ (Real.log (tendsto_to_zero_transverse_tendsto.a₀ / μ)) :=
      csInf_le hbdd ⟨μ, h_stabilizer_in_mu, rfl⟩
    intro h0
    rw [h0] at h2
    linarith
  obtain ⟨-, hsupp⟩ := h.supp k τ _ hS
  have exp_nilpotent_intertiner : tendsto_to_zero_transverse_tendsto.a₀ * Real.exp (-Real.log (tendsto_to_zero_transverse_tendsto.a₀ / μ)) = μ := by
    have a_ne_zero : tendsto_to_zero_transverse_tendsto.a₀ ≠ 0 := ha0.ne'
    have mu_ne_zero : μ ≠ 0 := hμ0.ne'
    rw [Real.exp_neg, Real.exp_log (div_pos ha0 hμ0)]
    field_simp
  rw [exp_nilpotent_intertiner] at hsupp
  have hk : j + 1 ≤ E.alg_closure_zmod_p_unitary_approximation_setup - E.m₁ := by
    have h4 : Real.exp ((j : ℝ) * E.N₁ * E.g.η + E.eta_times_n1_minus_one) ≤ Real.exp (((E.alg_closure_zmod_p_unitary_approximation_setup - E.m₁ : ℕ) : ℝ) * E.N₁ * E.g.η) := by
      have h3 : E.g.β * Real.exp ((j : ℝ) * E.N₁ * E.g.η + E.eta_times_n1_minus_one) ≤
          E.g.β * Real.exp (((E.alg_closure_zmod_p_unitary_approximation_setup - E.m₁ : ℕ) : ℝ) * E.N₁ * E.g.η) := by
        rw [Real.exp_add, ← mul_assoc]
        exact hsupp
      exact le_of_mul_le_mul_left h3 hβ
    rw [Real.exp_le_exp] at h4
    have hl : E.eta_times_n1_minus_one = ((E.N₁ : ℝ) - 1) * E.g.η := rfl
    rw [hl] at h4
    have h5 : ((j : ℝ) * E.N₁ + (E.N₁ - 1)) * E.g.η ≤ (((E.alg_closure_zmod_p_unitary_approximation_setup - E.m₁ : ℕ) : ℝ) * E.N₁) * E.g.η := by
      linarith
    have reduction_coordinate_height_dichotomy := le_of_mul_le_mul_right h5 hη
    by_contra hlt
    push_neg at hlt
    have h7 : ((E.alg_closure_zmod_p_unitary_approximation_setup - E.m₁ : ℕ) : ℝ) ≤ j := by exact_mod_cast Nat.lt_succ_iff.mp hlt
    have hN' : (2 : ℝ) ≤ E.N₁ := by exact_mod_cast hN
    nlinarith [mul_le_mul_of_nonneg_right h7 (by linarith : (0 : ℝ) ≤ E.N₁)]
  have h_j_lt_bound : (j : ℝ) ≤ (E.alg_closure_zmod_p_unitary_approximation_setup : ℝ) - 1 - E.m₁ := by
    have z_sub_x_ne_zero : j + 1 + E.m₁ ≤ E.alg_closure_zmod_p_unitary_approximation_setup := by omega
    have h_sub_ne_zero : ((j + 1 + E.m₁ : ℕ) : ℝ) ≤ E.alg_closure_zmod_p_unitary_approximation_setup := by exact_mod_cast z_sub_x_ne_zero
    push_cast at h_sub_ne_zero
    linarith
  have valuation_bound_submodule_2 : (0 : ℝ) ≤ E.N₁ := Nat.cast_nonneg _
  have beta_norm_bound : E.g.β = R.β := R.beta_preserved p.1 p.2
  have hmono : E.exponential_threshold_diophantine_approximation_main_10 j ≤ E.g.β * Real.exp (((E.alg_closure_zmod_p_unitary_approximation_setup : ℝ) - 1 - E.m₁) * E.N₁ * E.g.η) :=
    mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_j_lt_bound valuation_bound_submodule_2) hη.le)) hβ.le
  have htop : E.g.β * Real.exp (((E.alg_closure_zmod_p_unitary_approximation_setup : ℝ) - 1 - E.m₁) * E.N₁ * E.g.η) < tendsto_to_zero_transverse_tendsto.h * tendsto_to_zero_transverse_tendsto.x := by
    rw [beta_norm_bound]
    exact R.exp_bound_x p.1 p.2
  have ha : tendsto_to_zero_transverse_tendsto.a₀ = tendsto_to_zero_transverse_tendsto.h * tendsto_to_zero_transverse_tendsto.x := rfl
  rw [ha]
  exact (hmono.trans_lt htop).le

end spectral_character_approximation.flat_function_degree
