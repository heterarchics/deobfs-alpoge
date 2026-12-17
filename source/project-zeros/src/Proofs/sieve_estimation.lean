module
public import Proofs.crt_triple_reconstruction
public import Proofs.cell_distance_bound
public import Proofs.conditional_projection_equiv
public import Proofs.weighted_integral_cone
public import Proofs.sieve_distribution_theorem
public import Proofs.sieve_frame_lower_bound
public import Proofs.decryption_error_bound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.crt_frame_approximation

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation

theorem main_sieve_estimation (hH : uniform_nonempty_property) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : main_construction_data_additive_combinatorics_sieve), isometry_on_units w.A →
    ∀ (sc : sieve_parameter_context) (g : Parameters) (S z : ℝ), approx_condition_D c sc g S z →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (N : ℕ) (a : σ → ℕ → ℝ → ℝ≥0) (q Ω : σ → ℕ)
      [∀ α, NeZero (q α)], Frame c sc g S z N a q Ω →
    ∀ (J : ∀ α, w.field_sieve_data sc (q α) (a α)) (M : σ → ℕ), (∀ α, (q α : ℝ) * (g.β * sc.T) ^ c ≤ M α) →
      (∀ α, Real.log (M α) + z ≤ sc.T / 2) →
      (∀ α (Q : ℕ) [NeZero Q], M α ≤ Q → Q ≤ M α * q α → Nonempty (w.field_sieve_data sc Q (a α))) →
    ∀ (ch : Finset σ) (q' : σ → ℕ) [∀ α, NeZero (q' α)],
      (∀ α ∈ ch, (5 : ℝ) ^ sc.n * sc.T ^ c ≤ q' α) → (∀ α ∈ ch, (q' α : ℝ) * (g.β * sc.T) ^ (2 * c) ≤ q α) →
    ∀ (ζ' : ∀ α, α ∈ ch → structure_with_cell_distance_bound w sc (q' α) (a α)),
      (∀ α (h : α ∈ ch) (X : product_finite_type → ZMod (q' α)), uniform_random_variable X →
        |norm_from_origin ((ζ' α h).Y X) ^ 2 - weighted_integral_sum_additive_combinatorics_sieve sc.n (a α) (a α)| ≤ 1 / sc.T) →
    ∀ (y : approximation_data_field_sieve_construction w (∀ k : σ × Fin N, ZMod (q k.1))) (R D o ε : ℝ),
      (∀ X : product_finite_type → ∀ k : σ × Fin N, ZMod (q k.1), uniform_random_variable X → w.approximation_sequence (y.Y X) R D o ∧
        dist (y.Y X) (w.build_mf_from_j_x N J fun k ω => X ω k) ≤ ε * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ)) →
      1 ≤ R → R ≤ sc.T → 0 ≤ D → D ≤ g.β * sc.T → 0 ≤ o → o ≤ (S ^ 10)⁻¹ → 0 ≤ ε → ε ≤ 1 →
    ∀ (m : ℕ) (Q : Fin m → Nat.Primes) (A : Fin m → Finset σ), (m : ℝ) ≤ z → Function.Injective Q →
      (∀ j, sc.T / 4 ≤ (Q j : ℝ) ∧ (Q j : ℝ) ≤ sc.T) → ∑ j, Real.log (Q j) ≤ 2 * z → (∀ j, A j ⊆ ch) →
      (∀ j, ∀ X : ∀ k : σ × Fin N, product_finite_type → ZMod (q k.1), uniform_random_variable (fun ω k => X k ω) →
        N * ∑ α ∈ A j, sum_of_integrals sc.n (a α) - 2 * ((Fintype.card σ * N : ℕ) : ℝ) * g.β / z ^ 2 ≤
          w.apply_pl_b_to_v (Q j) (w.build_mf_from_j_x N J X) (w.build_mf_scaled_t N (scaling_factor_spectral_character_approximation sc g) Ω (Q j) (A j) X)) →
    ∀ (ceiling_of_N : σ → ℕ) [∀ α, NeZero (ceiling_of_N α)], (∀ α ∈ ch, ceiling_of_N α = product_primes_containing Q A α) →
      (∀ α ∈ ch, ∀ P ∈ sc.ω.S, Nat.Coprime (ceiling_of_N α) P) →
      (∀ α ∈ ch, (ceiling_of_N α : ℝ) * q' α * (g.β * sc.T) ^ (2 * c) ≤ q α) →
    ∀ (C : product_finite_type → jacobian_chart_compatibility_lifting N ch q ceiling_of_N) (Z : product_finite_type → weight_function_bounds N ch q q'), uniform_random_variable (shifted_pair C Z) →
      w.approximation_sequence (preserves_truncation Z (pre N ch q q' ceiling_of_N y (S ^ 10).toNNReal C Z))
        (2 * R + S ^ 11 * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) * Real.log sc.T)
        (D - N * ∑ j, Real.log (Q j) * ∑ α ∈ A j, sum_of_integrals sc.n (a α) +
          ((Fintype.card σ * N : ℕ) : ℝ) * g.β * (20 * ε * sc.n * z ^ 2 + 10 / z))
        (o + 2 / sc.T) := by
  obtain ⟨combined_param, hA⟩ := sieve_distribution.main_sieve_theorem_sieve_distribution hH
  obtain ⟨tower_height_base, hB⟩ := decryption_error.main_decryption_error_bound
  refine ⟨max combined_param tower_height_base, ?_⟩
  intro c hc w hw sc g S z hmid σ _ _ N a q Ω _ hfr J M hM1 hM2 hM3 ch q' _ h_radius hypothesis_6 ζ' hζ' y R D o ε hy hR1
    valuation_compat hD1 local_cont_diff_congruence_2 h_eq_image surj_witness_3 epsilon_minus_one_mem hε2 m Q A hm hQ pair_second_component hL hA' hprim ceiling_of_N _ h_n_inl hcop h_bound_126 C Z h_param_14
  by_cases hσ : Fintype.card σ = 0
  · exact main_frame_result.main_frame_theorem c w hw sc g S z hmid σ N a q Ω hfr hσ J M hM1 hM2 hM3 ch q' h_radius hypothesis_6 ζ'
      hζ' y R D o ε hy hR1 valuation_compat hD1 local_cont_diff_congruence_2 h_eq_image surj_witness_3 epsilon_minus_one_mem hε2 m Q A hm hQ pair_second_component hL hA' hprim ceiling_of_N h_n_inl hcop h_bound_126 C Z h_param_14
  obtain ⟨R₁, D₁, hR₁, hR₁', obtain_extra_2, d1_in_erase, hap⟩ := hA c (le_of_max_le_left hc) w hw sc g S z hmid σ N a q Ω hfr
    (Nat.pos_of_ne_zero hσ) J M hM1 hM2 hM3 ch q' h_radius hypothesis_6 ζ' hζ' y R D o ε hy hR1 valuation_compat hD1 local_cont_diff_congruence_2 h_eq_image surj_witness_3 epsilon_minus_one_mem hε2
    m Q A hm hQ pair_second_component hL hA' hprim ceiling_of_N h_n_inl hcop h_bound_126 C Z h_param_14
  have hS : (1 : ℝ) ≤ S := by linarith [hmid.h_z_lower_bound, hmid.kappa_z_bound]
  have hN : (1 : ℝ) ≤ N := le_trans (one_le_pow₀ hS) hfr.n_at_least_eight
  have hcs : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hσ
  have m_le_threshold : (1 : ℝ) ≤ ((Fintype.card σ * N : ℕ) : ℝ) := by
    push_cast
    nlinarith
  have hP := hB c (le_of_max_le_right hc) w sc g S z hmid ((Fintype.card σ * N : ℕ) : ℝ) m_le_threshold Z h_param_14.snd _ R₁ D₁ _ hap hR₁ obtain_extra_2
  have hT : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have analytic_approx : 1 / (2 * sc.T) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have fiber_product_construction : ((Fintype.card σ * N : ℕ) : ℝ) * g.β * (20 * ε * sc.n * z ^ 2 + 9 / z) + ((Fintype.card σ * N : ℕ) : ℝ) * g.β / z =
      ((Fintype.card σ * N : ℕ) : ℝ) * g.β * (20 * ε * sc.n * z ^ 2 + 10 / z) := by
    ring
  refine additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.approximation_sequence.mono _ hP ?_ ?_ (le_of_eq (by ring))
  · linarith
  · linarith

end spectral_character_approximation.crt_frame_approximation
