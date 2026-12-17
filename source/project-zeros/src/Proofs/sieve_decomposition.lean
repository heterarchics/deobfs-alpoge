module

public import Proofs.weight_profile_sieve
public import Proofs.frequency_window_major_arc
public import Proofs.siegel_lemma_conditions
public import Proofs.sieve_certificate
public import Proofs.galois_field_instances
public import Proofs.complexity_bound_proof
public import Proofs.sieve_existence_statement
public import Proofs.log_bound_estimate
public import Proofs.parameter_threshold_bounds
public import Proofs.structured_object_existence_3
public import Proofs.sieve_solution_extension

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_construction_estimates

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.subexponential_matrix

open Classical

theorem main_decomposition_existence_sieve_construction_estimates (hH : uniform_nonempty_property) (hT : spectral_character_approximation.pairing_pattern_structure.main_complexity_bound_statement) (hF : spectral_character_approximation.Filter.main_existence_statement_sieve_constructions) :
    ∃ (h_threshold : ℕ) (C₁ : ℝ), ∀ ce : ℕ, h_threshold ≤ ce → ∀ β cp : ℝ, 0 < β → β ≤ 1 / 500 → 0 < cp →
    ∃ C : ℝ, 1 ≤ C ∧ ∀ ϑ A₁ : ℝ, 0 < ϑ → 20 ≤ A₁ → ∃ A' h₀ : ℝ, 0 < h₀ ∧ ∀ a : ℝ,
    ∃ (a' : ℝ) (c : ℕ), ∀ B : ℝ, ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    ∀ η : ℝ, x ^ (-a) ≤ η → η ≤ x ^ (-h₀) →
    ∀ n : ℕ, x ^ ϑ ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) → ∀ m : ℕ, cp * n ≤ m → m ≤ n →
    ∀ (Λ : Type) [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] (f : Λ → ℤ → ℕ) (e₀ side : ℕ),
      (Fintype.card Λ : ℝ) ≤ x ^ a → parameter_conditions η f → major_minor_arc_condition cp m η f → (∀ ℓ k, f ℓ k ≤ m) →
      (n : ℝ) * Real.log x ^ 3 ≤ side → (side : ℝ) ≤ 2 * n * Real.log x ^ 3 → e₀ ≤ side →
    ∃ N₁ eq eq₁ : ℕ, 1 ≤ N₁ ∧ (N₁ : ℝ) ≤ x ^ a' ∧ eq₁ ≤ eq ∧ eq ≤ side ∧
      (side : ℝ) - eq ≤ C * n ∧ (eq : ℝ) - eq₁ ≤ C * n ∧
    ∀ (w : main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (h E ρ o ε U δ : ℝ), sieve_bootstrap_existence.sieve_certificate_structure ce c B x sc h → sc.n = n →
      0 ≤ E → E ≤ (n : ℝ) ^ 3 → ρ ≤ x ^ a →
      sc.T ^ (1 / 1000 : ℝ) / 4 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
      0 ≤ o → o ≤ sc.T ^ (-(7 / 10 : ℝ)) → 0 ≤ ε → ε ≤ (n : ℝ) ^ (-C₁) → 0 ≤ δ → δ ≤ x ^ (-A') →
      existence_of_struct_with_lwe_rounding_property w sc h η m f (fun s => if s = 0 then e₀ else side) E ρ o ε (3 * sc.n * Real.log sc.Y) U δ →
    ∃ S : weight_structure_sieve_construction_estimates w sc h η β ⌊cp * m / 2⌋₊ (constrained_pair_type m ⌊cp * m / 2⌋₊ Λ × Fin N₁) (2 ^ eq) (2 ^ eq₁)
        (composed_weight_profile f) ⌊Real.log (x ^ (-A₁)) / η⌋
        (h * total_weight_sum η m ⌊cp * m / 2⌋₊ N₁ f * (eq * Real.log 2) +
          C * h * Fintype.card (extended_index_type_sieve_construction_estimates m ⌊cp * m / 2⌋₊ Λ N₁) * (E + n ^ 2))
        (x * Real.sqrt (Fintype.card (extended_index_type_sieve_construction_estimates m ⌊cp * m / 2⌋₊ Λ N₁)))
        (sc.T ^ (-(13 / 20 : ℝ)))
        (Real.sqrt (C * ⌊cp * m / 2⌋₊ * Fintype.card (extended_index_type_sieve_construction_estimates m ⌊cp * m / 2⌋₊ Λ N₁)))
        (3 * sc.n * Real.log sc.Y) (U / 2) (C * δ + x ^ (-(A₁ / 3))) (x ^ (-(A₁ / 3)))
        (sc.T ^ (1 / 1000 : ℝ)) (sc.T ^ (1 / 100 : ℝ)) (sc.T ^ (-(1 / 2 : ℝ))),
      ∃ ζ : ∀ α : extended_index_type_sieve_construction_estimates m ⌊cp * m / 2⌋₊ Λ N₁, structure_with_cell_distance_bound w sc (2 ^ eq) ((composed_weight_profile f α).iterative_join h η),
        (∀ α, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main (ζ α)) ∧
        corner_distance_structure S.y (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction)
          ((C * ε + x ^ (-(A₁ / 3))) * Real.sqrt (Fintype.card (extended_index_type_sieve_construction_estimates m ⌊cp * m / 2⌋₊ Λ N₁))) := by
  obtain ⟨h_composite_bound_3, hW⟩ := main_existence_framework.existence_of_structured_object_with_bounds hH hT
  refine ⟨h_composite_bound_3, 2, fun ce hce β cp hβ one_le_exp_beta hcp => ?_⟩
  obtain ⟨composite_bound_approximation_framework, h_extend_w, hW⟩ := hW ce hce cp hcp
  obtain ⟨galois_orbit_finiteness_2, hCf, hN⟩ := main_existence_framework.main_existence_theorem_main_existence_framework_2_2 composite_bound_approximation_framework h_extend_w cp hcp
  refine ⟨galois_orbit_finiteness_2, hCf, fun ϑ A₁ h_threshold_pos hA₁ => ?_⟩
  obtain ⟨power_of_two_bound_approximation_framework, hW⟩ := hW (A₁ + 4) (by linarith)
  refine ⟨0, 4, by norm_num, fun a => ?_⟩
  obtain ⟨a', c, hcc, hN⟩ := hN ϑ A₁ h_threshold_pos hA₁ power_of_two_bound_approximation_framework a
  refine ⟨a', c, fun B => ?_⟩
  obtain ⟨x₀, hx₀, hN⟩ := hN B
  refine ⟨x₀, fun x hx η eta_le_one h_lift_solution n hn1 hn2 m hm1 exponential_inverse_for_level_two Λ _ _ _ f e₀ side hΛ intro_hypothesis_6 exponential_growth_cond hfm hs1 pfaffian_as_determinant_of_submatrix he₀ => ?_⟩
  obtain ⟨N₀, κ, N', N'', eq', e₁, e₁', eq₂, e₃, hp_decomp, h_witness_76, subgroup_exists, real_param, hN1, h_descent_approx, h_bound_17, e_prime_bound, growth_bound, h_bound_93, hN⟩ :=
    hN x hx η eta_le_one h_lift_solution n hn1 hn2 m hm1 exponential_inverse_for_level_two (Fintype.card Λ) Fintype.card_pos hΛ side hs1 pfaffian_as_determinant_of_submatrix
  refine ⟨N₀ * κ * N' * N'', eq₂, e₃, hN1, h_descent_approx, h_bound_17, e_prime_bound, growth_bound, h_bound_93, ?_⟩
  intro w sc h E ρ o ε U δ hS hn h_e_eq_zero hE hρ extension_defect threshold_bound_indexing_construction h_o_nonneg ho hε0 hε h_delta_nonneg_3 _ term_kgdqez
  have hx1 : (1 : ℝ) ≤ x := hx₀.trans hx
  have hnum := hN sc.T h sc.Y E ρ o ε U δ hS.sc_T_lower_bound hS.t_pow_le_h (log_bound hS (by linarith)) hS.log_y_bound_4 (main_existence_framework.Y_at_least_one_additive_combinatorics_sieve hS) h_e_eq_zero hE hρ
    h_o_nonneg ho hε0 hε h_delta_nonneg_3 extension_defect threshold_bound_indexing_construction
  exact hW c galois_orbit_finiteness_2 A₁ β B x η n m Λ f e₀ side eq' e₁ e₁' eq₂ e₃ N₀ κ N' N'' hp_decomp h_witness_76 subgroup_exists real_param w sc h E ρ o ε U δ hcc hS
    hn hβ one_le_exp_beta intro_hypothesis_6 exponential_growth_cond hfm he₀ h_e_eq_zero hε0 h_delta_nonneg_3 h_o_nonneg hnum term_kgdqez

end spectral_character_approximation.sieve_construction_estimates
