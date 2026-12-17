module

public import Proofs.box_lift_integral_sums
public import Proofs.cell_distance_bound
public import Proofs.sieve_weighted_measure
public import Proofs.additive_combinatorics_sieve_11
public import Proofs.multidim_sieve_data
public import Proofs.schedule_enlargement
public import Proofs.multidimensional_sieve_bounds
public import Proofs.additive_sieve_properties

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.global_zeta_properties.sieve_equidistribution_uniqueness

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.global_zeta_properties

theorem main_uniqueness_bound (hS : uniform_nonempty_property) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), main_hypothesis_bundle_main_sieve_estimate c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_pl_type σ : Type} [Fintype Pl] [Fintype h_pl_type] [Fintype σ] [DecidableEq σ] (e : root_continuity_and_factorization Pl h_pl_type σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      sieve_data_structure_multidimensional_sieve c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.field_sieve_data sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
      ∀ (Q' : σ → ℕ) [∀ α, NeZero (Q' α)], sieve_data_structure_multidimensional_sieve c sc g e st m l L q₀ N Q' H →
        ∀ J' : ∀ α, w.field_sieve_data sc (Q' α) (st α),
          matrix_word_data.corner_distance_structure (step_intersection e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) u N)
            (step_intersection e (fun α => (J' α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) u N) (sc.T ^ c₁)⁻¹ := by
  obtain ⟨cN, hN⟩ := approximation_transfer_multidimensional_sieve hS c₁
  obtain ⟨mod_Mprime_lift, hC⟩ := existence_enlarged_schedule_for_large_c hS (cN + 1) (by omega)
  refine ⟨max cN mod_Mprime_lift, fun c hc w sc g hR hG Pl h_pl_type σ _ _ _ _ e st m l L q₀ N Q _ _ H h_set_eq_singleton J u hu Q' _ field_membership_set_eq J' => ?_⟩
  obtain ⟨sc₂, Q₂, hQ₂, J₂, hω, hn, hlo, hY, hT, he, hG₂, hτ, hR₂, exp_nilpotent_intertiner, nonvanishing_log_representation, sieve_nonzero_cond⟩ :=
    hC c (le_of_max_le_right hc) w sc g hR hG e st m l L q₀ N Q H h_set_eq_singleton
  have hR₂' : main_hypothesis_bundle_main_sieve_estimate cN sc₂ g := additive_combinatorics_sieve.main_hypothesis_bundle_main_sieve_estimate.mono (by omega) hR₂
  have hle : ∀ (P : σ → ℕ) [∀ α, NeZero (P α)], sieve_data_structure_multidimensional_sieve c sc g e st m l L q₀ N P H →
      ∀ α, (P α : ℝ) * sc.T ^ c ≤ Q₂ α := by
    intro P _ hP α
    have hpos : (0 : ℝ) < P α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (P α))
    have h_subset_span : (P α : ℝ) ≤ Real.exp (sc.T / 100) := by
      rw [← Real.exp_log hpos]; exact Real.exp_le_exp.mpr (hP.log_q_bound_4 α)
    have valuation_subring_integral : (0 : ℝ) ≤ sc.T ^ c := pow_nonneg (by linarith [sc.sc_T_lower_bound]) c
    exact (mul_le_mul_of_nonneg_right h_subset_span valuation_subring_integral).trans (exp_nilpotent_intertiner α)
  have h1 := hN c (le_of_max_le_left hc) w sc g hR hG e st m l L q₀ N Q H h_set_eq_singleton J u hu sc₂ Q₂ J₂
    hω hn hlo hY hT he hG₂ hτ hR₂' (hle Q h_set_eq_singleton) nonvanishing_log_representation sieve_nonzero_cond
  have h2 := hN c (le_of_max_le_left hc) w sc g hR hG e st m l L q₀ N Q' H field_membership_set_eq J' u hu sc₂ Q₂ J₂
    hω hn hlo hY hT he hG₂ hτ hR₂' (hle Q' field_membership_set_eq) nonvanishing_log_representation sieve_nonzero_cond
  intro X hX
  calc dist _ _ ≤ dist ((step_intersection e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) u N).Y X)
          ((step_intersection e (fun α => (J₂ α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) u N).Y X) +
        dist ((step_intersection e (fun α => (J' α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) u N).Y X)
          ((step_intersection e (fun α => (J₂ α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) u N).Y X) := dist_triangle_right _ _ _
    _ ≤ (sc.T ^ c₁)⁻¹ / 2 + (sc.T ^ c₁)⁻¹ / 2 := add_le_add (h1 X hX) (h2 X hX)
    _ = (sc.T ^ c₁)⁻¹ := by ring

end spectral_character_approximation.global_zeta_properties.sieve_equidistribution_uniqueness
