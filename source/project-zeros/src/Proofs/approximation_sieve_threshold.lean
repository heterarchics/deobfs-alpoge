module

public import Proofs.box_lift_integral_sums
public import Proofs.cell_distance_bound
public import Proofs.sieve_weighted_measure
public import Proofs.additive_combinatorics_sieve_11
public import Proofs.multidim_sieve_data
public import Proofs.schedule_enlargement
public import Proofs.pairwise_approximation

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.global_zeta_properties.sieve_measure_decay_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.global_zeta_properties

theorem main_approximation_existence_sieve_measure_decay_bounds (hS : uniform_nonempty_property) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), main_hypothesis_bundle_main_sieve_estimate c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_pl_type σ : Type} [Fintype Pl] [Fintype h_pl_type] [Fintype σ] [DecidableEq σ] (e : root_continuity_and_factorization Pl h_pl_type σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      sieve_data_structure_multidimensional_sieve c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.field_sieve_data sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
      ∀ (B' : product_finite_type → Box Q) (Z : product_finite_type → Box N), uniform_random_variable (shifted_pair B' Z) →
        ∃ (Q₂ : σ → ℕ) (_ : ∀ α, NeZero (Q₂ α)) (D : product_finite_type → Box Q₂) (a₂ : w.A.M.F),
          uniform_random_variable (fun o => (B' o, Z o, D o)) ∧ a₂.step_mean = 0 ∧
          stabilizer_of_coloring (shifted_pair (fun o => D o + (fun α => ((B' o α).val : ZMod (Q₂ α)))) Z) a₂ ∧
          dist ((lift_zmod_to_box e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) u).Y (fun o => zmod_shift_add (B' o) (Z o)) ⊞₂
              kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant D) (a₂ ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant D) ≤ (sc.T ^ c₁)⁻¹ := by
  obtain ⟨cS, hN⟩ := spectral_character_approximation.global_zeta_properties.pairwise_approximation.main_approximation_bound_pairwise_approximation hS c₁
  obtain ⟨mod_Mprime_lift, hC⟩ := spectral_character_approximation.global_zeta_properties.existence_enlarged_schedule_for_large_c hS (max cS 1) (le_max_right _ _)
  refine ⟨max cS mod_Mprime_lift, fun c hc w sc g hR hG Pl h_pl_type σ _ _ _ _ e st m l L q₀ N Q _ _ H h_set_eq_singleton J u hu B' Z h_omega_bound_2 => ?_⟩
  obtain ⟨sc₂, Q₂, hQ₂, J₂, hω, hn, hlo, hY, hT, he, hG₂, hτ, hR₂, exp_nilpotent_intertiner, nonvanishing_log_representation, sieve_nonzero_cond⟩ :=
    hC c (le_of_max_le_right hc) w sc g hR hG e st m l L q₀ N Q H h_set_eq_singleton
  have hle : ∀ α, (Q α : ℝ) * sc.T ^ c ≤ Q₂ α := by
    intro α
    have hpos : (0 : ℝ) < Q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q α))
    have h_subset_span : (Q α : ℝ) ≤ Real.exp (sc.T / 100) := by
      rw [← Real.exp_log hpos]; exact Real.exp_le_exp.mpr (h_set_eq_singleton.log_q_bound_4 α)
    have valuation_subring_integral : (0 : ℝ) ≤ sc.T ^ c := pow_nonneg (by linarith [sc.sc_T_lower_bound]) c
    exact (mul_le_mul_of_nonneg_right h_subset_span valuation_subring_integral).trans (exp_nilpotent_intertiner α)
  obtain ⟨D, hD, d_is_integral⟩ := exists_independent_rename (Box Q₂) h_omega_bound_2.1
  have hP : uniform_random_variable (shifted_pair D (shifted_pair B' Z)) := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hD, h_omega_bound_2, d_is_integral⟩
  have hU : uniform_random_variable (fun o => (B' o, Z o, D o)) :=
    hP.comp (equiv_is_valid ((Equiv.prodComm _ _).trans (Equiv.prodAssoc _ _ _)))
  have h_approx_cond_14 := Indep.rel_update hD d_is_integral
    (fun fin2_to_int_embedding : Box Q × Box N => Equiv.addRight (fun α => ((fin2_to_int_embedding.1 α).val : ZMod (Q₂ α))))
  have hV : uniform_random_variable (shifted_pair (fun o => D o + fun α => ((B' o α).val : ZMod (Q₂ α))) Z) :=
    indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨h_approx_cond_14.1, independent_family_measure.pair_independent_snd h_omega_bound_2,
      Indep.mono h_approx_cond_14.2 (independent_family_measure.indep_self _) (independent_family_measure.loc_composed_measurable (shifted_pair B' Z) (fun fin2_to_int_embedding : Box Q × Box N => fin2_to_int_embedding.2))⟩
  have hW : uniform_random_variable (fun o => zmod_shift_add (D o + fun α => ((B' o α).val : ZMod (Q₂ α))) (Z o)) :=
    hV.comp box_pair_to_product_map
  refine ⟨Q₂, hQ₂, D, (lift_zmod_to_box e (fun α => (J₂ α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) u).Y
    (fun o => zmod_shift_add (D o + fun α => ((B' o α).val : ZMod (Q₂ α))) (Z o)), hU,
    (lift_zmod_to_box e (fun α => (J₂ α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) u).mean _ hW, ?_, ?_⟩
  · exact stabilizer_of_coloring.mono ((lift_zmod_to_box e (fun α => (J₂ α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) u).fix _ hW)
      (fun o o' h => congrArg (fun p : Box Q₂ × Box N => zmod_shift_add p.1 p.2) h)
  · exact hN c (le_of_max_le_left hc) w sc g hR hG e st m l L q₀ N Q H h_set_eq_singleton J u hu sc₂ Q₂ J₂
      hω hn hlo hY hT he hG₂ hτ (max cS 1) (le_max_left _ _) hR₂ hle nonvanishing_log_representation sieve_nonzero_cond B' Z D hU

end spectral_character_approximation.global_zeta_properties.sieve_measure_decay_bounds
