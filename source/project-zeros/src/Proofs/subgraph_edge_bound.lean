module

public import Proofs.filtration_partial_truncation
public import Proofs.component_pairing_vanishing

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.filtration_truncation.zero_vanishing_error_bound
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exists_edge_bound_for_subgraph : ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c → ∀ F : E.filtration_data_diophantine_approximation_main_10,
    (E.A : ℝ) * inner_product_form F.B (matrix_patch F 0) ≤ E.S.b F.B (E.S.base_point (E.A • matrix_patch F 0)) := by
  refine ⟨0, fun E _ F => ?_⟩
  have h_good_regime := F.existence_of_threshold_c_top
  have h_cong_lift : chain_and_tails_property E.w E.sc E.nat_matrix_to_real E.B F.m (E.weighted_step_function F.v) :=
    ⟨h_good_regime.1, h_good_regime.2.1, E.g, E.beta_T_bounds, E.beta_times_t_le_b_2, h_good_regime.2.2.2.1⟩
  have hu0 := F.X.measurable_split_coordinates 0 (Nat.zero_le _)
  have hu1 : uniform_random_variable fun ω => ((fun i : Fin (F.S.r + 1 - 0) => F.X.X (0 + (i : ℕ)) ω), F.X.U ω) :=
    independent_family_measure.pair_independent_snd (E := fun ω (i : Fin 0) => F.X.X' (i : ℕ) ω) hu0
  have hu2 : uniform_random_variable fun ω (i : Fin (F.S.r + 1 - 0)) => F.X.X (0 + (i : ℕ)) ω :=
    independent_family_measure.indep_fst (E' := F.X.U) hu1
  have hu3 := (indep_pi_iff
    (E := fun (i : Fin (F.S.r + 1 - 0)) ω => F.X.X (0 + (i : ℕ)) ω)).1 hu2 |>.1 ⟨0, by omega⟩
  have hunif : uniform_random_variable (F.X.X 0) := by simpa using hu3
  have hn : is_nonpositive_on_special_set F.B := E.ℛ.apply_satisfies (F.X.X 0) h_cong_lift h_good_regime.2.2.2.2 hunif
  have hB : F.B.step_mean = 0 := component_vanishing_pairing.component_vanishes_component_vanishing_pairing E.w.toExt hn
  have key := (E.S.pair_equiv_fin_mul.inner_product_and_distance_inequality F.B (E.A • matrix_patch F 0)).1
  rw [component_vanishing_pairing.pairing_invariant_when_component_zero E.w.toExt hB, inner_smul_right_normed_cone_structure] at key
  exact key

end spectral_character_approximation.main_structure_spectral_character_approximation.filtration_truncation.zero_vanishing_error_bound

end
