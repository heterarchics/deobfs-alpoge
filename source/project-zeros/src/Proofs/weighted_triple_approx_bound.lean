module

public import Proofs.conditional_expectation_tail
public import Proofs.filtration_fiber_cardinality_bounds
public import Proofs.diophantine_approximation_stability

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.corrected_maps_and_height_bounds.extension_existence_and_fiber_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {E : main_structure_spectral_character_approximation L}

private theorem exists_c_bounding_extension : ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c → ∀ F : E.filtration_data_diophantine_approximation_main_10,
    choice_admissibility E.w.toExt E.sc.T F.B := by
  obtain ⟨c, hc⟩ := convex_combination_bound_diophantine_approximation_main_10 (L := L) 0
  refine ⟨c, fun E hE F => ?_⟩
  have hu0 := F.X.measurable_split_coordinates 0 (Nat.zero_le _)
  have hu1 : uniform_random_variable fun ω => ((fun i : Fin (F.S.r + 1 - 0) => F.X.X (0 + (i : ℕ)) ω), F.X.U ω) :=
    independent_family_measure.pair_independent_snd (E := fun ω (i : Fin 0) => F.X.X' (i : ℕ) ω) hu0
  have hu2 : uniform_random_variable fun ω (i : Fin (F.S.r + 1 - 0)) => F.X.X (0 + (i : ℕ)) ω :=
    independent_family_measure.indep_fst (E' := F.X.U) hu1
  have hu3 := (indep_pi_iff
    (E := fun (i : Fin (F.S.r + 1 - 0)) ω => F.X.X (0 + (i : ℕ)) ω)).1 hu2 |>.1 ⟨0, by omega⟩
  have h_log_height_nonneg_4 : uniform_random_variable (F.X.X 0) := by simpa using hu3
  have h := hc E hE (ν := Unit) (μ := Fin 0) F.m (fun _ => E.weighted_step_function F.v) (fun _ => F.S.N 0)
    (fun _ => F.X.X 0) (fun _ => Unit) (fun _ _ => ()) (fun _ => 1) (fun _ => 0)
    (by simp) (by simp) (fun _ => F.existence_of_threshold_c_top) (fun _ => h_log_height_nonneg_4) (fun j => j.elim0) (fun j => j.elim0)
    (fun _ => le_refl _) (fun _ => zero_le_one)
  simpa [span_of_finset_pairwise, filtration_data_diophantine_approximation_main_10.B] using h.1

theorem small (hH : field_galois_approximation.uniform_nonempty_property L) : ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c → ∀ F : E.filtration_data_diophantine_approximation_main_10,
    choice_admissibility E.w.toExt E.sc.T F.B ∧ ∀ j < F.S.r, choice_admissibility E.w.toExt E.sc.T (wt F j) := by
  obtain ⟨c₁, h₁⟩ := exists_c_bounding_extension (L := L)
  obtain ⟨c₂, h₂⟩ := partition_equidistribution.exists_extension_property_filtration_and_fiber_cardinality_bounds hH
  exact ⟨max c₁ c₂, fun E hE F =>
    ⟨h₁ E (hE.mono (le_max_left _ _)) F, h₂ E (hE.mono (le_max_right _ _)) F⟩⟩

end spectral_character_approximation.main_structure_spectral_character_approximation.corrected_maps_and_height_bounds.extension_existence_and_fiber_construction

end
