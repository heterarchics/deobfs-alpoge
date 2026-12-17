module
public import Proofs.weighted_sum_distributivity
public import Proofs.concentration_bounds
public import Proofs.energy_residual_bounds
public import Proofs.spectral_approximation_bounds
public import Proofs.modulus_family_selector

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.approximation_bounds_existence.norm_subadditivity_existence
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem subadditivity_of_seminorm {E : main_structure_spectral_character_approximation L} (x y : E.w.W.M.F) : norm_from_origin (x ⊞₂ y) ≤ norm_from_origin x + norm_from_origin y := by
  have h1 : dist (x ⊞₂ y) x = norm_from_origin y := by
    rw [dist_comm]
    exact normed_smul_metric_space.dist_op_right x y
  have h2 := dist_triangle (x ⊞₂ y) x 0
  change dist (x ⊞₂ y) 0 ≤ dist x 0 + norm_from_origin y
  linarith

theorem norm_finite_sum_le_sum_norms {E : main_structure_spectral_character_approximation L} {ι : Type} (s : Finset ι) (u : ι → E.w.W.M.F) :
    norm_from_origin (span_of_finset_pairwise s u) ≤ ∑ i ∈ s, norm_from_origin (u i) := by
  unfold span_of_finset_pairwise
  rw [← Finset.sum_map_toList]
  generalize s.toList = l
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (subadditivity_of_seminorm _ _).trans (by linarith)

theorem finsum_empty_is_zero {E : main_structure_spectral_character_approximation L} (u : Empty → E.w.W.M.F) : span_of_finset_pairwise Finset.univ u = 0 := by
  simp [span_of_finset_pairwise]

theorem norm_unit_sum_eq_value {E : main_structure_spectral_character_approximation L} (u : Unit → E.w.W.M.F) : span_of_finset_pairwise Finset.univ u = u () := by
  simp [span_of_finset_pairwise]

theorem mk_renaming_perm : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c → ∀ F : E.construction_parameters_structure, (F.M : ℝ) ≤ E.Z ^ κ →
    ∀ w : Fin F.M → ℝ≥0, w ≤ 1 → E.stewart_theorem_identity (F.idempotent_decomposition_properties w) ∧ (F.idempotent_decomposition_properties w).step_mean = 0 ∧ norm_from_origin (F.idempotent_decomposition_properties w) ≤ E.Z ^ (κ + 1) := by
  intro κ
  obtain ⟨c₁, h₁⟩ := spectral_character_approximation.equidistribution_approximation_bounds.convex_combination_bound_diophantine_approximation_main_10 (L := L) κ
  obtain ⟨c₂, h₂⟩ := approximation_parameter_bounds.main_approximation_existence_approximation_parameter_bounds (L := L)
  obtain ⟨c₃, h₃⟩ := spectral_character_approximation.main_structure_spectral_character_approximation.exists_multi_dimensional_residual_bound (L := L) 0
  refine ⟨max c₁ (max c₂ c₃), fun E hE F hM w hw => ?_⟩
  have h_approx_condition : E.valid_encoding_structure_conditional_midpoint_protocol c₁ := hE.mono (le_max_left _ _)
  have h_prob_indep_bound_5 : E.valid_encoding_structure_conditional_midpoint_protocol c₂ := hE.mono (le_trans (le_max_left _ _) (le_max_right _ _))
  have w_unipotent : E.valid_encoding_structure_conditional_midpoint_protocol c₃ := hE.mono (le_trans (le_max_right _ _) (le_max_right _ _))
  have one_point_weighted_sum_probabilistic_independence_bounds : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.lower_bound_z
  have h_good_regime : E.parameter_size_constraints_complexity_degree_bounds F.m F.c F.q := (h₂ E h_prob_indep_bound_5 F).1 F.c (by simp) F.q (by simp)
  have hU : ∀ k, uniform_random_variable (E.add_mod_q F.X (F.is_bounded_element_bounded_integer_matrix_constructions k)) := (modulus_family_selector.family_selector_properties F).2.2.1
  have hT : E.stewart_theorem_identity (F.idempotent_decomposition_properties w) := by
    have h := h₁ E h_approx_condition (ν := Fin F.M) (μ := Empty) F.m (fun _ => F.c) (fun _ => F.q)
      (fun k => E.add_mod_q F.X (F.is_bounded_element_bounded_integer_matrix_constructions k)) (fun _ => PUnit) (fun j => j.elim) w (fun _ => 0)
      (by simpa using hM) (by simp; positivity) (fun _ => h_good_regime) hU (fun j => j.elim) (fun j => j.elim)
      (fun k => hw k) (fun j => j.elim)
    rw [finsum_empty_is_zero, op_zero_right] at h
    exact h
  refine ⟨hT, hT.1.1, ?_⟩
  have h_pair_elim : ∀ k, norm_from_origin (F.indexed_c k) ≤ E.Z := by
    intro k
    have h := h₃ E w_unipotent (ν := Unit) F.m (fun _ => F.c) (fun _ => F.q) (fun _ => E.add_mod_q F.X (F.is_bounded_element_bounded_integer_matrix_constructions k))
      (by simp) (fun _ => h_good_regime) (fun _ => hU k)
    simpa [main_structure_spectral_character_approximation.product_construction_diophantine_approximation_main_10, norm_unit_sum_eq_value, construction_parameters_structure.indexed_c] using h
  calc norm_from_origin (F.idempotent_decomposition_properties w) ≤ ∑ k, norm_from_origin (w k • F.indexed_c k) := norm_finite_sum_le_sum_norms _ _
    _ ≤ ∑ _k : Fin F.M, E.Z := by
        gcongr with k
        rw [norm_smul_nnreal]
        have hwk : (w k : ℝ) ≤ 1 := by exact_mod_cast hw k
        have hn := norm_nonneg_normed_cone_structure_3 (F.indexed_c k)
        nlinarith [h_pair_elim k, (w k).2]
    _ = F.M * E.Z := by simp
    _ ≤ E.Z ^ κ * E.Z := by gcongr
    _ = E.Z ^ (κ + 1) := by ring

end spectral_character_approximation.main_structure_spectral_character_approximation.approximation_bounds_existence.norm_subadditivity_existence

end
