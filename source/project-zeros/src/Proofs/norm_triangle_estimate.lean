module

public import Proofs.sieve_construction
public import Proofs.bounded_automorphism_family
public import Proofs.field_degree_bound
public import Proofs.diophantine_approximation_stability

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.sieve_construction_and_bounds.filtration_vanishing_and_bilinear_bound
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem norm_eq_dist_to_zero_norm_automorphism_bounds {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] (x : X) :
    norm_from_origin x = dist x 0 := by
  have h := dist_op_right (0 : X) x
  rw [midpoint_zero_left] at h
  rw [← h, dist_comm]

private theorem norm_triangle_ineq_norm_automorphism_bounds {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] (x y : X) :
    norm_from_origin (x ⊞₂ y) ≤ norm_from_origin x + norm_from_origin y := by
  have h := op_lipschitz x y (0 : X) 0
  rw [op_zero_right] at h
  simpa only [norm_eq_dist_to_zero_norm_automorphism_bounds] using h

private theorem finite_sum_zero_eq_zero {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {ι : Type} (s : Finset ι) :
    span_of_finset_pairwise s (fun _ => (0 : X)) = 0 := by
  unfold span_of_finset_pairwise
  generalize s.toList = l
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.map_cons, List.foldr_cons, ih, op_zero_right]

private theorem norm_finite_sum_le_sum_norm {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {ι : Type}
    (s : Finset ι) (u : ι → X) : norm_from_origin (span_of_finset_pairwise s u) ≤ ∑ i ∈ s, norm_from_origin (u i) := by
  have h := dist_weighted_avg_le_sum_dist s u (fun _ => (0 : X))
  rw [finite_sum_zero_eq_zero] at h
  simpa only [norm_eq_dist_to_zero_norm_automorphism_bounds] using h

theorem main_estimate_bound_norm_automorphism_bounds : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c → ∀ F : E.construction_parameters_structure, (F.M : ℝ) ≤ E.Z ^ κ →
    ∀ X₀ : product_finite_type → vec_mod_q E.w.D F.q, uniform_random_variable (fun ω => (X₀ ω, fun k => F.is_bounded_element_bounded_integer_matrix_constructions k ω)) →
      norm_from_origin (sieve_with_X0_def F X₀) ≤ 2 * E.Z ^ κ * E.sc.T := by
  intro κ
  obtain ⟨c₁, hc₁⟩ := filtration_vanishing_and_bilinear_bound.property_q1_holds (L := L)
  obtain ⟨c₂, hc₂⟩ := spectral_character_approximation.main_structure_spectral_character_approximation.convex_combination_bound_diophantine_approximation_main_10 (L := L) κ
  refine ⟨c₁ + c₂, ?_⟩
  intro E hE F hM X₀ hU
  classical
  have hq₁ : spectral_character_approximation.is_admissible_packing E.w E.sc F.m F.q₁ := hc₁ E (hE.mono (by omega)) F
  have h_x_nonneg : uniform_random_variable X₀ := independent_family_measure.indep_fst (E := X₀) (E' := fun ω k => F.is_bounded_element_bounded_integer_matrix_constructions k ω) hU
  have hXs : uniform_random_variable (fun ω k => F.is_bounded_element_bounded_integer_matrix_constructions k ω) := independent_family_measure.pair_independent_snd (E := X₀) (E' := fun ω k => F.is_bounded_element_bounded_integer_matrix_constructions k ω) hU
  have four_k_eq : ∀ k, uniform_random_variable (F.is_bounded_element_bounded_integer_matrix_constructions k) := ((indep_pi_iff (E := F.is_bounded_element_bounded_integer_matrix_constructions)).mp hXs).1
  have hM1 : (1 : ℝ) ≤ F.M := by exact_mod_cast F.one_le_m_plus_one
  have jac_det_field : (1 : ℝ) ≤ E.Z ^ κ := hM1.trans hM
  have hrd : ∀ (q : ℕ) [NeZero q] (X : product_finite_type → vec_mod_q E.w.D q), spectral_character_approximation.is_admissible_packing E.w E.sc F.m q → uniform_random_variable X →
      norm_from_origin (E.ℛ.sieve_map_definition F.y q X) ≤ E.sc.T := by
    intro q _ X hq hX
    have h := hc₂ E (hE.mono (by omega)) (ν := Unit) (μ := Empty) F.m (fun _ => F.y) (fun _ => q)
      (fun _ => X) (fun _ => Unit) (fun j => j.elim) (fun _ => 1) (fun j => j.elim)
      (by simpa using jac_det_field) (by simpa using zero_le_one.trans jac_det_field)
      (fun _ => ⟨F.m_ge_one, F.m_le_n, F.m_le_z, filtration_vanishing_and_bilinear_bound.bounded_automorphism_family_at_y F, hq⟩)
      (fun _ => hX) (fun j => j.elim) (fun j => j.elim) (fun _ => le_rfl) (fun j => j.elim)
    have h' : E.stewart_theorem_identity (E.ℛ.sieve_map_definition F.y q X) := by
      simpa [span_of_finset_pairwise] using h
    exact h'.1.2
  have hy₀ : norm_from_origin (E.ℛ.sieve_map_definition F.y F.q X₀) ≤ E.sc.T := hrd F.q X₀ F.adm h_x_nonneg
  have unique_derivation_implies_homogeneous_irreducibility : norm_from_origin F.Y_sum_component ≤ F.M * E.sc.T := by
    show norm_from_origin (span_of_finset_pairwise Finset.univ fun k => E.ℛ.sieve_map_definition F.y F.q₁ (F.is_bounded_element_bounded_integer_matrix_constructions k)) ≤ F.M * E.sc.T
    refine (norm_finite_sum_le_sum_norm _ _).trans ?_
    calc ∑ k : Fin F.M, norm_from_origin (E.ℛ.sieve_map_definition F.y F.q₁ (F.is_bounded_element_bounded_integer_matrix_constructions k)) ≤ ∑ _k : Fin F.M, E.sc.T :=
          Finset.sum_le_sum fun k _ => hrd F.q₁ (F.is_bounded_element_bounded_integer_matrix_constructions k) hq₁ (four_k_eq k)
      _ = F.M * E.sc.T := by simp
  have valuation_subring_integral : 0 ≤ E.sc.T :=
    (show 0 ≤ norm_from_origin (E.ℛ.sieve_map_definition F.y F.q X₀) by rw [norm_eq_dist_to_zero_norm_automorphism_bounds]; exact dist_nonneg).trans hy₀
  calc norm_from_origin (sieve_with_X0_def F X₀) ≤ norm_from_origin (E.ℛ.sieve_map_definition F.y F.q X₀) + norm_from_origin F.Y_sum_component := norm_triangle_ineq_norm_automorphism_bounds _ _
    _ ≤ E.sc.T + F.M * E.sc.T := add_le_add hy₀ unique_derivation_implies_homogeneous_irreducibility
    _ = (F.M + 1) * E.sc.T := by ring
    _ ≤ 2 * E.Z ^ κ * E.sc.T := mul_le_mul_of_nonneg_right (by linarith) valuation_subring_integral

end spectral_character_approximation.main_structure_spectral_character_approximation.sieve_construction_and_bounds.filtration_vanishing_and_bilinear_bound

end
