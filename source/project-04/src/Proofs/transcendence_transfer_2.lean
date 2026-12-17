import Proofs.sieve_approximation_implications
import Proofs.normed_cone_structure_laws

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.homogeneous_eval_membership_relation.approximation_transfer_3.additivity_close_pair_transcendence
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.E bounded_height_framework.E.homogeneous_eval_membership_relation

theorem additivity_under_sum_from_hypothesis (hT : transcendence_height_bounds) : additivity_close_pair_transcendence := by
  intro A d n S σ _ _ Z w y e p m w' y' e' m' h h' hy hy'
  obtain ⟨B, hB, hw⟩ := h
  obtain ⟨B', hB', hw'⟩ := h'
  obtain ⟨C, hC, hc⟩ := hT S y y' hy hy'
  refine ⟨B ∪ B' ∪ C, ?_, fun P hP theta_in_nonunits E hE => ?_⟩
  · have h1 := Finset.card_union_le (B ∪ B') C
    have h2 := Finset.card_union_le B B'
    have h3 : ((B ∪ B' ∪ C).card : ℝ) ≤ (B.card : ℝ) + B'.card + C.card := by
      exact_mod_cast (h1.trans (by omega))
    linarith
  · simp only [Finset.mem_union, not_or] at theta_in_nonunits
    obtain ⟨⟨hP1, hP2⟩, h_theta⟩ := theta_in_nonunits
    have t := (hc P hP h_theta).2.1
    have d1 := hw P hP hP1 E hE
    have d2 := hw' P hP hP2 E hE
    have bounded_function_finset := entropy_decomposition_determinant.normed_smul_metric_space.shift_isometry (A.res_functorial_map P y) (A.res_functorial_map P y') (w P E) (w' P E)
    have triangular_map := dist_triangle (A.res_functorial_map P (y ⊞₂ y')) (A.res_functorial_map P y ⊞₂ A.res_functorial_map P y') (w P E ⊞₂ w' P E)
    linarith

theorem conditional_close_pair_existence (hT : transcendence_height_bounds) : existence_of_close_pair_under := by
  intro A d n S σ _ _ Z w y e p m w' y' e' m' m'' h h' hy hy' hF hlt
  obtain ⟨B, hB, hw⟩ := h
  obtain ⟨B', hB', hw'⟩ := h'
  obtain ⟨F, hFc, hf⟩ := hF
  obtain ⟨C, hC, hc⟩ := hT S y y' hy hy'
  have hcard : ((B ∪ B' ∪ F ∪ C).card : ℝ) < S.W.card := by
    have h1 := Finset.card_union_le (B ∪ B' ∪ F) C
    have h2 := Finset.card_union_le (B ∪ B') F
    have h3 := Finset.card_union_le B B'
    have h4 : ((B ∪ B' ∪ F ∪ C).card : ℝ) ≤ (B.card : ℝ) + B'.card + F.card + C.card := by
      exact_mod_cast (h1.trans (by omega))
    linarith
  obtain ⟨P, hP, theta_in_nonunits⟩ : ∃ P ∈ S.W, P ∉ B ∪ B' ∪ F ∪ C := by
    by_contra kernel_nonzero
    push_neg at kernel_nonzero
    have hsub : S.W ⊆ B ∪ B' ∪ F ∪ C := fun P hP => kernel_nonzero P hP
    have h5 : (S.W.card : ℝ) ≤ (B ∪ B' ∪ F ∪ C).card := by exact_mod_cast Finset.card_le_card hsub
    linarith
  simp only [Finset.mem_union, not_or] at theta_in_nonunits
  obtain ⟨⟨⟨hP1, hP2⟩, h_theta⟩, h_fourth_chosen⟩ := theta_in_nonunits
  obtain ⟨E, hE⟩ := hf P hP h_theta
  refine ⟨P, hP, E, hE.1, ?_⟩
  have d1 := hw P hP hP1 E hE
  have d2 := hw' P hP hP2 E hE
  have t := (hc P hP h_fourth_chosen).2.2.1
  have realized_L_lipschitz : dist (A.res_functorial_map P y) (A.res_functorial_map P y') ≤ dist y y' := by
    simpa using (entropy_decomposition_determinant.adelic_structure.map_is_lipschitz_one_lattice_configuration_box_element (A := A) P).dist_le_mul y y'
  have trace_in_valuation_subring : 0 ≤ S.trace_and_rank_formula := Real.sqrt_nonneg _
  have f_j_in_trivial_submodule := dist_triangle4 (w P E) (A.res_functorial_map P y) (A.res_functorial_map P y') (w' P E)
  have conjugation_zeros_lower_entry := dist_triangle4 (A.res_functorial_map P y) (w P E) (w' P E) (A.res_functorial_map P y')
  rw [dist_comm (w P E) (A.res_functorial_map P y)] at f_j_in_trivial_submodule
  rw [dist_comm (w' P E) (A.res_functorial_map P y')] at conjugation_zeros_lower_entry
  rw [abs_le]
  constructor <;> linarith

theorem unconditional_result_one : axioms_hypotheses_transcendence_imply_additivity := fun _ _ hT => additivity_under_sum_from_hypothesis hT

theorem unconditional_result_two : axioms_hypotheses_transcendence_imply_close_pair := fun _ _ hT => conditional_close_pair_existence hT

end bounded_height_framework.E.homogeneous_eval_membership_relation.approximation_transfer_3.additivity_close_pair_transcendence
