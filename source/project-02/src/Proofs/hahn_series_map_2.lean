import Proofs.hahn_series_algebra_map
import Proofs.cell_complex_implication_chain

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.cell_complex_analytic_continuation

open integral_covering_and_lifting.germ_structure_main_theorem
open integral_covering_and_lifting.germ_structure_main_theorem Set Cone integral_covering_and_lifting
open scoped LaurentSeries

namespace opaque_implies_opaque_prop_2

variable {R R' : Type} [CommRing R] [CommRing R'] {g n : ℕ}

theorem polynomial_map_coeff (ρ : R →+* R') (y : R⸨X⸩) (k : ℤ) : (y.map ρ).coeff k = ρ (y.coeff k) := rfl

theorem hahn_series_map_evaluation (C : step_function_structure_matrix_step_filtration_foundations R g) (ρ : R →+* R') {a : ℕ} (b : Fin a → R) :
    (C.map ρ).snd_via_image (ρ ∘ b) = (C.snd_via_image b).map ρ := by
  ext k
  simp [step_function_structure_matrix_step_filtration_foundations.snd_via_image, step_function_structure_matrix_step_filtration_foundations.map, map_sum]

theorem hahn_series_single_one_map (ρ : R →+* R') (m : ℤ) :
    (HahnSeries.single m (1 : R)).map ρ = HahnSeries.single m (1 : R') := by
  ext k
  rw [polynomial_map_coeff, HahnSeries.coeff_single, HahnSeries.coeff_single]
  split_ifs <;> simp

theorem map_preserves_surjectivity (pl : embedding_structure_sieve_bilinear_intersection_axioms) (cells : integral_covering_and_lifting.coefficient_bundle.pair_with_step_bound) {M : extended_curve_data R g n} (hM : M.good_hypotheses)
    (ρ : R →+* R') : (M.map ρ).good_hypotheses :=
  ⟨((cells.height_with_iff.ring_span_char R g M.tostep_function_structure_matrix_step_filtration_foundations hM.1).2.2.2.2.2.1 R' ρ).1,
    fun i => (((pl R g M.tostep_function_structure_matrix_step_filtration_foundations hM.1).2 _ (hM.2 i)).2.2.2.2.1 R' ρ).1⟩

theorem map_preserves_reduction (pl : embedding_structure_sieve_bilinear_intersection_axioms) (cells : integral_covering_and_lifting.coefficient_bundle.pair_with_step_bound) {M D : extended_curve_data R g n}
    (hM : M.good_hypotheses) {S : Finset ℕ} {b : Fin (2 * g) → R} (h : M.valid_transition S b D) (ρ : R →+* R') :
    (M.map ρ).valid_transition S (ρ ∘ b) (D.map ρ) := by
  obtain ⟨⟨⟨hb, -, hS, -⟩, hN, left_kernel_of_one_minus_eps⟩, hD, Φ, ⟨hI, frame_derivative_formula⟩, hΦ⟩ := h
  obtain ⟨Φ', diagonalize_cover_result, endomorphism_result⟩ := ((cells.height_with_iff.jacobian_groupoid_props R).2 1).2 Φ hI.1 |>.2.2.1 R' ρ
  have poly_eval_hypothesis := (cells.height_with_iff.ring_span_char R g M.tostep_function_structure_matrix_step_filtration_foundations hM.1).2.2.2.2.2.1 R' ρ |>.2.2.2.2
    D.tostep_function_structure_matrix_step_filtration_foundations 1 Φ Φ' hD.1 hI diagonalize_cover_result endomorphism_result
  have h_sum_le_height := (cells.height_with_iff.ring_span_char R g D.tostep_function_structure_matrix_step_filtration_foundations hD.1).2.2.2.2.2.1 R' ρ
  rw [map_one] at poly_eval_hypothesis
  have bilinear_form_neg_left : Φ' ((M.map ρ).snd_via_image (ρ ∘ b)) = HahnSeries.single (-(2 * g : ℕ) : ℤ) 1 := by
    show Φ' ((M.tostep_function_structure_matrix_step_filtration_foundations.map ρ).snd_via_image (ρ ∘ b)) = _
    rw [hahn_series_map_evaluation, endomorphism_result, hΦ, hahn_series_single_one_map]
  refine ⟨⟨⟨fun h hh => ?_, h_sum_le_height.1, hS, Φ', poly_eval_hypothesis, bilinear_form_neg_left⟩, h_sum_le_height.2.2.1 hN, ?_⟩,
    map_preserves_surjectivity pl cells hD ρ, Φ', ⟨poly_eval_hypothesis, fun i j => ?_⟩, bilinear_form_neg_left⟩
  · show ρ (b h) = 0
    rw [hb h hh, map_zero]
  · show IsUnit (D.tostep_function_structure_matrix_step_filtration_foundations.map ρ).derivative_product
    rw [h_sum_le_height.2.1]
    exact left_kernel_of_one_minus_eps.map ρ
  · show ρ (M.val i j) = gen_element_of_index_schanuel_main_existence (ρ ∘ D.val i) (Φ' ((M.f j).map ρ))
    rw [endomorphism_result, frame_derivative_formula i j]
    exact ((((pl R g D.tostep_function_structure_matrix_step_filtration_foundations hD.1).2 _ (hD.2 i)).2.2.2.2.1 R' ρ).2 (Φ (M.f j))).symm

end opaque_implies_opaque_prop_2

theorem opaque_implies_opaque_prop_2 : cell_complex_hypotheses_imply_opaque_prop_a := by
  intro stalk_ring_hom_compatibility g n R R' ι _ _ ρ M _ _ hM
  refine ⟨opaque_implies_opaque_prop_2.map_preserves_surjectivity stalk_ring_hom_compatibility.embedding_structure_valuation_independence_properties stalk_ring_hom_compatibility.cells hM ρ,
    fun S b D h => opaque_implies_opaque_prop_2.map_preserves_reduction stalk_ring_hom_compatibility.embedding_structure_valuation_independence_properties stalk_ring_hom_compatibility.cells hM h ρ,
    fun M' group_action_jet_smoothness => ⟨fun a => ?_, fun L _ ρ' S b D hD => ?_⟩⟩
  · obtain ⟨b, hb⟩ := group_action_jet_smoothness.1 a
    exact ⟨ρ ∘ b, opaque_implies_opaque_prop_2.map_preserves_reduction stalk_ring_hom_compatibility.embedding_structure_valuation_independence_properties stalk_ring_hom_compatibility.cells hM hb ρ⟩
  · obtain ⟨a, rfl⟩ := group_action_jet_smoothness.2 L (ρ'.comp ρ) S b D hD
    exact ⟨a, rfl⟩

end bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.cell_complex_analytic_continuation
