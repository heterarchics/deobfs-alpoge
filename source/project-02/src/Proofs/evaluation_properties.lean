import Proofs.schanuel_main_implications

noncomputable section

namespace bounded_height_framework.schanuel_main

open bounded_height_framework.height_valuation_transfer

namespace evaluation_properties

variable {K : Type} [Field K] [Algebra ℂ K] {S : Subalgebra ℂ K} {ev : S →ₐ[ℂ] ℂ}
  {V : K → ℂ → Prop}

theorem evaluation_well_defined_evaluation_properties (homogeneous_form_eval_diophantine_approximation_main_2 : ∀ r v, V r v ↔ ∃ h : r ∈ S, ev ⟨r, h⟩ = v) {r : K} {v u : ℂ}
    (frame_derivative_formula : V r v) (hu : V r u) : v = u := by
  obtain ⟨_, rfl⟩ := (homogeneous_form_eval_diophantine_approximation_main_2 r v).1 frame_derivative_formula
  obtain ⟨_, rfl⟩ := (homogeneous_form_eval_diophantine_approximation_main_2 r u).1 hu
  rfl

theorem valuation_val_mul (homogeneous_form_eval_diophantine_approximation_main_2 : ∀ r v, V r v ↔ ∃ h : r ∈ S, ev ⟨r, h⟩ = v) {r s : K} {v u : ℂ}
    (hrv : V r v) (transcendence_basis_implies_intermediate_field_generation : V s u) : V (r * s) (v * u) := by
  obtain ⟨hr, rfl⟩ := (homogeneous_form_eval_diophantine_approximation_main_2 r v).1 hrv
  obtain ⟨hs, rfl⟩ := (homogeneous_form_eval_diophantine_approximation_main_2 s u).1 transcendence_basis_implies_intermediate_field_generation
  refine (homogeneous_form_eval_diophantine_approximation_main_2 _ _).2 ⟨S.mul_mem hr hs, ?_⟩
  rw [show (⟨r * s, S.mul_mem hr hs⟩ : S) = ⟨r, hr⟩ * ⟨s, hs⟩ from rfl, map_mul]

theorem val_sum_on_A (homogeneous_form_eval_diophantine_approximation_main_2 : ∀ r v, V r v ↔ ∃ h : r ∈ S, ev ⟨r, h⟩ = v) {ι : Type} (s : Finset ι)
    (f : ι → K) (g : ι → ℂ) (h : ∀ i, V (f i) (g i)) : V (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  have hm : ∀ i, f i ∈ S := fun i => ((homogeneous_form_eval_diophantine_approximation_main_2 _ _).1 (h i)).1
  have he : ∀ i, ev ⟨f i, hm i⟩ = g i := fun i => ((homogeneous_form_eval_diophantine_approximation_main_2 _ _).1 (h i)).2
  refine (homogeneous_form_eval_diophantine_approximation_main_2 _ _).2 ⟨S.sum_mem fun i _ => hm i, ?_⟩
  rw [show (⟨∑ i ∈ s, f i, S.sum_mem fun i _ => hm i⟩ : S) = ∑ i ∈ s, ⟨f i, hm i⟩ from
    Subtype.ext (by simp), map_sum]
  exact Finset.sum_congr rfl fun i _ => he i

theorem val_preserves_finite_product (homogeneous_form_eval_diophantine_approximation_main_2 : ∀ r v, V r v ↔ ∃ h : r ∈ S, ev ⟨r, h⟩ = v) {ι : Type} (s : Finset ι)
    (f : ι → K) (g : ι → ℂ) (h : ∀ i, V (f i) (g i)) : V (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  have hm : ∀ i, f i ∈ S := fun i => ((homogeneous_form_eval_diophantine_approximation_main_2 _ _).1 (h i)).1
  have he : ∀ i, ev ⟨f i, hm i⟩ = g i := fun i => ((homogeneous_form_eval_diophantine_approximation_main_2 _ _).1 (h i)).2
  refine (homogeneous_form_eval_diophantine_approximation_main_2 _ _).2 ⟨S.prod_mem fun i _ => hm i, ?_⟩
  rw [show (⟨∏ i ∈ s, f i, S.prod_mem fun i _ => hm i⟩ : S) = ∏ i ∈ s, ⟨f i, hm i⟩ from
    Subtype.ext (by simp), map_prod]
  exact Finset.prod_congr rfl fun i _ => he i

theorem partial_fraction_identity_evaluation_properties {n : ℕ} (w : Fin n → ℂ) (hw : ∀ j, w j ≠ 0) (a : ℂ) (i : Fin n) :
    a / proper_subtree i w = a * w i / ∏ j, w j := by
  have hO : proper_subtree i w ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => hw j
  have hW : ∏ j, w j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => hw j
  rw [div_eq_div_iff hO hW, ← Finset.mul_prod_erase Finset.univ w (Finset.mem_univ i)]
  simp only [proper_subtree]
  ring

end evaluation_properties

theorem evaluation_properties : prop_implication_m_schanuel_main := by
  unfold prop_implication_m_schanuel_main derivation_comparison_proportionality
  intro h_norm_bound_4 h_approximation_3 K _ _ X p t P D D' z z' c y w w' g g' h h' δ A hP hD hD' frame_derivative_formula hs hs' hδ
  obtain ⟨b, hb⟩ := Function.ne_iff.1 hP.1
  obtain ⟨q, ev, -, homogeneous_form_eval_diophantine_approximation_main_2⟩ := h_approximation_3 ℂ K X P b hP hb
  have e1 : evaluated_atom D c y = reindexed_matrix_det D z' * evaluated_atom D' c y := ((h_norm_bound_4 ℂ K p t D c y 0).2 D' z' hD').2.2
  refine ⟨evaluation_properties.evaluation_well_defined_evaluation_properties homogeneous_form_eval_diophantine_approximation_main_2 hs (by rw [e1]; exact evaluation_properties.valuation_val_mul homogeneous_form_eval_diophantine_approximation_main_2 hδ hs'),
    fun hw l => ?_⟩
  have e2 : wedge_with_extra_derivation D c y (z' l) = ∑ i, D i (z' l) * wedge_with_extra_derivation D c y (z i) :=
    ((h_norm_bound_4 ℂ K p t D c y (z' l)).2 D z hD).1
  have eval_one_neg_three_sum_twelve : wedge_with_extra_derivation D c y (z' l) = reindexed_matrix_det D z' * wedge_with_extra_derivation D' c y (z' l) :=
    ((h_norm_bound_4 ℂ K p t D c y (z' l)).2 D' z' hD').2.1
  have h1 : ∀ i, (wedge_with_extra_derivation D c y (z i) * ∏ j ∈ Finset.univ.erase i, z j) * z i =
      wedge_with_extra_derivation D c y (z i) * ∏ j, z j := fun i => by
    rw [mul_assoc, Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  have h_coeff_eq_15 : (wedge_with_extra_derivation D' c y (z' l) * ∏ j ∈ Finset.univ.erase l, z' j) * z' l =
      wedge_with_extra_derivation D' c y (z' l) * ∏ j, z' j := by
    rw [mul_assoc, Finset.prod_erase_mul _ _ (Finset.mem_univ l)]
  have key : (∏ j, z' j) * ∑ i, (wedge_with_extra_derivation D c y (z i) * ∏ j ∈ Finset.univ.erase i, z j) * z i *
      D i (z' l) = reindexed_matrix_det D z' * (∏ j, z j) *
        ((wedge_with_extra_derivation D' c y (z' l) * ∏ j ∈ Finset.univ.erase l, z' j) * z' l) := by
    simp_rw [h1, h_coeff_eq_15]
    rw [show (∑ i, wedge_with_extra_derivation D c y (z i) * (∏ j, z j) * D i (z' l)) =
        (∏ j, z j) * wedge_with_extra_derivation D c y (z' l) by
      rw [e2, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring, eval_one_neg_three_sum_twelve]
    ring
  have hL := evaluation_properties.valuation_val_mul homogeneous_form_eval_diophantine_approximation_main_2 (evaluation_properties.val_preserves_finite_product homogeneous_form_eval_diophantine_approximation_main_2 Finset.univ z' w' fun j =>
      (frame_derivative_formula j).2.1) (evaluation_properties.val_sum_on_A homogeneous_form_eval_diophantine_approximation_main_2 Finset.univ _ (fun i => g i * w i * A i l) fun i =>
      evaluation_properties.valuation_val_mul homogeneous_form_eval_diophantine_approximation_main_2 (evaluation_properties.valuation_val_mul homogeneous_form_eval_diophantine_approximation_main_2 (frame_derivative_formula i).2.2.1 (frame_derivative_formula i).1)
        ((frame_derivative_formula l).2.2.2.2 i))
  have hR := evaluation_properties.valuation_val_mul homogeneous_form_eval_diophantine_approximation_main_2 (evaluation_properties.valuation_val_mul homogeneous_form_eval_diophantine_approximation_main_2 hδ
      (evaluation_properties.val_preserves_finite_product homogeneous_form_eval_diophantine_approximation_main_2 Finset.univ z w fun j => (frame_derivative_formula j).1))
      (evaluation_properties.valuation_val_mul homogeneous_form_eval_diophantine_approximation_main_2 (frame_derivative_formula l).2.2.2.1 (frame_derivative_formula l).2.1)
  rw [key] at hL
  have E := evaluation_properties.evaluation_well_defined_evaluation_properties homogeneous_form_eval_diophantine_approximation_main_2 hL hR
  have hW : ∏ j, w j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => (hw j).1
  have hW' : ∏ j, w' j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => (hw j).2
  calc ∑ i, g i / proper_subtree i w * A i l = (∑ i, g i * w i * A i l) / ∏ j, w j := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun i _ => by
          rw [evaluation_properties.partial_fraction_identity_evaluation_properties w (fun j => (hw j).1)]; ring
    _ = δ * (g' l * w' l / ∏ j, w' j) := by
        field_simp
        linear_combination E
    _ = δ * (g' l / proper_subtree l w') := by
        rw [evaluation_properties.partial_fraction_identity_evaluation_properties w' (fun j => (hw j).2)]

end bounded_height_framework.schanuel_main
