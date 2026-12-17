import Proofs.ultrametric_valuation_frame
import Proofs.valuation_extension_2

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.main_theorems_and_valuation_conditions

open Module reduced_basis_valuation IntermediateField
open scoped NNReal Classical Matrix

namespace frame_valuation_independence

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

theorem finite_conjunction_preserves_condition {t : Ω}
    (hA : ∀ p q : ring_hom_data L t → Prop, generic_valuation_property p → generic_valuation_property q → generic_valuation_property fun b => p b ∧ q b)
    {J : Type} (s : Finset J) (p : J → ring_hom_data L t → Prop) (hp : ∀ j ∈ s, generic_valuation_property (p j)) :
    generic_valuation_property fun b => ∀ j ∈ s, p j b := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, fun b _ j hj => by simp at hj⟩
  | @insert j s hj ih =>
    obtain ⟨a, ha, h⟩ := hA _ _ (hp j (Finset.mem_insert_self j s))
      (ih fun j' hj' => hp j' (Finset.mem_insert_of_mem hj'))
    refine ⟨a, ha, fun b hb j' hj' => ?_⟩
    rcases Finset.mem_insert.1 hj' with rfl | hj'
    · exact (h b hb).1
    · exact (h b hb).2 j' hj'

theorem frame_element_not_in_image_frame_valuation_independence (X : Frame Ω F) (c : Ω) : X.x ≠ algebraMap Ω F c := by
  intro hc
  have h := X.hD
  rw [hc, Derivation.map_algebraMap] at h
  exact zero_ne_one h

theorem no_common_valuation_extension (b : Valuation Ω ℝ≥0) (w : Valuation F ℝ≥0) (c : Ω) :
    ¬valuation_subring_condition_Frame b w (algebraMap Ω F c) := by
  intro h
  have h' := (h c).2
  rw [sub_self, map_zero] at h'
  exact (zero_lt_one.trans_le (le_max_left 1 (b c))).ne' h'.symm

theorem algebraic_independent_cons (X : Frame Ω F) : LinearIndependent Ω ![(1 : F), X.x] := by
  rw [LinearIndependent.pair_iff]
  intro s u transcendence_basis_implies_intermediate_field_generation
  by_cases hu : u = 0
  · subst hu
    simp only [Algebra.smul_def, map_zero, zero_mul, add_zero, mul_one] at transcendence_basis_implies_intermediate_field_generation
    exact ⟨(map_eq_zero_iff _ (algebraMap Ω F).injective).1 transcendence_basis_implies_intermediate_field_generation, rfl⟩
  · exfalso
    apply frame_element_not_in_image_frame_valuation_independence X (-(s / u))
    have hu' : algebraMap Ω F u ≠ 0 := (map_ne_zero _).2 hu
    simp only [Algebra.smul_def, mul_one] at transcendence_basis_implies_intermediate_field_generation
    rw [map_neg, map_div₀]
    field_simp
    linear_combination transcendence_basis_implies_intermediate_field_generation

theorem fin2_sup_eq_max (f : Fin 2 → ℝ≥0) : Finset.univ.sup f = f 0 ⊔ f 1 := by
  rw [Fin.univ_succ]
  simp

theorem valuation_pair_implies_dependence (b : Valuation Ω ℝ≥0) (w : Valuation F ℝ≥0) (x : F)
    (h : orthogonal_basis b w ![(1 : F), x]) : valuation_subring_condition_Frame b w x := by
  intro c
  have h1 := h ![c, 0]
  have h2 := h ![-c, 1]
  rw [fin2_sup_eq_max] at h1 h2
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Algebra.smul_def,
    mul_one, map_zero, zero_mul, add_zero, map_neg, map_one, one_mul, Valuation.map_neg] at h1 h2
  refine ⟨by simpa using h1, ?_⟩
  rw [sub_eq_neg_add, h2, sup_comm]

end frame_valuation_independence

theorem frame_valuation_independence : three_hypothesis_implication_to_frame_chart_existence := by
  intro k a_in_o h_homog L Ω F _ _ _ _ _ _ t h X Φ
  classical
  have hA := (k.local_existence_main h).both
  set B : Finset Ω := insert 0 (insert 1 (X.K.support.image fun y => y.val X.x)) with b_def
  have zero_one_in_off_diag : ((0 : Ω), (1 : Ω)) ∈ B.offDiag := by
    simp [B, Finset.mem_offDiag]
  have h_b_stable : B.offDiag.Nonempty := ⟨_, zero_one_in_off_diag⟩
  have h_diff_det_hyp : ∀ y : valuation_subring_data_reduced_basis_valuation Ω F, y.upper_tail_sup 0 X.x → X.K y ≠ 0 → y.val X.x ∈ B := fun y _ hy => by
    simp only [B, Finset.mem_insert, Finset.mem_image, Finsupp.mem_support_iff]
    exact Or.inr (Or.inr ⟨y, hy, rfl⟩)
  have homogeneous_lift_valuation_coefficient_matrix_encoding := k.valuation_residue_approx_4 L Ω F t h X.x B
  have hon : generic_valuation_property fun b : ring_hom_data L t => ∀ u ∈ Φ, ∀ w, valuation_subring_condition_Frame b.1 w u → valuation_subring_condition_Frame b.1 w X.x := by
    refine frame_valuation_independence.finite_conjunction_preserves_condition hA Φ (fun u b => ∀ w, valuation_subring_condition_Frame b.1 w u → valuation_subring_condition_Frame b.1 w X.x)
      fun u _ => ?_
    by_cases hu : ∃ c, u = algebraMap Ω F c
    · obtain ⟨c, rfl⟩ := hu
      exact ⟨1, one_ne_zero, fun b _ w hw => absurd hw (frame_valuation_independence.no_common_valuation_extension _ _ c)⟩
    · obtain ⟨a, ha, hh⟩ := a_in_o L Ω F t h u 2 ![1, X.x] (fun c hc => hu ⟨c, hc⟩) (frame_valuation_independence.algebraic_independent_cons X)
      exact ⟨a, ha, fun b hb w hw => frame_valuation_independence.valuation_pair_implies_dependence _ _ _ (hh b hb w hw)⟩
  obtain ⟨a, ha, hh⟩ := hA _ _ homogeneous_lift_valuation_coefficient_matrix_encoding hon
  refine ⟨a, ha, fun b hb => ?_⟩
  obtain ⟨hfl, hgu⟩ := hh b hb
  obtain ⟨S, M, hM, frame_derivative_formula, extended_node_to_base⟩ := k.tree L Ω F b.1 (k.implies_scheme_height_bounds_3 h b) X B h_b_stable h_diff_det_hyp
  have h_dual_result_2 : ∀ w, valuation_subring_condition_Frame b.1 w X.x ↔ ∃ i, M.v i = w := fun w => by
    rw [frame_derivative_formula w]
    constructor
    · intro hw
      exact ⟨_, zero_one_in_off_diag, (hfl _ zero_one_in_off_diag w).2 hw⟩
    · rintro ⟨π, hπ, hw⟩
      exact (hfl π hπ w).1 hw
  have hno : ∀ β : S.dependent_pair_type, S.H_dominates_image β = β := by
    intro β
    by_contra kernel_nonzero
    have hβ : β ∈ S.count_in_N := by simp [galois_frame_structure.count_in_N, kernel_nonzero]
    obtain ⟨c, hc⟩ := extended_node_to_base β hβ
    have g1 := ((h_dual_result_2 _).2 ⟨β.1, rfl⟩ c).2
    have g2 := ((h_dual_result_2 _).2 ⟨(S.H_dominates_image β).1, rfl⟩ c).2
    exact hc (g1.trans g2.symm)
  have hconn : S.group_action_transitive := k.connect L Ω F b.1 (k.implies_scheme_height_bounds_3 h b) X S M hM
  have hsub : Subsingleton S.ι := ⟨fun i j => by
    have hi := hconn {i} ⟨i, rfl⟩ fun β hβ => by rw [hno β]; exact hβ
    have hj : j ∈ ({i} : Set S.ι) := by rw [hi]; trivial
    exact (Set.mem_singleton_iff.1 hj).symm⟩
  refine ⟨S, M, hM, fun u hu β => ?_, hsub, h_dual_result_2⟩
  exact h_homog L Ω F t h X b S M hM.pre u (fun w hw => (h_dual_result_2 w).1 (hgu u hu w hw)) β

end bounded_height_framework.scheme_height_bounds.main_theorems_and_valuation_conditions
