import Proofs.adic_valuation_chain
import Proofs.power_series_root_existence
import Proofs.automorphism_preservation
import Proofs.hahn_series_integralize
import Proofs.hahn_series_valuation_subring_2
import Proofs.coeff_ring_membership

noncomputable section

open scoped LaurentSeries
open IsLocalRing

namespace bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.zeta_function_structure
open coefficient_bundle

private lemma aux_coefficient_construction (cells : pair_with_step_bound) {L : Type} [Field L] (O : ValuationSubring L) {g : ℕ} (D : step_function_structure_matrix_step_filtration_foundations O g)
    (D' : step_function_structure_matrix_step_filtration_foundations L g) (Φ : L⸨X⸩ ≃ₐ[L] L⸨X⸩) (hg : 0 < g) (hs : IsUnit (small g : O))
    (hD' : D'.good_hypotheses) (hN : D'.sub_equiv_mapped_inductive) (hiso : (D.map O.subtype).matroid_isomorphism D' 1 Φ)
    (hdisc : ∀ p ∈ tail_index_range g, O.valuation (D'.c p.1 p.2) < 1) :
    ∃ F : ℕ → MvPolynomial (Fin 2) L,
      (∀ j ∈ Set.Icc (2 * g) (4 * g + 1), Φ.symm (D'.f j) ∈ (D.map O.subtype).ring ∧ leading_term_at_k j (Φ.symm (D'.f j))) ∧
      ∀ j ∈ Set.Icc (2 * g) (4 * g),
        bivariate_vanishing_with_weighted_degree_bound j (j + 1) (Φ.symm (D'.f j)) (Φ.symm (D'.f (j + 1))) (F j) ∧ (∀ m, (F j).coeff m ∈ O) ∧
          ∀ m, m ≠ Finsupp.single 1 j → m ≠ Finsupp.single 0 (j + 1) → O.valuation ((F j).coeff m) < 1 := by
  classical
  have ball_weighted_finsupp : ∀ i ∈ Set.Icc (2 * g) (4 * g + 1), ∀ w : ℕ, 0 < w → w ≤ (4 * g + 2) ^ 2 →
      O.valuation ((D'.f i).coeff ((w : ℤ) - i)) < 1 := fun i hi w hw hw' =>
    hdisc (i, (w : ℤ)) (Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr hi,
      Finset.mem_Icc.mpr ⟨by show (1 : ℤ) ≤ w; exact_mod_cast hw,
        by show (w : ℤ) ≤ ((4 * g + 2) ^ 2 : ℕ); exact_mod_cast hw'⟩⟩)
  let Ψ : L⸨X⸩ →ₐ[L] L⸨X⸩ := Φ.symm
  let F : ℕ → MvPolynomial (Fin 2) L := fun j =>
    if h : 2 * g ≤ j then Classical.choose (automorphism_preservation.algebraic_element_satisfies_polynomial cells D' hg hD' Ψ j h) else 0
  have h_f_property_4 : ∀ j (h : 2 * g ≤ j), bivariate_vanishing_with_weighted_degree_bound j (j + 1) (D'.f j) (D'.f (j + 1)) (F j) ∧
      bivariate_vanishing_with_weighted_degree_bound j (j + 1) (Φ.symm (D'.f j)) (Φ.symm (D'.f (j + 1))) (F j) := by
    intro j h
    have := Classical.choose_spec (automorphism_preservation.algebraic_element_satisfies_polynomial cells D' hg hD' Ψ j h)
    simp only [F, h, ↓reduceDIte]
    exact this
  refine ⟨F, fun j hj => ?_, fun j hj => ?_⟩
  · have := automorphism_preservation.frame_ring_membership_under_conjugation cells O D D' Φ hD' hiso j hj.1
    exact ⟨this.2.2.1, this.2.2.2⟩
  · obtain ⟨h1, h2⟩ := h_f_property_4 j hj.1
    obtain ⟨h_val_lt_one_3, h_j_eq_comp⟩ := hj
    have hj1 : j ∈ Set.Icc (2 * g) (4 * g + 1) := ⟨h_val_lt_one_3, by omega⟩
    have hj2 : j + 1 ∈ Set.Icc (2 * g) (4 * g + 1) := ⟨by omega, by omega⟩
    have hab : j * (j + 1) ≤ (4 * g + 2) ^ 2 := by nlinarith
    have aeval_homogeneous_scaling_span_integrality_transcendence := hahn_series_valuation_subring.valuation_bound_on_twisted_coeffs cells.height_with_iff.jacobian_groupoid_props cells.height_with_iff.relation O j (j + 1)
      (D'.f j) (D'.f (j + 1)) (F j) (by omega) (by omega) (by simp)
      (automorphism_preservation.frame_ring_membership_under_conjugation cells O D D' Φ hD' hiso j h_val_lt_one_3).1
      (automorphism_preservation.frame_ring_membership_under_conjugation cells O D D' Φ hD' hiso (j + 1) (by omega)).1
      (automorphism_preservation.coeff_integrality_under_valuation cells O D' hg hs hD' hN hdisc j hj1)
      (automorphism_preservation.coeff_integrality_under_valuation cells O D' hg hs hD' hN hdisc (j + 1) hj2)
      (fun w hw hw' => ball_weighted_finsupp j hj1 w hw (hw'.trans hab))
      (fun w hw hw' => ball_weighted_finsupp (j + 1) hj2 w hw (hw'.trans hab)) h1
    exact ⟨h2, aeval_homogeneous_scaling_span_integrality_transcendence.1, aeval_homogeneous_scaling_span_integrality_transcendence.2⟩

theorem compound_implication_main_result : compound_implication_to := by
  intro cells integral_covering_prop val_ev_dominated_by_const L _ O g D D' Φ hg hs hD hD' hN hiso hdisc
  obtain ⟨F, hY, hF⟩ := aux_coefficient_construction cells O D D' Φ hg hs hD' hN hiso hdisc
  have h_coeff_in_o := coefficients_in_ring.all_Y_coeffs_in_ring O D (fun j => Φ.symm (D'.f j)) F cells integral_covering_prop val_ev_dominated_by_const hg hs hD hY hF
  obtain ⟨Z, morphism_evaluation_at_points, hrel⟩ := hahn_series_integralize_2.lift_to_residue_field_solution O cells D hD (fun j => Φ.symm (D'.f j)) hY h_coeff_in_o F hF
  exact power_series_root_existence.subalgebra_root_existence _ (hahn_series_integralize_2.residue_field_nat_nonzero O hs) Z morphism_evaluation_at_points hrel

end bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.zeta_function_structure
