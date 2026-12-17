import Proofs.valuation_deriv_axioms

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.lattice_reduction_core

open scoped Classical

namespace frame_evaluation_zero_derivation_insertion

variable {k F : Type} [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F]

theorem frame_map_zero (hR : frame_map_linearity) (X : Frame k F) (P : valuation_subring_data_reduced_basis_valuation k F) : X.residue_map_abbrev P 0 = 0 := by
  have h := (hR k F X P 0 0 0).1
  simpa using h

theorem derivation_finset_insertion (hP : valuation_surjective_reduced_basis_valuation) {a : Derivation ℤ F F} {D : Finset (valuation_subring_data_reduced_basis_valuation k F)} {N : ℕ}
    (h : valuation_height_bounds_2 a D (fun P => P.frame_K_of_other_place) N) (y : valuation_subring_data_reduced_basis_valuation k F) :
    valuation_height_bounds_2 a (insert y D) (fun P => P.frame_K_of_other_place) (N + 1) := by
  refine ⟨fun P h_weighted_homog_sum => ⟨P.valuation_uniformizer_val hP, ?_⟩, fun P h_weighted_homog_sum => h.2 P fun hm => h_weighted_homog_sum (Finset.mem_insert_of_mem hm)⟩
  by_cases hD : P ∈ D
  · exact P.val_mono_valuation_algebraic_properties_3 (by push_cast; omega) (h.1 P hD).2
  · exact P.val_mono_valuation_algebraic_properties_3 (by push_cast; omega) (h.2 P hD)

end frame_evaluation_zero_derivation_insertion

theorem prop_c_implication_chain_main : prop_c_lattice_reduction_core := by
  intro hL h_intro_var_2_2 h_intro_92 witness_exists_3 h_intro_16 k F _ _ _ _ X d a y c hlift homomorphism_lift_via_surjection
  obtain ⟨⟨D, N, divisor_bound⟩, -⟩ := witness_exists_3 k F X d a hlift
  have h_one_le_prod := hL.h_val_surjective
  have hM := hL.valuation_log_index_multiplicative_height_valuation_decompositio
  have hA := hL.multiplicative_to_additive_valuation
  have hDz : ∀ P : valuation_subring_data_reduced_basis_valuation k F, X.D P.frame_K_of_other_place ≠ 0 ∧ X.K P = -(P.to_fin_conversion (X.D P.frame_K_of_other_place)) := fun P =>
    X.frame_derivative_and_K_identity hL.trivial_on_base hL.exists_derivation_unit hL.derivation_scaling_value hL.frame_k_formula P (P.valuation_uniformizer_val h_one_le_prod)
  have h_weighted_homog_sum := frame_evaluation_zero_derivation_insertion.derivation_finset_insertion h_one_le_prod divisor_bound y
  let u : valuation_subring_data_reduced_basis_valuation k F → F := fun P => if P = y then algebraMap k F c * P.frame_K_of_other_place⁻¹ else 0
  let h : valuation_subring_data_reduced_basis_valuation k F → F := fun P => (u P - a P.frame_K_of_other_place) / X.D P.frame_K_of_other_place
  have h_matrix_identity_2 := (hL.dual_height_monotonicity_statement k F X (-X.K) (insert y D) h).2 ?_
  swap
  · intro q hq
    have norm_inv_two_rat_le_one : q ∈ X.R 2 0 := by
      have he : (1 : ℤ) • X.K + -(-X.K) = (2 : ℤ) • X.K + 0 := by
        rw [neg_neg, one_smul, two_smul, add_zero]
      unfold Frame.R at hq ⊢
      rwa [he] at hq
    have hsplit : ∀ P, X.residue_map_abbrev P (h P * q) =
        X.residue_map_abbrev P (u P * q / X.D P.frame_K_of_other_place) - X.residue_map_abbrev P (q * a P.frame_K_of_other_place / X.D P.frame_K_of_other_place) := by
      intro P
      have e : h P * q = u P * q / X.D P.frame_K_of_other_place + algebraMap k F (-1) * (q * a P.frame_K_of_other_place / X.D P.frame_K_of_other_place) := by
        simp only [h, map_neg, map_one]
        ring
      rw [e, (hL.h_frame_map_linearity k F X P _ _ 0).1, (hL.h_frame_map_linearity k F X P _ 0 (-1)).2]
      ring
    rw [Finset.sum_congr rfl (fun P _ => hsplit P), Finset.sum_sub_distrib]
    have h1 : ∑ P ∈ insert y D, X.residue_map_abbrev P (u P * q / X.D P.frame_K_of_other_place) = c * dual_coefficient_map X 2 y.frame_K_of_other_place y 0 q := by
      rw [Finset.sum_eq_single_of_mem y (Finset.mem_insert_self y D)]
      · simp only [u, ↓reduceIte]
        rw [show algebraMap k F c * y.frame_K_of_other_place⁻¹ * q / X.D y.frame_K_of_other_place =
            algebraMap k F c * (y.frame_K_of_other_place⁻¹ * q / X.D y.frame_K_of_other_place) by ring,
          (hL.h_frame_map_linearity k F X y _ 0 c).2]
        congr 1
        unfold Frame.residue_map_abbrev dual_coefficient_map
        rw [show y.frame_K_of_other_place⁻¹ * q / X.D y.frame_K_of_other_place / X.D y.frame_K_of_other_place =
            y.frame_K_of_other_place ^ (-1 : ℤ) * (q / X.D y.frame_K_of_other_place ^ (2 : ℤ)) by rw [zpow_neg_one, zpow_two]; ring,
          (h_intro_var_2_2 k F X y y.frame_K_of_other_place (y.valuation_uniformizer_val h_one_le_prod)).2.2.1]
        norm_num
      · intro P _ h_deriv_approx
        simp only [u, h_deriv_approx, ↓reduceIte, zero_mul, zero_div]
        exact frame_evaluation_zero_derivation_insertion.frame_map_zero hL.h_frame_map_linearity X P
    have h2 : ∑ P ∈ insert y D, X.residue_map_abbrev P (q * a P.frame_K_of_other_place / X.D P.frame_K_of_other_place) = frame_deriv_sum X a q := by
      rw [h_intro_16 k F X d a (insert y D) (fun P => P.frame_K_of_other_place) (N + 1) hlift h_weighted_homog_sum q norm_inv_two_rat_le_one]
      refine Finset.sum_congr rfl fun P _ => ?_
      unfold Frame.residue_map_abbrev
      congr 1
      ring
    rw [h1, h2, homomorphism_lift_via_surjection q norm_inv_two_rat_le_one, sub_self]
  obtain ⟨f, bilinear_form_action_on_f_i, hfN⟩ := h_matrix_identity_2
  have cubic_diophantine_bound_for_helper_fn : ∀ P : valuation_subring_data_reduced_basis_valuation k F, P.upper_tail_sup 0 (a P.frame_K_of_other_place + f * X.D P.frame_K_of_other_place - u P) := by
    intro P
    obtain ⟨hD0, hK⟩ := hDz P
    have hfh : P.upper_tail_sup (X.K P) (f - h P) := by
      by_cases hP : P ∈ insert y D
      · simpa [Finsupp.neg_apply] using bilinear_form_action_on_f_i P hP
      · have hf := hfN P hP
        simp only [Finsupp.neg_apply, neg_neg] at hf
        have h_deriv_approx : P ≠ y := fun e => hP (e ▸ Finset.mem_insert_self y D)
        have ha : P.upper_tail_sup 0 (a P.frame_K_of_other_place) := divisor_bound.2 P fun e => hP (Finset.mem_insert_of_mem e)
        have hi : P.upper_tail_sup (X.K P) (X.D P.frame_K_of_other_place)⁻¹ := Or.inr (by rw [P.valuation_inv_negates hM hD0, hK])
        have hh : P.upper_tail_sup (X.K P) (h P) := by
          have e : h P = -a P.frame_K_of_other_place * (X.D P.frame_K_of_other_place)⁻¹ := by
            simp only [h, u, h_deriv_approx, ↓reduceIte]
            ring
          rw [e]
          simpa using P.field_valuation_mul hM (P.val_neg_valuation_algebraic_properties_3 hM ha) hi
        exact P.val_sub_valuation_algebraic_properties_3 hM hA hf hh
    have e : a P.frame_K_of_other_place + f * X.D P.frame_K_of_other_place - u P = (f - h P) * X.D P.frame_K_of_other_place := by
      simp only [h]
      rw [sub_mul, div_mul_cancel₀ _ hD0]
      ring
    rw [e]
    have hm := P.field_valuation_mul hM hfh (show P.upper_tail_sup (P.to_fin_conversion (X.D P.frame_K_of_other_place)) (X.D P.frame_K_of_other_place) from Or.inr le_rfl)
    rw [hK] at hm
    simpa using hm
  have frame_derivative_formula := ((h_intro_92 k F X).2.1 f)
  refine ⟨a + node_image X f, fun c' => ?_, ?_, fun P h_deriv_approx => ?_⟩
  · rw [Derivation.add_apply, hlift c', frame_derivative_formula.1 c']
    simp
  · have e : (a + node_image X f) y.frame_K_of_other_place - c • y.frame_K_of_other_place⁻¹ = a y.frame_K_of_other_place + f * X.D y.frame_K_of_other_place - u y := by
      rw [Derivation.add_apply, frame_derivative_formula.2, Algebra.smul_def]
      simp [u]
    rw [e]
    exact cubic_diophantine_bound_for_helper_fn y
  · have e : (a + node_image X f) P.frame_K_of_other_place = a P.frame_K_of_other_place + f * X.D P.frame_K_of_other_place - u P := by
      rw [Derivation.add_apply, frame_derivative_formula.2]
      simp [u, h_deriv_approx]
    rw [e]
    exact cubic_diophantine_bound_for_helper_fn P

end bounded_height_framework.reduced_basis_valuation.lattice_reduction_core
