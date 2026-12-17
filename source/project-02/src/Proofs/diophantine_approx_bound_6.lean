import Proofs.derivation_presentation_structure

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve.derivation_interpolation_data



namespace main_result_110
open CategoryTheory AlgebraicGeometry Module NumberField IsDedekindDomain

theorem mem_R_iff_zero {F : Type} [Field F] [NumberField F] (l : HeightOneSpectrum (𝓞 F)) (a : F) :
    a ∈ (l.valuation F).valuationSubring ↔ FinitePlace.mk l a ≤ 1 := by
  rw [Valuation.mem_valuationSubring_iff, FinitePlace.mk_apply, FinitePlace.norm_embedding,
    HeightOneSpectrum.adicAbv_def]
  rw [NNReal.coe_le_one, WithZeroMulInt.toNNReal_le_one_iff]
  exact HeightOneSpectrum.one_lt_absNorm_nnreal l

theorem pair_support_subset (G : main_structure) {F : Type} [Field F] [NumberField F] (C : smooth_proper_integral_curve F)
    (x : C.pointed_stalk_hom) {S : Finset (HeightOneSpectrum (𝓞 F))} (hS : C.good_outside_finset S) :
    (⟨C, x, ∅, by simp, by simp⟩ : Pair F).good_outside_finset S := fun l hl => by
  have := ((G.curve_valuation_statement_theorem F C x (FinitePlace.mk l) _ (mem_R_iff_zero l)).1).mp (hS l hl)
  simpa [Pair.exists_good_base_change] using this

theorem log_norm_and_discriminant_nonneg {F : Type} [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) :
    0 ≤ ∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) ∧ 0 ≤ Real.log |(discr F : ℝ)| := by
  refine ⟨Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _, ?_⟩
  rw [← Int.cast_abs]
  exact Real.log_intCast_nonneg _

theorem mv_polynomial_quantity_nonneg {E : Type} [Field E] [NumberField E] (G : MvPolynomial (Fin 2) E) :
    0 ≤ sum_log_height_coefficients G :=
  Finset.sum_nonneg fun _ _ => Height.zero_le_logHeight₁ _

theorem extremal_degree_bound {D X Y automorphic_data_structure_automorphic_transfer_framework q e f d A e_base_sequence c c' δ m k ε : ℝ} (hm : 0 < m) (hk : 1 ≤ k) (hε : 0 < ε)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (he : 0 ≤ e) (hc : 0 ≤ c) (hδ : 0 ≤ δ) (rational_in_zmultiples_implies_zero : 0 ≤ f)
    (hfd : f ≤ d) (hq : q = e * f) (hPG : automorphic_data_structure_automorphic_transfer_framework ≤ A * X + A * Y + A)
    (h_local_choice : δ * c * max A 0 ≤ ε * m / 2)
    (key : m * D ≤ k * (m * e * ((1 + ε / 2) * X + (1 + ε / 2) * Y + e_base_sequence)) +
      δ * (c * (e * automorphic_data_structure_automorphic_transfer_framework + q)) + c' * q) :
    D ≤ k * e * ((1 + ε) * X + (1 + ε) * Y +
      (|e_base_sequence| + (δ * c * max A 0 + δ * c * d + |c'| * d) / m)) := by
  set A' := max A 0 with hA'
  set R := δ * c * A' + δ * c * d + |c'| * d with hR
  have h_poly_coeff_nonneg : 0 ≤ A' := le_max_right _ _
  have exp_cancel : A ≤ A' := le_max_left _ _
  have moller_character_formula : 0 ≤ d := rational_in_zmultiples_implies_zero.trans hfd
  have r_nonneg : 0 ≤ R := by positivity
  have h_abs_m_eq : m * (R / m) = R := mul_div_cancel₀ R hm.ne'
  have transfer_bound : automorphic_data_structure_automorphic_transfer_framework ≤ A' * X + A' * Y + A' := by
    have h1 : A * X ≤ A' * X := mul_le_mul_of_nonneg_right exp_cancel hX
    have h2 : A * Y ≤ A' * Y := mul_le_mul_of_nonneg_right exp_cancel hY
    linarith
  have h_product_nonneg_3 : 0 ≤ δ * c * e := by positivity
  have weighted_summable_submodule : δ * c * e * automorphic_data_structure_automorphic_transfer_framework ≤ δ * c * e * (A' * X + A' * Y + A') :=
    mul_le_mul_of_nonneg_left transfer_bound h_product_nonneg_3
  have h_fourth_component_3 : q ≤ e * d := hq ▸ mul_le_mul_of_nonneg_left hfd he
  have zero_character_bounded_denominator : 0 ≤ q := hq ▸ mul_nonneg he rational_in_zmultiples_implies_zero
  have zmod_two : δ * c * q ≤ δ * c * (e * d) := mul_le_mul_of_nonneg_left h_fourth_component_3 (by positivity)
  have parameter_bundle_sections : c' * q ≤ |c'| * (e * d) :=
    (mul_le_mul_of_nonneg_right (le_abs_self c') zero_character_bounded_denominator).trans
      (mul_le_mul_of_nonneg_left h_fourth_component_3 (abs_nonneg _))
  have coordinate_projection_convergence : k * m * e * e_base_sequence ≤ k * m * e * |e_base_sequence| :=
    mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
  have hexy : 0 ≤ e * (X + Y) := by positivity
  have compactness_and_coefficient_bounds : δ * c * A' * (e * (X + Y)) ≤ ε * m / 2 * (e * (X + Y)) :=
    mul_le_mul_of_nonneg_right h_local_choice hexy
  have h_eps_def : 0 ≤ ε * m / 2 * (e * (X + Y)) := by positivity
  have multiset_summability_identities : ε * m / 2 * (e * (X + Y)) ≤ k * (ε * m / 2 * (e * (X + Y))) :=
    le_mul_of_one_le_left h_eps_def hk
  have clifford_algebra_representations : e * R ≤ k * (e * R) := le_mul_of_one_le_left (by positivity) hk
  refine le_of_mul_le_mul_left ?_ hm
  have hgoal : m * (k * e * ((1 + ε) * X + (1 + ε) * Y + (|e_base_sequence| + R / m))) =
      k * m * e * ((1 + ε) * X + (1 + ε) * Y) + k * m * e * |e_base_sequence| + k * e * (m * (R / m)) := by
    ring
  rw [hgoal, h_abs_m_eq]
  nlinarith [key, weighted_summable_submodule, zmod_two, parameter_bundle_sections, coordinate_projection_convergence, compactness_and_coefficient_bounds, multiset_summability_identities, clifford_algebra_representations]

end main_result_110

theorem main_result_110 : implication_chain_five_hypotheses := by
  intro hG h_intro_13 hCB h_total_deg_zero g h_charpoly_eval hSP Φ ν ν' s r k hgen hfin hk hpres d ε hε
  obtain ⟨n, A, hA⟩ := hSP d
  obtain ⟨m, hm, M, c, N, h_unit_submodule_prod⟩ := h_total_deg_zero Φ ν ν' s r k n hgen hfin hpres
  set δ : ℝ := ε * m / (2 * (c * max A 0 + 1)) with h_det_eq_8
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hden : 0 < 2 * ((c : ℝ) * max A 0 + 1) := by positivity
  have h_abs_m_eq : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hδ : 0 < δ := div_pos (mul_pos hε h_abs_m_eq) hden
  have h_local_choice : δ * c * max A 0 ≤ ε * m / 2 := by
    have h1 : δ * (2 * ((c : ℝ) * max A 0 + 1)) = ε * m := div_mul_cancel₀ _ hden.ne'
    nlinarith [h1, hδ.le]
  obtain ⟨c', hc'⟩ := hCB m k M N δ hm hδ
  obtain ⟨e_base_sequence, hB0⟩ := h_charpoly_eval d (ε / 2) (by positivity)
  refine ⟨|e_base_sequence| + (δ * c * max A 0 + δ * c * d + |c'| * d) / m, ?_⟩
  intro F E _ _ _ _ _ C x C' p x' S t i a b hd hg hS hbc hx hpb ha hb
  obtain ⟨z, G, witness_exists_4, hPG⟩ := hA F C S hd hg hS
  obtain ⟨z', G', obtain_z_prime, transfer_bound⟩ := h_intro_13 F E C C' p n z G hbc witness_exists_4
  let φ : Φ.pullback_context E := ⟨C', t, i, hpb⟩
  have hcell := h_unit_submodule_prod E φ x' z' G' a b obtain_z_prime ha hb
  have hcan := hB0 F E ⟨C, x, ∅, by simp, by simp⟩ C' p x' S hd hg rfl
    (by simp [Pair.frame_degree]) hbc hx (main_result_110.pair_support_subset hG C x hS) m hm
  have hT : p ⁻¹' (((∅ : Finset C.X)) : Set C.X) = ∅ := by simp
  rw [hT] at hcan
  have hH : 0 ≤ (c : ℝ) * (sum_log_height_coefficients G' + Module.finrank ℚ E) :=
    mul_nonneg hc0 (add_nonneg (main_result_110.mv_polynomial_quantity_nonneg G') (Nat.cast_nonneg _))
  have key := hc' E C' x' ν ν' a b _ _ ha.1 hb.1 hH hcell hcan
  obtain ⟨hX, hY⟩ := main_result_110.log_norm_and_discriminant_nonneg S
  have h_aux_3 : (Module.finrank ℚ E : ℝ) = Module.finrank F E * Module.finrank ℚ F := by
    rw [← Module.finrank_mul_finrank ℚ F E]; push_cast; ring
  rw [transfer_bound, h_aux_3] at key
  have from_membership : (1 : ℝ) ≤ k := by exact_mod_cast hk
  unfold bound at hPG key ⊢
  exact main_result_110.extremal_degree_bound (q := Module.finrank F E * Module.finrank ℚ F) h_abs_m_eq from_membership hε hX hY
    (Nat.cast_nonneg _) hc0 hδ.le (Nat.cast_nonneg _) (by exact_mod_cast hd) rfl hPG h_local_choice
    key

end bounded_height_framework.smooth_proper_integral_curve.derivation_interpolation_data
