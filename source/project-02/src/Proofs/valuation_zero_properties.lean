import Proofs.valuation_finitary_sum_properties
import Proofs.frame_derivative_root

namespace bounded_height_framework.reduced_basis_valuation.counting_bound_axioms

open Module
open scoped NNReal Classical

private theorem valuation_zero_at_zero_valuation_residue_field_approximation {k F : Type} [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F] (cl : conjecture_bundle_reduced_basis_valuation)
    (P : valuation_subring_data_reduced_basis_valuation k F) : P.val 0 = 0 := (P.val_eq_zero_iff_nonunit cl (Or.inl rfl)).2 (Or.inl rfl)

private theorem nonzero_valued_implies_nonzero_argument {k F : Type} [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F]
    {P : valuation_subring_data_reduced_basis_valuation k F} {a : F} (h : P.to_fin_conversion a ≠ 0) : a ≠ 0 := by
  rintro rfl
  exact h P.valuation_alt_zero_maps_to_zero

theorem up_minus_bounds_hypotheses : up_minus_bounds_conditional := by
  intro cl hK hC hS h_witt_matrix _ hL L Ω F _ _ _ _ _ _ b S V hb hV X B f β hT hβ
  have K := hK L Ω F b S V hb hV
  have cover_data_lift_frame_transfer := hC L Ω F b S V hb hV f hT.full
  obtain ⟨a, group_action_jet_smoothness, huniq⟩ := h_witt_matrix L Ω F b S V hb hV X B f β hT hβ
  obtain ⟨diophantine_approximation_property_holds_integral_extension_auto, hsum⟩ := hL L Ω F b S V hb hV X B f β a hT hβ group_action_jet_smoothness huniq
  have ht : X.x - algebraMap Ω F a ≠ 0 := fun h => by
    have := X.hD
    rw [sub_eq_zero.1 h] at this
    simp at this
  obtain ⟨T, mem⟩ : ∃ T : Finset S.dependent_pair_type, ∀ γ, γ ∈ T ↔ V.affine_line_cover_data Ω f β γ := ⟨_, fun γ => (cover_data_lift_frame_transfer.fin β).mem_toFinset⟩
  have hnb : V.count_in_set Ω f β = T.card := by
    rw [valuation_reduction_data_reduced_basis_valuation.count_in_set, ← Set.ncard_coe_finset]
    congr 1
    exact Set.ext fun γ => (mem γ).symm
  have slope : ∀ g, g ≠ 0 → ∑ᶠ (x) (_ : V.height_function_structure_valuation_module_main_theorems b f β x), x.to_fin_conversion g = ∑ γ ∈ T, V.lift_to_pair_construction Ω γ g := fun g hg => by
    rw [hS L Ω F b S V hb hV f β g hT.full hβ hg, tsum_finite_support_eq_finset_sum _ _ T fun y h _ => (mem y).2 h,
      Finset.filter_true_of_mem fun y hy => (mem y).1 hy]
  have beta_in_t : β ∈ T := (mem β).2 (germ_reflexive V hβ)
  have hpos : 0 < T.card := Finset.card_pos.2 ⟨β, beta_in_t⟩
  have none : {y | V.height_function_structure_valuation_module_main_theorems b f β y ∧ y.to_fin_conversion (X.x - algebraMap Ω F a) ≠ 0}.ncard = 0 →
      (∀ y, V.height_function_structure_valuation_module_main_theorems b f β y → y.to_fin_conversion (X.x - algebraMap Ω F a) = 0) ∧ ∑ γ ∈ T, V.lift_to_pair_construction Ω γ (X.x - algebraMap Ω F a) = 0 := by
    intro h
    rw [Set.ncard_eq_zero (valuation_finitely_supported cl _ ht), Set.eq_empty_iff_forall_notMem] at h
    have h' : ∀ y, V.height_function_structure_valuation_module_main_theorems b f β y → y.to_fin_conversion (X.x - algebraMap Ω F a) = 0 := fun y hy => by
      by_contra h0
      exact h y ⟨hy, h0⟩
    refine ⟨h', ?_⟩
    rw [← slope _ ht, tsum_finite_support_eq_finset_sum _ _ ∅ fun y h h0 => absurd (h' y h) h0]
    simp
  have single : T.card = 1 → T = {β} := fun h => by
    obtain ⟨γ, rfl⟩ := Finset.card_eq_one.1 h
    rw [Finset.mem_singleton.1 beta_in_t]
  rw [hsum, hnb]
  constructor
  · by_contra h
    have := (none (by omega)).2
    rw [single (by omega), Finset.sum_singleton] at this
    exact group_action_jet_smoothness β (germ_reflexive V hβ) this
  intro h
  by_cases h1 : T.card = 1
  · exact Or.inl fun γ hγ => by simpa [single h1] using (mem γ).2 hγ
  obtain ⟨add_order_eq_n, house_zero_eq_zero_house_function_and_theta_polynomials⟩ := none (by omega)
  obtain ⟨β', kernel_nonzero, rfl⟩ : ∃ β', β' ≠ β ∧ T = {β, β'} := by
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.1 (by omega : T.card = 2)
    rcases Finset.mem_insert.1 beta_in_t with rfl | h
    · exact ⟨y, hxy.symm, rfl⟩
    · obtain rfl := Finset.mem_singleton.1 h
      exact ⟨x, hxy, Finset.pair_comm _ _⟩
  have g1 := germ_reflexive (Ω := Ω) V hβ
  have g2 := (mem β').1 (by simp)
  rw [Finset.sum_pair kernel_nonzero.symm] at house_zero_eq_zero_house_function_and_theta_polynomials
  refine Or.inr ⟨β', kernel_nonzero, fun γ => by rw [← mem]; simp, ?_, a, add_order_eq_n, fun heq => ?_⟩
  · rw [diophantine_approximation_property_holds_integral_extension_auto β g1, diophantine_approximation_property_holds_integral_extension_auto β' g2]
    omega
  obtain ⟨c, hc⟩ := K.scale β.1 _ ht
  have hc' : V.v β'.1 (c • (X.x - algebraMap Ω F a)) = 1 := by rw [K.smul, ← heq, ← K.smul, hc]
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at hc
  have key : ∀ γ : S.dependent_pair_type, V.v γ.1 (c • (X.x - algebraMap Ω F a)) = 1 → V.lift_to_pair_construction Ω γ (X.x - algebraMap Ω F a) ≠ 0 →
      c • (X.x - algebraMap Ω F a) - 1 ≠ 0 ∧
        V.lift_to_pair_construction Ω γ (c • (X.x - algebraMap Ω F a) - 1) = min (V.lift_to_pair_construction Ω γ (X.x - algebraMap Ω F a)) 0 := by
    intro γ h hs
    rw [K.eq_adjoined_ideal_of_homogeneous_agreement γ _ c h] at hs ⊢
    have e := K.sub γ.1 _ 1 h.le (by simp)
    rw [K.one] at e
    have h0 : V.red γ.1 (c • (X.x - algebraMap Ω F a) - 1) ≠ 0 := fun h0 => by
      rw [sub_eq_zero.1 (e.symm.trans h0)] at hs
      exact hs (γ.2.height_one_valuation_one cl.valuation_log_index_multiplicative_height_valuation_decompositio)
    have h1 := (hV.red_ne_zero_iff_val_eq_one (hV.v_sub_le_one h.le (by simp))).2 h0
    refine ⟨fun h => by simp [h] at h1, ?_⟩
    rw [K.eq_adjoined_ideal_of_homogeneous_agreement γ _ 1 (by rwa [one_smul]), one_smul, e, sub_eq_add_neg,
      γ.2.valuation_add_eq_min_distinct cl (nonzero_valued_implies_nonzero_argument hs) (by simp) (by rwa [γ.2.valuation_neg_one_eq_zero cl.valuation_log_index_multiplicative_height_valuation_decompositio]),
      γ.2.valuation_neg_one_eq_zero cl.valuation_log_index_multiplicative_height_valuation_decompositio]
  obtain ⟨drop_first_var_aeval, ceiling_quotient_formula⟩ := key β hc (group_action_jet_smoothness β g1)
  have degree_formula_local_embedding_approximation := (key β' hc' (group_action_jet_smoothness β' g2)).2
  have unit_shift_lemma := multiplicity_nonneg cl (V.height_function_structure_valuation_module_main_theorems b f β) drop_first_var_aeval fun y hy => y.val_sub_valuation_algebraic_properties_3 cl.valuation_log_index_multiplicative_height_valuation_decompositio cl.multiplicative_to_additive_valuation
    (Or.inr (by rw [Algebra.smul_def, y.valuation_algebra_map_smul cl.valuation_log_index_multiplicative_height_valuation_decompositio cl.trivial_on_base hc0, add_order_eq_n y hy]))
    (Or.inr (y.height_one_valuation_one cl.valuation_log_index_multiplicative_height_valuation_decompositio).ge)
  rw [slope _ drop_first_var_aeval, Finset.sum_pair kernel_nonzero.symm, ceiling_quotient_formula, degree_formula_local_embedding_approximation] at unit_shift_lemma
  have := group_action_jet_smoothness β g1
  omega

end bounded_height_framework.reduced_basis_valuation.counting_bound_axioms
