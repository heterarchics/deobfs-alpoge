module
public import Proofs.degree_bound_primitives
public import Proofs.field_degree_monotone

@[expose] public section

noncomputable section

namespace bounded_height_framework.height_conjectures_and_cross_ratio.equal_sums_powers_main

open bounded_height_framework.height_conjectures_and_cross_ratio bounded_height_framework.height_conjectures_and_cross_ratio.reduction_implication_chain Module

namespace explicit_bound_formula_properties

theorem lower_bound (B : ℕ → ℕ → ℕ) (δ d : ℕ) :
    2 * δ + 2 ≤ explicit_bound_formula_height_bound_framework_5 B δ d := by
  unfold explicit_bound_formula_height_bound_framework_5
  omega

theorem monotonicity_x (B : ℕ → ℕ → ℕ) {δ d d' : ℕ} (hd : d' ≤ d) :
    B δ d' ≤ explicit_bound_formula_height_bound_framework_5 B δ d := by
  unfold explicit_bound_formula_height_bound_framework_5
  have : B δ d' ≤ ∑ d'' ∈ Finset.range (d + 1), B δ d'' :=
    Finset.single_le_sum (f := fun d'' => B δ d'') (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (by omega))
  omega

end explicit_bound_formula_properties

open explicit_bound_formula_properties in
theorem main_result_123 : explicit_bound_formula_properties := by
  intro twisted_period_equiv hMin h_bound_32 h_intro_var_38 h_param_8 h_transfer_2 B H δ hδ d F _ _ hF f
  classical
  by_cases hf : f.bounded_degenerate_points (2 * δ + 2)
  · exact periodic_point_monotone hf (lower_bound B δ d)
  have hf2 : ¬ f.bounded_degenerate_points 2 := fun h => hf (periodic_point_monotone h (by omega))
  obtain ⟨g, M, hfg, hg⟩ := hMin F δ f hf2
  rw [← twisted_period_equiv F δ f g M _ hfg]
  have hg2 : ¬ g.bounded_degenerate_points (2 * δ + 2) := fun h => hf ((twisted_period_equiv F δ f g M _ hfg).1 h)
  set E := IntermediateField.adjoin ℚ {t : F | g.has_degenerate_orbit ![t, 1]}
  have hsub : ∀ t : F, g.has_degenerate_orbit ![t, 1] → t ∈ E := fun t ht => IntermediateField.subset_adjoin ℚ _ ht
  obtain ⟨c, hc, h_ce_upper⟩ := h_bound_32 F E.toSubfield δ g hsub hg2
  obtain ⟨h, hh⟩ := h_intro_var_38 F E δ g c hc h_ce_upper
  have hnorm : h.sub_equiv_mapped_inductive := h_transfer_2 F δ g c h hg hc hh
  have : NumberField E := NumberField.of_intermediateField E
  have d_le_e : finrank ℚ E ≤ d := hF ▸ intermediate_field_finrank_le_bound_and_degree_monotonicity E
  have h_factorization_7 : h.bounded_degenerate_points (B δ (finrank ℚ E)) := H δ hδ (finrank ℚ E) E rfl h hnorm
  exact periodic_point_monotone (h_param_8 F E δ g h c hc hh hsub _ h_factorization_7) (monotonicity_x B d_le_e)

end bounded_height_framework.height_conjectures_and_cross_ratio.equal_sums_powers_main
