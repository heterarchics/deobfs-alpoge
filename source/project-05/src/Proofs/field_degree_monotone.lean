module
public import Proofs.height_scaling_subfield

@[expose] public section

noncomputable section

namespace bounded_height_framework.height_conjectures_and_cross_ratio

open Module

namespace reduction_implication_chain

theorem periodic_point_monotone {F : Type} [Field F] {δ : ℕ} {f : homogeneous_form_data F δ} {B B' : ℕ} (h : f.bounded_degenerate_points B)
    (hB : B ≤ B') : f.bounded_degenerate_points B' :=
  le_trans h (by exact_mod_cast hB)

theorem intermediate_field_finrank_le_bound_and_degree_monotonicity {F : Type} [Field F] [NumberField F] (E : IntermediateField ℚ F) :
    finrank ℚ E ≤ finrank ℚ F := by
  rw [← Module.finrank_mul_finrank ℚ E F]
  exact Nat.le_mul_of_pos_right _ Module.finrank_pos

end reduction_implication_chain

open reduction_implication_chain in
theorem main_theorem_20 : reduction_implication_chain := by
  intro twisted_period_equiv hMin h_bound_32 h_intro_var_38 h_param_8 h_transfer_2 H δ hδ d
  classical
  let bounded_by_m : ℕ → ℕ := fun d' => Classical.choose (H δ hδ d')
  refine ⟨max (2 * δ + 2) ((Finset.range (d + 1)).sup bounded_by_m), ?_⟩
  intro F _ _ hF f
  by_cases hf : f.bounded_degenerate_points (2 * δ + 2)
  · exact periodic_point_monotone hf (le_max_left _ _)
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
  have h_factorization_7 : h.bounded_degenerate_points (bounded_by_m (finrank ℚ E)) :=
    Classical.choose_spec (H δ hδ (finrank ℚ E)) E rfl h hnorm
  refine periodic_point_monotone (h_param_8 F E δ g h c hc hh hsub _ h_factorization_7) ?_
  exact le_trans (Finset.le_sup (f := bounded_by_m) (Finset.mem_range.2 (by omega))) (le_max_right _ _)

end bounded_height_framework.height_conjectures_and_cross_ratio
