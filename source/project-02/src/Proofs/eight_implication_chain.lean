import Proofs.schmidt_frame_properties

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.matrix_step_function_data_structure

open Module reduced_basis_valuation IntermediateField binary_tree ultraproduct_transfer_framework Filter special_subvariety_dynamical_conjectures Val
open scoped Classical NNReal

theorem main_result_eight_implication_chain : alternative_eight_prop_implication_chain := by
  intro drop_prefix_x sp norm_ratio_bound_special ta linear_combination_nonnegativity instance_schmidt_bass_valuation_theory_3 I U K _ _ _ φ κ _ a hφ halg S F _ _ _ D n' p A hD hn htan hmem
  refine drop_prefix_x.transfer I U K φ κ a hφ halg A _ ((norm_ratio_bound_special K A).2 S D.color_count hmem).2 fun L Ω _ _ _ t hB i => ?_
  have := hB.closed
  obtain ⟨F', _, _, _, j, hl⟩ := (sp.extend K F).1 Ω i
  obtain ⟨X, hX⟩ := sp.frames _ _ K F Ω _ _ _ hl D.X
  obtain ⟨σ, hσ⟩ := sp.nonempty_extension_existence_valuation_ideal_multiplicative_properties _ _ K F Ω _ _ _ hl
  obtain ⟨x, ⟨h1, h2⟩, h3⟩ := ((instance_schmidt_bass_valuation_theory_3 _ _ K F Ω _ _ _ hl D.X X σ hX hσ S D rfl hD).and
    ((ta K S.s S.r n' p D.b D.u).2 _ Ω _ _ hl.const)).exists
  have h4 := linear_combination_nonnegativity S Ω F' _ h1 L t n' p hB hn (h3.mpr htan)
  rw [h2] at h4
  exact h4 ((drop_prefix_x.local_existence_main K L Ω t hB i).1 A _ ((norm_ratio_bound_special K A).2 S D.color_count hmem).1)

end bounded_height_framework.scheme_height_bounds.matrix_step_function_data_structure
