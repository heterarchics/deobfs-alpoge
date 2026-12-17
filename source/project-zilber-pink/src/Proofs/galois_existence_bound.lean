import Proofs.nonarchimedean_integral_ratio
import Proofs.complex_automorphism_extension
import Proofs.countable_field_automorphism

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.expressible_by_small_shifted_circuit
open IntermediateField

theorem lift_preserves_property_probabilistic_independence_bounds (matrix_conjugate : lie_lattice_transfer_property_matrix_quadratic_form_bounds) (field_special_element_in_closure : F.special_element_in_closure) (S : zeta_measure_structure) : base_data_existence_prop := global_integral_ratio_conclusion fun D C x hx i j => by
  classical
  obtain ⟨S, rfl⟩ : ∃ S : zeta_measure_structure, S.C D = C := ⟨⟨Function.update S.C D C⟩, Function.update_self D C S.C⟩
  have := adjoin.finiteDimensional ((S.C D).base 3 three_pos dvd_rfl).2.isIntegral
  refine isIntegral_trans (A := ℚ⟮(S.C D).ζ 3⟯) _ (IsAlgebraic.isIntegral ((matrix_quadratic_form_bounds.F.main_implication_4_2 matrix_quadratic_form_bounds.F.countable_subfield_automorphism_extension_main ℚ⟮(S.C D).ζ 3⟯.toSubfield
    (Module.finBasis ℚ ℚ⟮(S.C D).ζ 3⟯).equivFun.injective.countable).2.1 _
    (((field_special_element_in_closure D).1.image fun y => (S.C D).θ 3 y i / (S.C D).θ 3 y j).mono ?_)))
  rintro _ ⟨σ, f, rfl⟩
  obtain ⟨a, b⟩ := (S.C D).ex 3 σ three_pos dvd_rfl (f _ (mem_adjoin_simple_self ℚ _))
  obtain ⟨x', u, m, c⟩ := a x hx.1
  exact ⟨x', ((field_special_element_in_closure D).2.1 x' (b _ _ _ m c).2.1).2 ((matrix_conjugate S D σ x x' u m).1.trans (((field_special_element_in_closure D).2.1 x hx.1).1 hx)),
    (ratio_equality_from_proportionality (b _ _ _ m c).2.2 i j).trans (map_div₀ σ _ _).symm⟩

end almost_complex_lattice_automorphic.expressible_by_small_shifted_circuit
