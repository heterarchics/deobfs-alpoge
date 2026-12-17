module

public import Proofs.derivation_existence_frobenius

@[expose] public section

namespace bounded_height_framework_2.gaussian_theta_transformations.descent_data_frobenius_lifting

private theorem prime_characteristic_witt_vector (hS : lifting_property_formally_smooth) (p : ℕ) [Fact p.Prime] {k : Type}
    [Field k] {𝒮 : torsion_valuation_setup k} {R : Type} [CommRing R] [Algebra k R] [CharP R p]
    (M : cone_data_transcendence_cone_existence 𝒮 R) : ∃ δ : M.poly_system_type → R, p_derivative_structure p M.lattice_polarization_property.base 1 δ := by
  have := M.smooth
  have h : M.lattice_polarization_property.base.comp (algebraMap ℤ M.poly_system_type) = Int.castRingHom R := RingHom.ext_int _ _
  obtain ⟨δ, hδ, -⟩ := hS p ℤ M.poly_system_type R M.lattice_polarization_property.base 1 _ (h ▸ int_cast_frobenius)
  exact ⟨δ, hδ⟩

theorem main_statement : module_derivations_implication := by
  intro hS hF hE p _ k _ _ 𝒮 R _ _ _ M
  have : CharP R p := charP_of_injective_algebraMap (algebraMap k R).injective p
  have : CharP M.Total p := charP_of_injective_algebraMap M.lattice_polarization_property.injective p
  obtain ⟨δ, hδ⟩ := prime_characteristic_witt_vector hS p M
  have left_kernel_of_one_minus_eps f := hF p M.poly_system_type R 𝒮.Coord _ _ (M.comm_ring_polynomial_derivative_structure f) M.lattice_polarization_property.base δ hδ
  choose chosen_elem h_lattice_polarization using fun f => hE p _ _ _ _ _ _ _ _ M.lattice_polarization_property _ _ (left_kernel_of_one_minus_eps f).1
  choose ϖ hϖ using fun f i => hE p _ _ _ _ _ _ _ _ M.lattice_polarization_property _ _ ((left_kernel_of_one_minus_eps f).2.1 i)
  exact ⟨fun l f => M.dual_number_component_extraction.polynomial l.1 l.2 (chosen_elem f) (ϖ f), δ, chosen_elem, ϖ, hδ,
    fun f => ⟨h_lattice_polarization f, hϖ f⟩, fun _ _ => rfl⟩

end bounded_height_framework_2.gaussian_theta_transformations.descent_data_frobenius_lifting
