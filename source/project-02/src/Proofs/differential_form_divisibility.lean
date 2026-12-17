module
public import Proofs.ideal_sheaf_height_bounds
public import Proofs.stalk_definedness_generic_point

@[expose] public section

noncomputable section

namespace bounded_height_framework.distance_completeness.kaehler_form_field_rewrites
open AlgebraicGeometry bounded_height_framework.V.extended_scheme_height_properties

variable {k : Type} [Field k] {V : V_structure k}

private theorem preserved_under_change {x : V.X} {ω : ⋀[V.K]^V.dim Ω[V.K⁄k]}
    (h : V.has_exterior_form x ω) : proper_integral_group_object_etale_derivations_galois_spectrum.has_exterior_form (V := vector_space_to_module V) x ω := by
  obtain ⟨T, c, z, rfl⟩ := h
  exact ⟨T, fun τ => algebraMap _ V.K (c τ), fun τ i => algebraMap _ V.K (z τ i),
    fun τ => ⟨c τ, rfl⟩, fun τ i => ⟨z τ i, rfl⟩, rfl⟩

private theorem field_element_product_rewrite {F : Type} [Field F] {g t f κ d e : F} (n : ℕ) (hg : g ≠ 0)
    (ht : t ≠ 0) : f * (κ * d * e ^ n) = g * t ^ n * f * κ * (g / d)⁻¹ * ((t / e)⁻¹) ^ n := by
  rw [inv_div, inv_div, div_pow]
  field_simp

end bounded_height_framework.distance_completeness.kaehler_form_field_rewrites

namespace bounded_height_framework.distance_completeness
open AlgebraicGeometry bounded_height_framework.V.extended_scheme_height_properties kaehler_form_field_rewrites

theorem main_result_15 : kaehler_form_field_rewrites := by
  intro k _ V D K D' A ω a f hK hD hA hω x
  obtain ⟨b, hxb, U, hxU, h, obtain_witness_2, hreg⟩ := hω x
  have hu := hD U h x hxU obtain_witness_2
  have frame_derivative_formula := hA b x hxb
  set g := algebraMap _ V.K (V.X.presheaf.germ U.1 x hxU h)
  set t := V.coord 0 / V.coord b
  have h_rational_at_x : formally_rational_at_point x (g * t ^ a * f * K.eqn x) := by
    refine (hK.2 x _).1 ?_
    have := preserved_under_change hreg
    rwa [smul_smul] at this
  have hg0 : g ≠ 0 := fun h0 => hu.1 (by rw [h0, zero_div])
  have height_of_finite_family_nonneg : t ≠ 0 := fun h0 => frame_derivative_formula.1 (by rw [h0, zero_div])
  rw [field_element_product_rewrite a hg0 height_of_finite_family_nonneg]
  exact (stalk_image_subring x).mul_mem ((stalk_image_subring x).mul_mem h_rational_at_x hu.2.2) ((stalk_image_subring x).pow_mem frame_derivative_formula.2.2 a)

end bounded_height_framework.distance_completeness
